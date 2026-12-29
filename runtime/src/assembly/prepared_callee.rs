use super::*;
use crate::client::Snapshot;
use crate::plan::continuation::{Arguments, Field};
use crate::sha256::canonical_hash;
use crate::{Instruction, ScalarType, Value, prepare_with_context};
use anyhow::bail;
use coin_structure::contract::ContractAddress;

pub(crate) struct CallSite<'a> {
    pub finalized_hash: &'a str,
    pub caller: ContractAddress,
    pub target: ContractAddress,
    pub method: &'a str,
    pub(super) parameters: &'a [Field],
    pub(super) argument_group: Option<&'a str>,
    pub(super) returns: &'a [Field],
    pub(super) group: Option<&'a str>,
}

pub(crate) struct PreparedCallee<'a> {
    pending: Option<Callee<'a>>,
}

pub(crate) struct Callee<'a> {
    snapshot: &'a Snapshot,
    context: QueryContext<Db>,
    circuit: CheckedCircuit,
    execution: Execution,
    pub(super) projections: Vec<Value>,
    opening: Fr,
    entry: EntryPointBuf,
}

pub(super) fn claims(operation: &Instruction) -> bool {
    match operation {
        Instruction::Guarded { operation, .. } => claims(operation),
        Instruction::ClaimContractCall { .. } => true,
        _ => false,
    }
}

fn decode(outputs: &[(String, Value)], layout: &[(String, String)]) -> Result<()> {
    ensure!(outputs.len() == layout.len(), "malformed callee return");
    for ((name, value), (expected, ty)) in outputs.iter().zip(layout) {
        ensure!(
            name == expected
                && value.scalar_type() == ScalarType::parse(ty)?
                && value.validate().is_ok(),
            "malformed callee return"
        );
    }
    Ok(())
}

fn check_group(view: &crate::ReturnView, group: &str, fields: &[Field]) -> Result<()> {
    let schema = crate::aggregates::Schema::from_json(&serde_json::to_vec(&view.schema)?)?;
    let layout = &view.schema["layout"];
    let members = layout["fields"]
        .as_array()
        .context("expected a named return record")?;
    ensure!(
        view.name == group
            && layout["kind"] == "struct"
            && view.packed_bytes_fields.is_empty()
            && view.fields.len() == fields.len()
            && members.len() == fields.len()
            && schema.leaf_types()?.iter().eq(fields.iter().map(|f| &f.ty))
            && fields
                .iter()
                .zip(members)
                .all(
                    |(field, member)| member["name"].as_str() == Some(field.name.as_str())
                        && matches!(member["layout"]["kind"].as_str(), Some("scalar" | "opaque"))
                )
            && view.nominal_uint_fields.len()
                == fields.iter().filter(|f| f.nominal.is_some()).count(),
        "callee return layout mismatch"
    );
    for field in fields {
        if let Some(nominal) = &field.nominal {
            let ScalarType::UInt(maximum) = ScalarType::parse(&field.ty)? else {
                bail!("expected a nominal UInt result");
            };
            ensure!(
                view.nominal_uint_fields.iter().any(|identity| identity.path
                    == std::slice::from_ref(&field.name)
                    && identity.name == *nominal
                    && identity.maximum == maximum.to_string()),
                "callee return nominal type mismatch"
            );
        }
    }
    Ok(())
}

pub(super) fn project(outputs: &[(String, Value)], layout: &[Field]) -> Result<Vec<Value>> {
    ensure!(outputs.len() == layout.len(), "malformed callee return");
    outputs
        .iter()
        .zip(layout)
        .map(|((_, value), field)| {
            let projected = value.cast(&ScalarType::parse(&field.ty)?)?;
            ensure!(
                projected.cast(&value.scalar_type())? == *value,
                "noncanonical callee result"
            );
            Ok(projected)
        })
        .collect()
}

pub(super) fn bind_arguments(
    plan: &Plan,
    group: Option<&str>,
    parameters: &[Field],
    arguments: &Arguments<Value>,
) -> Result<BTreeMap<String, Json>> {
    let arguments = match (group, arguments) {
        (Some(group), Arguments::Record(members)) => {
            return argument_record::bind(plan, group, parameters, members);
        }
        (None, Arguments::Ordered(values)) => {
            argument_record::refuse_record(plan)?;
            values
        }
        (Some(_), Arguments::Ordered(_)) | (None, Arguments::Record(_)) => {
            bail!("callee argument layout mismatch")
        }
    };
    ensure!(
        plan.call_inputs.len() == parameters.len() && arguments.len() == parameters.len(),
        "callee argument count mismatch"
    );
    let mut inputs = BTreeMap::new();
    for ((name, Field { ty, .. }), value) in plan.call_inputs.iter().zip(parameters).zip(arguments)
    {
        ensure!(
            plan.circuit
                .inputs
                .iter()
                .any(|i| i.name == *name && i.ty == *ty)
                && value.scalar_type() == ScalarType::parse(ty)?,
            "callee argument layout mismatch"
        );
        value.validate()?;
        ensure!(
            inputs.insert(name.clone(), value.public_json()).is_none(),
            "duplicate callee argument"
        );
    }
    Ok(inputs)
}

fn physical_returns(plan: &Plan, site: &CallSite<'_>) -> Result<Vec<(String, String)>> {
    let physical: Vec<(String, String)> = match (site.group, plan.return_views.as_slice()) {
        (None, []) => site
            .returns
            .iter()
            .map(|f| (f.name.clone(), f.ty.clone()))
            .collect(),
        (Some(name), [view]) => {
            let fields = site.returns;
            check_group(view, name, fields)?;
            view.fields
                .iter()
                .zip(fields)
                .map(|(name, field)| {
                    let ty = match field.ty.as_str() {
                        "OpaqueBytes" | "OpaqueString" => field.ty.as_str(),
                        _ => "Native",
                    };
                    (name.clone(), ty.to_owned())
                })
                .collect()
        }
        _ => bail!("callee return layout mismatch"),
    };
    ensure!(
        plan.returns
            .iter()
            .map(|o| (&o.name, &o.ty))
            .eq(physical.iter().map(|(name, ty)| (name, ty))),
        "callee return layout mismatch"
    );
    Ok(physical)
}

impl<'a> PreparedCallee<'a> {
    pub(crate) fn prepare(
        site: CallSite<'_>,
        snapshot: &'a Snapshot,
        expected: &ContractState<Db>,
        bundle: &VerifiedBundle,
        arguments: &Arguments<Value>,
    ) -> Result<Self> {
        ensure!(
            canonical_hash(site.finalized_hash) && site.finalized_hash == snapshot.finalized_hash,
            "stale call snapshot"
        );
        let block = &snapshot.block;
        ensure!(site.caller != site.target, "recursive contract call");
        ensure!(site.target.0.0 != [0; 32], "empty callee address");
        ensure!(
            snapshot.state.contract.get(&site.caller).is_some(),
            "missing caller state"
        );
        let deployed = snapshot
            .state
            .contract
            .get(&site.target)
            .context("missing callee state")?;
        ensure!(
            bundle.authenticated_manifest_sha256().is_some(),
            "untrusted callee bundle"
        );
        let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        ensure!(plan.entrypoint == site.method, "wrong callee method");
        let entry = EntryPointBuf(site.method.as_bytes().to_vec());
        let verifier = bundle.circuit_verifier().context("unchecked callee key")?;
        ensure!(
            deployed.operations.get(&entry).as_deref() == Some(&verifier.operation()),
            "wrong callee key"
        );
        ensure!(deployed == expected, "stale callee state");
        ensure!(
            !bundle
                .manifest()
                .entries
                .iter()
                .any(|entry| matches!(entry.role, Role::WitnessBinding | Role::WitnessControl))
                && plan.circuit.inputs.len() == plan.call_inputs.len(),
            "callee witnesses forbidden"
        );
        ensure!(!plan.operations.iter().any(claims), "extra contract call");
        let inputs = bind_arguments(&plan, site.argument_group, site.parameters, arguments)?;
        let physical = physical_returns(&plan, &site)?;
        let circuit = crate::load_circuit(bundle.file(Role::Circuit)?)?;
        let mut context = QueryContext::new(deployed.data.clone(), site.target);
        context.call_context.balance = deployed.balance.clone();
        context.call_context.caller = Some(PublicAddress::Contract(site.caller));
        context.call_context.parent_block_hash = block.parent_block_hash;
        context.call_context.tblock = block.tblock;
        context.call_context.tblock_err = block.tblock_err;
        context.call_context.last_block_time = block.last_block_time;
        let execution =
            prepare_with_context(&plan, &inputs, context.clone(), &snapshot.state.parameters)?;
        crate::check(&execution, &circuit)?;
        decode(execution.returns(), &physical)?;
        let projections = if site.group.is_some() {
            project(execution.returns(), site.returns)?
        } else {
            execution
                .returns()
                .iter()
                .map(|(_, value)| value.clone())
                .collect()
        };
        let callee = Callee {
            snapshot,
            context,
            circuit,
            execution,
            projections,
            opening: nonzero_random(&mut OsRng)?,
            entry,
        };
        callee
            .checked()
            .composition_offer(&callee.snapshot.state.parameters)?;
        Ok(Self {
            pending: Some(callee),
        })
    }

    pub(crate) fn resume(&mut self) -> Result<Callee<'a>> {
        self.pending.take().context("contract call already resumed")
    }
}

impl Callee<'_> {
    pub(crate) fn checked(&self) -> CheckedNativeCall<'_> {
        CheckedNativeCall {
            execution: &self.execution,
            circuit: &self.circuit,
            initial_context: self.context.clone(),
            entry_point: self.entry.clone(),
            communication_commitment_rand: self.opening,
        }
    }
}

#[cfg(test)]
mod tests;
