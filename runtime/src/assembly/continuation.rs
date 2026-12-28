#[cfg(test)]
mod guard_tests;

use super::{
    prepared_callee::{CallSite, PreparedCallee, claims},
    *,
};
use crate::plan::continuation::Field;
use crate::plan::continuation::Site;
use crate::{
    PreparationStep, Value,
    client::Snapshot,
    evaluate, field_decimal,
    proof::{
        CompositionMaterial, PreparedComposition, ProvedIntent, SecretInputs, TrustedParameters,
    },
};
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;

impl Site {
    fn validate(&self, plan: &Plan, inputs: &BTreeMap<String, Json>) -> Result<()> {
        let layout = &self.layout;
        ensure!(
            self.id < plan.operations.len()
                && self.span.line > 0
                && self.span.column > 0
                && !layout.method.is_empty()
                && !layout.interface.is_empty()
                && layout.parameters.len() == self.arguments.len()
                && self.wires.len() == layout.returns.len()
                && layout
                    .parameters
                    .iter()
                    .all(|field| field.nominal.is_none())
                && match &layout.result_group {
                    None =>
                        self.wires.len() <= 1 && layout.returns.iter().all(|f| f.nominal.is_none()),
                    Some(group) =>
                        !group.is_empty()
                            && (1..=256).contains(&self.wires.len())
                            && layout.returns.iter().all(|f| !f.name.is_empty())
                            && layout
                                .returns
                                .iter()
                                .map(|f| &f.name)
                                .collect::<BTreeSet<_>>()
                                .len()
                                == self.wires.len(),
                }
                && std::iter::once(&self.opening)
                    .chain(&self.wires)
                    .collect::<BTreeSet<_>>()
                    .len()
                    == self.wires.len() + 1
                && crate::artifacts::digest(&serde_json::to_vec(layout)?) == self.interface_digest,
            "invalid call continuation"
        );
        let hidden = std::iter::once((&self.opening, "Native")).chain(
            self.wires
                .iter()
                .zip(&layout.returns)
                .map(|(wire, field)| (wire, field.ty.as_str())),
        );
        ensure!(
            plan.circuit.inputs.len() == inputs.len() + 1 + self.wires.len()
                && plan
                    .circuit
                    .inputs
                    .iter()
                    .skip(inputs.len())
                    .all(|i| i.visibility == "private" && !inputs.contains_key(&i.name))
                && plan
                    .circuit
                    .inputs
                    .iter()
                    .skip(inputs.len())
                    .map(|i| (&i.name, i.ty.as_str()))
                    .eq(hidden),
            "caller inputs must exclude continuation wires"
        );
        Ok(())
    }
}

pub struct Material {
    pub bundle: VerifiedBundle,
    pub parameters: TrustedParameters,
}

impl Material {
    fn selection(&self) -> CompositionMaterial<'_> {
        CompositionMaterial {
            bundle: &self.bundle,
            parameters: &self.parameters,
        }
    }
}

pub(super) struct PreparedCall {
    intent: NativeIntent,
    child: Option<Material>,
    outputs: SecretInputs,
}

#[cfg(test)]
impl PreparedCall {
    pub fn outputs(&self) -> &BTreeMap<String, Json> {
        &self.outputs.0
    }

    pub fn active(&self) -> bool {
        self.child.is_some()
    }
}

pub async fn prepare_and_prove(
    snapshot: &Snapshot,
    caller: ContractAddress,
    parent: &Material,
    inputs: &BTreeMap<String, Json>,
    ttl: u64,
    resolve: impl FnOnce(ContractAddress, &str) -> Result<Material>,
) -> Result<(ProvedIntent, BTreeMap<String, Json>)> {
    let mut prepared = prepare_call(snapshot, caller, parent, inputs, ttl, resolve)?;
    let mut selections = vec![parent.selection()];
    if let Some(child) = &prepared.child {
        selections.push(child.selection());
    }
    let proof = PreparedComposition::from_intent(prepared.intent, &snapshot.state, &selections)?;
    let proved = proof
        .prove_locally(OsRng, futures::future::pending())
        .await?;
    Ok((proved, std::mem::take(&mut prepared.outputs.0)))
}

fn resume_site<T>(
    site: &Site,
    env: &crate::Environment,
    resolve: impl FnOnce(&mut SecretInputs) -> Result<T>,
) -> Result<(SecretInputs, Option<T>)> {
    let mut additions = SecretInputs(BTreeMap::new());
    let callee = if evaluate(&site.guard, env)?.boolean()? {
        Some(resolve(&mut additions)?)
    } else {
        additions.0.insert(site.opening.clone(), json!("0"));
        for (wire, field) in site.wires.iter().cloned().zip(&site.layout.returns) {
            additions.0.insert(
                wire,
                crate::value::inactive_read_value(&field.ty)?.public_json(),
            );
        }
        None
    };
    Ok((additions, callee))
}

fn caller_site(parent: &Material, inputs: &BTreeMap<String, Json>) -> Result<(Plan, Site)> {
    let bundle = &parent.bundle;
    ensure!(
        bundle.authenticated_manifest_sha256().is_some(),
        "untrusted caller"
    );
    ensure!(
        !bundle
            .manifest()
            .entries
            .iter()
            .any(|entry| matches!(entry.role, Role::WitnessBinding | Role::WitnessControl)),
        "caller witnesses forbidden"
    );
    let mut plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    ensure!(
        plan.continuations.len() == 1
            && plan.operations.iter().filter(|op| claims(op)).count() == 1,
        "expected one call site"
    );
    let site = plan.continuations.remove(0);
    site.validate(&plan, inputs)?;
    Ok((plan, site))
}

fn caller_context(
    snapshot: &Snapshot,
    caller: ContractAddress,
    parent: &Material,
    plan: &Plan,
) -> Result<(EntryPointBuf, QueryContext<Db>)> {
    let bundle = &parent.bundle;
    let entry = EntryPointBuf(plan.entrypoint.as_bytes().to_vec());
    let deployed = snapshot
        .state
        .contract
        .get(&caller)
        .context("missing caller")?;
    let key = bundle.check_keys(&parent.parameters)?;
    ensure!(
        deployed.operations.get(&entry).as_deref() == Some(&key.operation()),
        "wrong caller key"
    );
    let mut context = QueryContext::new(deployed.data.clone(), caller);
    context.call_context.balance = deployed.balance.clone();
    context.call_context.parent_block_hash = snapshot.block.parent_block_hash;
    context.call_context.tblock = snapshot.block.tblock;
    context.call_context.tblock_err = snapshot.block.tblock_err;
    context.call_context.last_block_time = snapshot.block.last_block_time;
    Ok((entry, context))
}

fn call_target(value: Value) -> Result<ContractAddress> {
    let Value::Bytes(bytes) = value else {
        anyhow::bail!("invalid call target")
    };
    Ok(ContractAddress(HashOutput(
        bytes
            .try_into()
            .map_err(|_| anyhow!("invalid call target"))?,
    )))
}

fn call_layout(fields: &[Field]) -> Vec<(String, String)> {
    fields
        .iter()
        .map(|field| (field.name.clone(), field.ty.clone()))
        .collect()
}

pub(super) fn prepare_call(
    snapshot: &Snapshot,
    caller: ContractAddress,
    parent: &Material,
    inputs: &BTreeMap<String, Json>,
    ttl: u64,
    resolve: impl FnOnce(ContractAddress, &str) -> Result<Material>,
) -> Result<PreparedCall> {
    let (plan, site) = caller_site(parent, inputs)?;
    let (entry, context) = caller_context(snapshot, caller, parent, &plan)?;
    let bundle = &parent.bundle;
    let parameters = &snapshot.state.parameters;
    let mut cursor =
        PreparationCursor::from_context(&plan, inputs, context.clone(), parameters, true)?;
    while !claims(
        plan.operations
            .get(cursor.next_operation)
            .context("missing claim")?,
    ) {
        ensure!(
            matches!(cursor.step()?, PreparationStep::Operation { .. }),
            "caller stopped before claim"
        );
    }
    let mut child = None;
    let (additions, callee) = resume_site(&site, &cursor.env, |additions| {
        let target = call_target(evaluate(&site.target, &cursor.env)?)?;
        let arguments = site
            .arguments
            .iter()
            .map(|arg| evaluate(arg, &cursor.env))
            .collect::<Result<Vec<_>>>()?;
        let method = &site.layout.method;
        let expected = snapshot
            .state
            .contract
            .get(&target)
            .context("missing callee")?;
        let material = resolve(target, method)?;
        material.bundle.check_keys(&material.parameters)?;
        let mut handle = PreparedCallee::prepare(
            CallSite {
                finalized_hash: &snapshot.finalized_hash,
                caller,
                target,
                method,
                parameters: &call_layout(&site.layout.parameters),
                returns: &site.layout.returns,
                group: site.layout.result_group.as_deref(),
            },
            snapshot,
            expected,
            &material.bundle,
            &arguments,
        )?;
        let callee = handle.resume()?;
        let checked = callee.checked();
        additions.0.insert(
            site.opening.clone(),
            json!(field_decimal(checked.communication_commitment_rand)),
        );
        for (wire, value) in site.wires.iter().cloned().zip(&callee.projections) {
            additions.0.insert(wire, value.public_json());
        }
        child = Some(material);
        Ok(callee)
    })?;
    cursor.supply_inputs(&additions.0)?;
    let execution = finish_preparation(cursor)?;
    let circuit = crate::load_circuit(bundle.file(Role::Circuit)?)?;
    let mut calls = vec![CheckedNativeCall {
        execution: &execution,
        circuit: &circuit,
        initial_context: context,
        entry_point: entry,
        communication_commitment_rand: nonzero_random(&mut OsRng)?,
    }];
    if let Some(callee) = &callee {
        calls.push(callee.checked());
    }
    let intent = assemble_checked_calls(&calls, parameters, ttl, &mut OsRng)?;
    Ok(PreparedCall {
        intent,
        child,
        outputs: SecretInputs(execution.returns_json()),
    })
}
