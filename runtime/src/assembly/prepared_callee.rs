use super::*;
use crate::client::Snapshot;
use crate::sha256::canonical_hash;
use crate::{Instruction, ScalarType, Value, prepare_with_context};
use coin_structure::contract::ContractAddress;

pub(crate) struct CallSite<'a> {
    pub finalized_hash: &'a str,
    pub caller: ContractAddress,
    pub target: ContractAddress,
    pub method: &'a str,
    pub parameters: &'a [(String, String)],
    pub returns: &'a [(String, String)],
}

pub(crate) struct PreparedCallee<'a> {
    pending: Option<Callee<'a>>,
}

pub(crate) struct Callee<'a> {
    snapshot: &'a Snapshot,
    context: QueryContext<Db>,
    circuit: CheckedCircuit,
    execution: Execution,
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

fn callee_inputs(
    plan: &Plan,
    site: &CallSite<'_>,
    arguments: &[Value],
) -> Result<BTreeMap<String, Json>> {
    ensure!(
        plan.call_inputs.len() == site.parameters.len() && arguments.len() == site.parameters.len(),
        "callee argument count mismatch"
    );
    let mut inputs = BTreeMap::new();
    for ((name, (expected, ty)), value) in
        plan.call_inputs.iter().zip(site.parameters).zip(arguments)
    {
        ensure!(
            name == expected
                && plan
                    .circuit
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
    ensure!(
        plan.return_views.is_empty()
            && plan
                .returns
                .iter()
                .map(|o| (&o.name, &o.ty))
                .eq(site.returns.iter().map(|(name, ty)| (name, ty))),
        "callee return layout mismatch"
    );
    Ok(inputs)
}

impl<'a> PreparedCallee<'a> {
    pub(crate) fn prepare(
        site: CallSite<'_>,
        snapshot: &'a Snapshot,
        expected: &ContractState<Db>,
        bundle: &VerifiedBundle,
        arguments: &[Value],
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
        let inputs = callee_inputs(&plan, &site, arguments)?;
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
        decode(execution.returns(), site.returns)?;
        let callee = Callee {
            snapshot,
            context,
            circuit,
            execution,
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
