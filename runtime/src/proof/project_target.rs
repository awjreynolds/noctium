use super::*;
#[cfg(feature = "localnet")]
use crate::CompilerRecord;
use crate::client::{ContractEvent, SubmissionAttempt};
#[cfg(feature = "localnet")]
use onchain_runtime::context::QueryContext;

fn saved_deployment(attempt: &SubmissionAttempt) -> Result<ledger::structure::ContractDeploy<Db>> {
    let transaction = attempt.transaction();
    if transaction.event() != ContractEvent::Deploy
        || transaction.policy().profile != crate::profile::NAME
    {
        return Err(Error::BindingMismatch);
    }
    let sealed: crate::funding::SealedTransaction = decode(transaction.bytes())?;
    let ledger::structure::Transaction::Standard(sealed) = sealed else {
        return Err(Error::BindingMismatch);
    };
    let intent = sealed
        .intents
        .get(&crate::funding::CONTRACT_SEGMENT)
        .ok_or(Error::BindingMismatch)?;
    if intent.actions.len() != 1 {
        return Err(Error::BindingMismatch);
    }
    let Some(ContractAction::Deploy(deployment)) = intent.actions.iter_deref().next() else {
        return Err(Error::BindingMismatch);
    };
    if hex::encode(deployment.address().0.0) != transaction.contract_address()
        || encode(&deployment.initial_state)? != transaction.expected_state()
    {
        return Err(Error::BindingMismatch);
    }
    Ok((**deployment).clone())
}

impl WitnessContractTarget {
    /// Authenticate the original deployment from a trusted durable attempt.
    /// Receipt and private-CAS recovery remain necessary before state admission.
    pub fn restore_deployment(
        self,
        attempt: &SubmissionAttempt,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let deployment = saved_deployment(attempt)?;
        let mut inner = Arc::try_unwrap(self.inner).map_err(|_| Error::BindingMismatch)?;
        inner.deployment = inner
            .deployment
            .with_retained_deployment(deployment, ttl, rng)
            .map_err(|_| Error::BindingMismatch)?;
        inner.deployment_identity = deployment_identity(inner.deployment.intent())?;
        Ok(Self {
            inner: Arc::new(inner),
        })
    }

    #[cfg(any(test, feature = "localnet"))]
    pub(crate) fn from_saved_deployment(
        bundles: ContractBundleSet,
        original_bundle: &str,
        attempt: &SubmissionAttempt,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        if bundles.identity() != original_bundle {
            return Err(Error::BindingMismatch);
        }
        let AuthenticatedOperations {
            contract,
            state_schema_sha256,
            operations,
            plan,
        } = AuthenticatedOperations::new(&bundles)?;
        let deployment = saved_deployment(attempt)?;
        let data = &deployment.initial_state.data;
        let slots = crate::root_layout::split_root(
            data.get_ref(),
            crate::ledger_schema::key_codec::root_entries(&plan),
        )
        .map_err(|_| Error::BindingMismatch)?;
        crate::ledger_schema::key_codec::validate_declared_opaque_bytes_state(&plan, data)
            .map_err(|_| Error::BindingMismatch)?;
        for (declaration, value) in plan.state.iter().zip(&slots) {
            if declaration.kind.get("cell").is_some() {
                crate::ledger_schema::record_values::root_cell_value(declaration, value)
                    .map_err(|_| Error::BindingMismatch)?;
            }
        }
        let mut expected = ContractState::<Db>::default().operations;
        for (name, operation) in operations {
            expected = expected.insert(EntryPointBuf(name.into_bytes()), operation);
        }
        if deployment.initial_state.operations != expected {
            return Err(Error::BindingMismatch);
        }
        let deployment = crate::assembly::PreparedOperationMapDeployment::from_deployment(
            contract, deployment, ttl, rng,
        )
        .map_err(|_| Error::InvalidIntent)?;
        Ok(Self {
            inner: Arc::new(WitnessContractInner {
                replacement: None,
                initial_keys_checked: true,
                bundles,
                deployment_identity: deployment_identity(deployment.intent())?,
                ready_state: deployment.ready_state().map_err(|_| Error::InvalidIntent)?,
                deployment,
                state_schema_sha256,
            }),
        })
    }

    pub fn with_authority(
        self,
        authority: ContractMaintenanceAuthority,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let mut inner = Arc::try_unwrap(self.inner).map_err(|_| Error::BindingMismatch)?;
        if inner.replacement.is_some() {
            return Err(Error::BindingMismatch);
        }
        inner.deployment = inner
            .deployment
            .with_authority(authority, ttl, rng)
            .map_err(|_| Error::InvalidIntent)?;
        inner.ready_state = inner
            .deployment
            .ready_state()
            .map_err(|_| Error::InvalidIntent)?;
        inner.deployment_identity = deployment_identity(inner.deployment.intent())?;
        Ok(Self {
            inner: Arc::new(inner),
        })
    }
}

#[cfg(feature = "localnet")]
fn name_ledger_assertions(plan: &mut Plan, source: &[u8], record: &CompilerRecord) -> Option<()> {
    #[derive(serde::Deserialize)]
    struct Assertions {
        guards: Vec<crate::Expr>,
    }
    let messages = &record.assertion_diagnostics;
    let Assertions { guards } = serde_json::from_slice(source).ok()?;
    if plan.circuit.diagnostics.is_empty() && guards.len() == messages.len() {
        plan.circuit.diagnostics = guards.into_iter().zip(messages.clone()).collect();
    }
    Some(())
}

#[cfg(feature = "localnet")]
impl ContractOperationTarget {
    pub(crate) fn refused_assertion(
        &self,
        current: &CurrentStateContext,
        inputs: &BTreeMap<String, Json>,
        snapshot: &Snapshot,
    ) -> Option<String> {
        let bundle = self.bundle().ok()?;
        let record = CompilerRecord::from_metadata(
            bundle.file(Role::Metadata).ok()?,
            self.inner.bundles.contract_name(),
            &self.operation,
        )
        .ok()?;
        let (mut plan, circuit) = record
            .load(
                bundle.file(Role::Plan).ok()?,
                bundle.file(Role::Circuit).ok()?,
            )
            .ok()?;
        if bundle.file(Role::WitnessControl).is_ok() {
            name_ledger_assertions(&mut plan, bundle.file(Role::Plan).ok()?, &record)?;
        }
        let address = parse_contract_address(self.contract_address()).ok()?;
        let mut context = QueryContext::new(current.state.data.clone(), address);
        context.call_context.balance = current.state.balance.clone();
        context.call_context.tblock = snapshot.block.tblock;
        context.call_context.tblock_err = snapshot.block.tblock_err;
        context.call_context.parent_block_hash = snapshot.block.parent_block_hash;
        context.call_context.last_block_time = snapshot.block.last_block_time;
        let execution =
            crate::prepare_with_context(&plan, inputs, context, &snapshot.state.parameters).ok()?;
        crate::check(&execution, &circuit).err()?;
        execution.failed_assertion_message()
    }
}

#[cfg(test)]
#[path = "project_target_tests.rs"]
mod tests;

#[cfg(feature = "localnet")]
impl PreparedProof {
    pub(crate) fn public_transition(&self) -> Option<(&[u8], &[u8])> {
        let binding = self.contract_binding.as_ref()?;
        Some((binding.current_state_bytes()?, binding.expected_state()))
    }
}
