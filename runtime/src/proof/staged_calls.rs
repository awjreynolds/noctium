//! Explicit calls on the two authenticated revisions of a staged verifier replacement.
use super::*;
use crate::root_layout::split_root;
use anyhow::ensure;
use onchain_runtime::state::ChargedState;

fn matches_staged_identity(state: &ContractState<Db>, expected: &ContractState<Db>) -> bool {
    state.operations == expected.operations && state.balance == expected.balance
        && state.maintenance_authority == expected.maintenance_authority
}

impl WitnessContractInner {
    // Bootstrap installations allow a partial operation set. A staged deployment
    // starts complete and its first update replaces only the selected verifier.
    pub(super) fn admits_maintenance_successor(&self, state: &ContractState<Db>) -> bool {
        let Some((name, _)) = &self.replacement else {
            return true;
        };
        match state.maintenance_authority.counter {
            0 => false,
            1 => self.matches_staged_state(state, name, true),
            _ => {
                state.balance == self.ready_state.balance
                    && state.operations.size() == self.ready_state.operations.size()
                    && (!state.maintenance_authority.committee.is_empty()
                        || state.operations == self.ready_state.operations)
                    && self.matches_staged_storage(state, name)
            }
        }
    }

    pub(super) fn matches_staged_state(
        &self,
        state: &ContractState<Db>,
        operation: &str,
        successor: bool,
    ) -> bool {
        let Some((name, _)) = &self.replacement else {
            return false;
        };
        if operation != name {
            return false;
        }
        let Ok(mut expected) = self.deployment.ready_state() else {
            return false;
        };
        if successor {
            expected.operations = self.ready_state.operations.clone();
            expected.maintenance_authority.counter = 1;
        }
        if !matches_staged_identity(state, &expected) {
            return false;
        }
        self.matches_staged_storage(state, operation)
    }

    pub(super) fn matches_staged_storage(
        &self,
        state: &ContractState<Db>,
        operation: &str,
    ) -> bool {
        let expected = &self.ready_state;
        if state.data == expected.data {
            return true;
        }
        let Some(plan) = self
            .bundles
            .operation(operation)
            .and_then(|bundle| bundle.file(Role::Plan).ok())
            .and_then(|bytes| serde_json::from_slice::<Plan>(bytes).ok())
        else {
            return false;
        };
        check_staged_storage(&plan, &expected.data, &state.data).is_ok()
    }
}

fn check_staged_storage(
    plan: &Plan,
    deployed: &ChargedState<Db>,
    current: &ChargedState<Db>,
) -> anyhow::Result<()> {
    let entries = crate::root_entries(plan);
    let before = split_root(deployed.get_ref(), entries)?;
    let after = split_root(current.get_ref(), entries)?;
    crate::validate_declared_opaque_bytes_state(plan, current)?;
    crate::constructor::check_sealed_state(plan, deployed, current)?;
    for (declaration, (before, after)) in plan.state.iter().zip(before.iter().zip(&after)) {
        let name = &declaration.name;
        ensure!(
            before == after || declaration.kind.get("cell").is_some(),
            "field {name} is not a scalar cell and differs from the deployment"
        );
        ensure!(
            before == after || crate::collection_ffi::root_cell_value(declaration, after).is_ok(),
            "cell {name} holds no value of its type"
        );
    }
    Ok(())
}

impl ContractOperationTarget {
    #[cfg(test)]
    pub(crate) fn prepare_staged_verifier_call(
        &self,
        current: &mut Option<CurrentStateContext>,
        bundle: &VerifiedBundle,
        parameters: &TrustedParameters,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<PreparedProof> {
        let inputs = SecretInputs(inputs);
        let state = current.as_ref().ok_or(Error::BindingMismatch)?;
        let (_, prior) = self
            .inner
            .replacement
            .as_ref()
            .ok_or(Error::BindingMismatch)?;
        let manifest = bundle
            .authenticated_manifest_sha256()
            .ok_or(Error::UnauthenticatedBundle)?;
        let successor = manifest == self.manifest;
        if (!successor && manifest != prior)
            || bundle.file(Role::WitnessControl).is_ok()
            || state.contract_set_identity != self.contract_set_identity()
            || state.deployment_identity != self.deployment_identity()
            || state.state_schema_sha256 != self.state_schema_sha256()
            || state.address != self.contract_address()
            || encode(&state.state)? != state.state_bytes
            || !self
                .inner
                .matches_staged_state(&state.state, &self.operation, successor)
        {
            return Err(Error::BindingMismatch);
        }
        let material = Material::retained(bundle)?;
        if material.entrypoint != self.operation
            || material.circuit.k() != self.k
            || parameters.k() != self.k
            || parameters.sha256() != self.proof_parameters_sha256
        {
            return Err(Error::InvalidParameters);
        }
        let prepared = PreparedProof::from_checked_contract_call(
            self,
            state,
            inputs,
            material,
            bundle,
            &state.state,
            chain_parameters,
            None,
            None,
            rng,
        )?;
        // A call must not consume the token if its successor cannot be admitted on recovery.
        let binding = prepared
            .contract_binding
            .as_ref()
            .ok_or(Error::BindingMismatch)?;
        let predicted = decode(binding.expected_state())?;
        if !self
            .inner
            .matches_staged_state(&predicted, &self.operation, successor)
        {
            return Err(Error::BindingMismatch);
        }
        current.take();
        Ok(prepared)
    }
}

#[cfg(test)]
mod tests;
