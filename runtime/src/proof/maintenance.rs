use super::*;

use super::maintenance_proposal::KeyUpdate;
impl WitnessContractTarget {
    /// Draft an owner-authorized change against the exact current contract state.
    pub fn propose_maintenance(
        &self,
        current: &CurrentStateContext,
        request: &MaintenanceRequest,
    ) -> Result<MaintenanceProposal> {
        let ttl = request.ttl;
        match &request.action {
            MaintenanceAction::ReplaceVerifier { operation } => {
                self.draft_verifier_key_replacement(current, operation, ttl)
            }
            MaintenanceAction::Lock {} => self.draft_installation(current, &[], true, ttl),
        }
    }

    pub(crate) fn prepare_installation(
        &self,
        current: &CurrentStateContext,
        names: &[String],
        signer: &base_crypto::schnorr::SigningKey,
        lock: bool,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<(NativeIntent, ContractStateBinding)> {
        self.draft_installation(current, names, lock, ttl)?
            .sign(signer, rng)
    }

    fn draft_installation(
        &self,
        current: &CurrentStateContext,
        names: &[String],
        lock: bool,
        ttl: u64,
    ) -> Result<MaintenanceProposal> {
        if ttl == 0
            || current.contract_set_identity != self.identity()
            || current.deployment_identity != self.inner.deployment_identity
            || current.state_schema_sha256 != self.inner.state_schema_sha256
            || current.address != self.contract_address()
            || (current.state.data != self.inner.ready_state.data
                && !(lock
                    && names.is_empty()
                    && current.state.maintenance_authority.counter > 0
                    && self.inner.replacement.as_ref().is_some_and(|(name, _)| {
                        self.inner.matches_staged_storage(&current.state, name)
                    })))
            || (current.state.balance != self.inner.ready_state.balance
                && !(lock
                    && names.is_empty()
                    && self.inner.replacement.is_some()
                    && current.state.maintenance_authority.counter > 0))
            || (names.is_empty() && !lock)
            || names.len() > self.inner.bundles.iter().count()
        {
            return Err(Error::BindingMismatch);
        }
        for pair in current.state.operations.iter() {
            let (entry, operation) = &*pair;
            if self.inner.ready_state.operations.get(&**entry).as_deref() != Some(&**operation) {
                return Err(Error::BindingMismatch);
            }
        }
        let mut expected = current.state.clone();
        expected.maintenance_authority.counter = expected
            .maintenance_authority
            .counter
            .checked_add(1)
            .ok_or(Error::BindingMismatch)?;
        let mut updates = Vec::new();
        let mut unique = std::collections::BTreeSet::new();
        for name in names {
            if !unique.insert(name) {
                return Err(Error::BindingMismatch);
            }
            let entry = EntryPointBuf(name.as_bytes().to_vec());
            if expected.operations.get(&entry).is_some() {
                return Err(Error::BindingMismatch);
            }
            let operation = self
                .inner
                .ready_state
                .operations
                .get(&entry)
                .ok_or(Error::BindingMismatch)?;
            updates.push(KeyUpdate::Insert(
                entry.clone(),
                self.circuit_verifier(name)?,
            ));
            expected.operations = expected.operations.insert(entry, (*operation).clone());
        }
        if lock {
            if expected.operations != self.inner.ready_state.operations {
                return Err(Error::BindingMismatch);
            }
            let counter = expected.maintenance_authority.counter;
            expected.maintenance_authority = self.inner.ready_state.maintenance_authority.clone();
            expected.maintenance_authority.counter = counter;
            updates.push(KeyUpdate::ReplaceAuthority(
                expected.maintenance_authority.clone(),
            ));
        }
        self.maintenance_proposal(current, &expected, updates, ttl)
    }

    pub(crate) fn prepare_authority_rotation(
        &self,
        current: &CurrentStateContext,
        signer: &base_crypto::schnorr::SigningKey,
        next_key: base_crypto::schnorr::VerifyingKey,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<(NativeIntent, ContractStateBinding)> {
        if ttl == 0
            || !self.maintenance_context_matches(current)
            || current.state.maintenance_authority.threshold != 1
            || current.state.maintenance_authority.committee
                != vec![ContractMaintenanceVerifyingKey::Schnorr(
                    signer.verifying_key(),
                )]
            || current.state.maintenance_authority.counter == u32::MAX
            || next_key == signer.verifying_key()
            || encode(&current.state)? != current.state_bytes
        {
            return Err(Error::BindingMismatch);
        }

        let next_counter = current.state.maintenance_authority.counter + 1;
        let next_authority = ContractMaintenanceAuthority {
            committee: vec![ContractMaintenanceVerifyingKey::Schnorr(next_key)],
            threshold: 1,
            counter: next_counter,
        };
        let mut expected = current.state.clone();
        expected.maintenance_authority = next_authority.clone();
        let address = coin_structure::contract::ContractAddress(base_crypto::hash::HashOutput(
            hex::decode(self.contract_address())
                .map_err(|_| Error::BindingMismatch)?
                .try_into()
                .map_err(|_| Error::BindingMismatch)?,
        ));
        let update = signed_authority_rotation(
            address,
            current.state.maintenance_authority.counter,
            next_authority,
            signer,
            rng,
        );
        let intent = NativeIntent::empty(rng, base_crypto::time::Timestamp::from_secs(ttl))
            .add_maintenance_update(update);
        Ok((intent, self.maintenance_binding(current, &expected)?))
    }

    pub(crate) fn prepare_verifier_key_replacement(
        &self,
        current: &CurrentStateContext,
        operation: &str,
        signer: &base_crypto::schnorr::SigningKey,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<(NativeIntent, ContractStateBinding)> {
        self.draft_verifier_key_replacement(current, operation, ttl)?
            .sign(signer, rng)
    }

    fn draft_verifier_key_replacement(
        &self,
        current: &CurrentStateContext,
        operation: &str,
        ttl: u64,
    ) -> Result<MaintenanceProposal> {
        if ttl == 0
            || current.contract_set_identity != self.identity()
            || current.deployment_identity != self.inner.deployment_identity
            || current.state_schema_sha256 != self.inner.state_schema_sha256
            || current.address != self.contract_address()
            || !self
                .inner
                .matches_staged_state(&current.state, operation, false)
            || encode(&current.state)? != current.state_bytes
        {
            return Err(Error::BindingMismatch);
        }

        let entry = EntryPointBuf(operation.as_bytes().to_vec());
        let old = current
            .state
            .operations
            .get(&entry)
            .ok_or(Error::BindingMismatch)?;
        let next = self
            .inner
            .ready_state
            .operations
            .get(&entry)
            .ok_or(Error::BindingMismatch)?;
        if old.v4.is_none() || old.v4 == next.v4 {
            return Err(Error::BindingMismatch);
        }
        let mut expected = current.state.clone();
        expected.operations = expected.operations.insert(entry.clone(), (*next).clone());
        if expected.operations != self.inner.ready_state.operations {
            return Err(Error::BindingMismatch);
        }
        expected.maintenance_authority.counter = expected
            .maintenance_authority
            .counter
            .checked_add(1)
            .ok_or(Error::BindingMismatch)?;

        let updates = vec![
            KeyUpdate::Remove(entry.clone()),
            KeyUpdate::Insert(entry, self.circuit_verifier(operation)?),
        ];
        self.maintenance_proposal(current, &expected, updates, ttl)
    }

    pub(super) fn maintenance_context_matches(&self, current: &CurrentStateContext) -> bool {
        current.contract_set_identity == self.identity()
            && current.deployment_identity == self.inner.deployment_identity
            && current.state_schema_sha256 == self.inner.state_schema_sha256
            && current.address == self.contract_address()
            && current.state.operations == self.inner.ready_state.operations
            && supported_maintenance_authority(&current.state.maintenance_authority)
    }
}
pub(super) fn signed_authority_rotation(
    address: coin_structure::contract::ContractAddress,
    counter: u32,
    next_authority: ContractMaintenanceAuthority,
    signer: &base_crypto::schnorr::SigningKey,
    rng: &mut (impl Rng + CryptoRng),
) -> ledger::structure::MaintenanceUpdate<Db> {
    use ledger::structure::{MaintenanceUpdate, SingleUpdate};

    let mut update = MaintenanceUpdate::<Db> {
        address,
        updates: vec![SingleUpdate::ReplaceAuthority(next_authority)].into(),
        counter,
        signatures: vec![].into(),
    };
    let signature = Signature::Schnorr(signer.sign(rng, &update.data_to_sign()));
    update.signatures = vec![ledger::structure::SignaturesValue(0, signature)].into();
    update
}
