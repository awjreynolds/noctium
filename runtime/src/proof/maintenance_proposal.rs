use super::*;
use base_crypto::schnorr::{SigningKey, VerifyingKey};
use ledger::structure::{
    ContractOperationVersion, ContractOperationVersionedVerifierKey, MaintenanceUpdate,
    SingleUpdate,
};
use serde::Deserialize;
use storage::storage::Array;

/// A change the current single-key maintenance authority may authorize.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
#[serde(tag = "kind", rename_all = "camelCase", deny_unknown_fields)]
pub enum MaintenanceAction {
    ReplaceVerifier { operation: String },
    Lock {},
}

/// The host's request. `ttl` bounds the funded intent, not the owner's signature.
/// A holder can reuse the signature with a new TTL until the counter moves.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct MaintenanceRequest {
    abi_version: u32,
    pub action: MaintenanceAction,
    pub ttl: u64,
}

impl MaintenanceRequest {
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        let request: Self = serde_json::from_slice(bytes).map_err(|_| Error::InvalidIntent)?;
        if request.abi_version != 1 {
            return Err(Error::InvalidIntent);
        }
        Ok(request)
    }
}

pub(super) enum KeyUpdate {
    Remove(EntryPointBuf),
    Insert(EntryPointBuf, CircuitVerifier),
    ReplaceAuthority(ContractMaintenanceAuthority),
}

impl From<KeyUpdate> for SingleUpdate {
    fn from(update: KeyUpdate) -> Self {
        match update {
            KeyUpdate::Remove(entry) => {
                Self::VerifierKeyRemove(entry, ContractOperationVersion::V5)
            }
            KeyUpdate::Insert(entry, verifier) => Self::VerifierKeyInsert(
                entry,
                ContractOperationVersionedVerifierKey::V5(verifier.into_key()),
            ),
            KeyUpdate::ReplaceAuthority(authority) => Self::ReplaceAuthority(authority),
        }
    }
}

/// An unsigned maintenance update derived from one authenticated contract state.
///
/// The owner checks [`Self::summary`] and signs [`Self::signing_bytes`] wherever
/// the key lives. Only a signature from the current authority yields an intent.
///
/// The ledger's signed bytes cover the contract address, updates and counter. They
/// leave out the TTL and the current contract state. The summary's state digests and
/// prior verifier describe the held state for information. On one ledger history an
/// operation's verifier changes only through maintenance, which moves the counter.
pub struct MaintenanceProposal {
    update: MaintenanceUpdate<Db>,
    authority: VerifyingKey,
    binding: ContractStateBinding,
    ttl: u64,
}

impl MaintenanceProposal {
    pub fn signing_bytes(&self) -> Vec<u8> {
        self.update.data_to_sign()
    }

    /// Public facts for the owner's decision. Every field is derived from the
    /// update and binding that [`Self::authorize`] turns into a transaction.
    /// Only the address, updates and counter are inside the signature.
    pub fn summary(&self) -> Result<Json> {
        let current: ContractState<Db> = decode(
            self.binding
                .current_state_bytes()
                .ok_or(Error::BindingMismatch)?,
        )?;
        let expected: ContractState<Db> = decode(self.binding.expected_state())?;
        let mut changes = Vec::new();
        for pair in expected.operations.iter() {
            let (name, next) = &*pair;
            let prior = current.operations.get(&**name);
            if prior.as_deref() == Some(&**next) {
                continue;
            }
            changes.push(serde_json::json!({
                "operation": std::str::from_utf8(&name.0).map_err(|_| Error::BindingMismatch)?,
                "priorVerifierSha256": prior.as_deref().map(verifier_digest).transpose()?.flatten(),
                "nextVerifierSha256": verifier_digest(next)?,
            }));
        }
        for pair in current.operations.iter() {
            let (name, prior) = &*pair;
            if expected.operations.get(&**name).is_none() {
                changes.push(serde_json::json!({
                    "operation": std::str::from_utf8(&name.0).map_err(|_| Error::BindingMismatch)?,
                    "priorVerifierSha256": verifier_digest(prior)?,
                    "nextVerifierSha256": Json::Null,
                }));
            }
        }
        let mut authority = Vec::new();
        serialize::tagged_serialize(&self.authority, &mut authority)
            .map_err(|_| Error::InvalidIntent)?;
        let signing_bytes = self.signing_bytes();
        Ok(serde_json::json!({
            "abiVersion": 1,
            "profile": crate::profile::NAME,
            "contractAddress": self.binding.address,
            "counter": self.update.counter,
            "ttl": self.ttl.to_string(),
            "authorityKeyHex": hex::encode(authority),
            "currentStateSha256": hex::encode(Sha256::digest(
                self.binding.current_state_bytes().ok_or(Error::BindingMismatch)?,
            )),
            "expectedStateSha256": hex::encode(Sha256::digest(self.binding.expected_state())),
            "verifierChanges": changes,
            "locksContract": expected.maintenance_authority.committee.is_empty(),
            "signingBytesHex": hex::encode(&signing_bytes),
            "signingBytesSha256": hex::encode(Sha256::digest(&signing_bytes)),
        }))
    }

    /// Attach a canonical tagged Schnorr signature made by the current authority.
    pub(crate) fn authorize(
        &self,
        signature: &[u8],
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<(NativeIntent, ContractStateBinding)> {
        let signature: base_crypto::schnorr::Signature = decode(signature)?;
        if !self.authority.verify(&self.signing_bytes(), &signature) {
            return Err(Error::BindingMismatch);
        }
        let update = self
            .update
            .clone()
            .add_signature(0, Signature::Schnorr(signature));
        let intent = NativeIntent::empty(rng, base_crypto::time::Timestamp::from_secs(self.ttl))
            .add_maintenance_update(update);
        Ok((intent, self.binding.clone()))
    }

    pub(super) fn sign(
        self,
        signer: &SigningKey,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<(NativeIntent, ContractStateBinding)> {
        let signature = encode(&signer.sign(rng, &self.signing_bytes()))?;
        self.authorize(&signature, rng)
    }
}

fn state_after(current: &ContractState<Db>, updates: &[KeyUpdate]) -> Result<ContractState<Db>> {
    let mut state = current.clone();
    let counter = state.maintenance_authority.counter.checked_add(1);
    state.maintenance_authority.counter = counter.ok_or(Error::BindingMismatch)?;
    for update in updates {
        match update {
            KeyUpdate::Remove(entry) => state.operations = state.operations.remove(entry),
            KeyUpdate::Insert(entry, verifier) => {
                let operation = verifier.operation();
                state.operations = state.operations.insert(entry.clone(), operation);
            }
            KeyUpdate::ReplaceAuthority(authority) => {
                state.maintenance_authority = authority.clone();
            }
        }
    }
    Ok(state)
}

fn verifier_digest(operation: &ContractOperation) -> Result<Option<String>> {
    operation
        .v4
        .as_ref()
        .map(|verifier| Ok(hex::encode(Sha256::digest(encode(verifier)?))))
        .transpose()
}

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

    pub(super) fn maintenance_proposal(
        &self,
        current: &CurrentStateContext,
        expected: &ContractState<Db>,
        updates: Vec<KeyUpdate>,
        ttl: u64,
    ) -> Result<MaintenanceProposal> {
        let authority = &current.state.maintenance_authority;
        let [ContractMaintenanceVerifyingKey::Schnorr(key)] = authority.committee.as_slice() else {
            return Err(Error::BindingMismatch);
        };
        if authority.threshold != 1 {
            return Err(Error::BindingMismatch);
        }
        if state_after(&current.state, &updates)? != *expected {
            return Err(Error::BindingMismatch);
        }
        Ok(MaintenanceProposal {
            update: MaintenanceUpdate {
                address: parse_contract_address(self.contract_address())?,
                updates: updates.into_iter().map(SingleUpdate::from).collect(),
                counter: authority.counter,
                signatures: Array::from(vec![]),
            },
            authority: key.clone(),
            binding: self.maintenance_binding(current, expected)?,
            ttl,
        })
    }

    pub(super) fn maintenance_binding(
        &self,
        current: &CurrentStateContext,
        expected: &ContractState<Db>,
    ) -> Result<ContractStateBinding> {
        Ok(ContractStateBinding {
            contract_set_identity: self.identity().to_owned(),
            deployment_identity: self.inner.deployment_identity.clone(),
            state_schema_sha256: self.inner.state_schema_sha256.clone(),
            address: self.contract_address().to_owned(),
            operation: "__noctium_maintenance".into(),
            context_identity: current.identity.clone(),
            current_state_sha256: Some(hex::encode(Sha256::digest(&current.state_bytes))),
            current_state: Some(current.state_bytes.clone()),
            expected_state: encode(expected)?,
            deployment: false,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::refusal::refused;
    use rand::{SeedableRng, rngs::StdRng};

    const TTL: u64 = 1800;

    #[test]
    fn replacement_preserves_written_map_and_moved_coins() {
        use base_crypto::hash::HashOutput;
        use coin_structure::coin::{TokenType, UnshieldedTokenType};
        use onchain_runtime::state::{ChargedState, StateValue};
        use storage::{arena::Sp, storage::HashMap};
        let fixture: serde_json::Value = serde_json::from_str(include_str!(
            "../../../tests/native-second-authority-rotation-state-fixture.json"
        ))
        .unwrap();
        let bytes = fixture["authorityStateFixture"]["replacement"]["contractStateHex"]
            .as_str()
            .unwrap();
        let mut current: ContractState<Db> = decode(&hex::decode(bytes).unwrap()).unwrap();
        let entry = EntryPointBuf(b"updateValue".to_vec());
        let other = EntryPointBuf(b"readValue".to_vec());
        let key = current.operations.get(&other).unwrap().v4.clone().unwrap();
        let token = TokenType::Unshielded(UnshieldedTokenType(HashOutput([1; 32])));
        current.balance = current.balance.insert(token, 91);
        current.data = ChargedState::new(StateValue::Map(
            HashMap::new().insert(1u8.into(), StateValue::Cell(Sp::new(7u8.into()))),
        ));
        let next = state_after(
            &current,
            &[
                KeyUpdate::Remove(entry.clone()),
                KeyUpdate::Insert(entry.clone(), CircuitVerifier::for_test(key)),
            ],
        )
        .unwrap();
        assert_ne!(next.operations.get(&entry), current.operations.get(&entry));
        assert_eq!(next.operations.get(&other), current.operations.get(&other));
        assert_eq!(next.data, current.data);
        assert_eq!(next.balance, current.balance);
        assert_eq!(
            next.maintenance_authority.counter,
            current.maintenance_authority.counter + 1
        );
    }

    fn proposal(owner: &SigningKey, counter: u32, state: &[u8], ttl: u64) -> MaintenanceProposal {
        let locked = ContractMaintenanceAuthority {
            committee: vec![],
            threshold: 1,
            counter: counter + 1,
        };
        MaintenanceProposal {
            update: MaintenanceUpdate {
                address: parse_contract_address(&"c".repeat(64)).unwrap(),
                updates: Array::from(vec![SingleUpdate::ReplaceAuthority(locked)]),
                counter,
                signatures: Array::from(vec![]),
            },
            authority: owner.verifying_key(),
            binding: ContractStateBinding::test_deployment("c".repeat(64), state.to_vec()),
            ttl,
        }
    }

    fn signed(key: &SigningKey, bytes: &[u8], rng: &mut StdRng) -> Vec<u8> {
        encode(&key.sign(rng, bytes)).unwrap()
    }

    #[test]
    fn maintenance_authorization_needs_the_owners_exact_signature() {
        let mut rng = StdRng::seed_from_u64(13);
        let owner = SigningKey::sample(&mut rng);
        let foreign = SigningKey::sample(&mut rng);
        let proposal = proposal(&owner, 3, b"state", TTL);
        let message = proposal.signing_bytes();
        let valid = signed(&owner, &message, &mut rng);
        let mut altered = message.clone();
        *altered.last_mut().unwrap() ^= 1;
        let mut trailing = valid.clone();
        trailing.push(0);
        for (label, refused, reason) in [
            (
                "foreign key",
                signed(&foreign, &message, &mut rng),
                "noctium_proof_BindingMismatch",
            ),
            (
                "altered bytes",
                signed(&owner, &altered, &mut rng),
                "noctium_proof_BindingMismatch",
            ),
            ("trailing byte", trailing, "noctium_proof_InvalidArtifacts"),
            (
                "truncated",
                valid[..valid.len() - 1].to_vec(),
                "noctium_proof_InvalidArtifacts",
            ),
            ("empty", Vec::new(), "noctium_proof_InvalidArtifacts"),
        ] {
            crate::refusal::refused_in(label, proposal.authorize(&refused, &mut rng), reason);
        }
        let (intent, _) = proposal.authorize(&valid, &mut rng).unwrap();
        let Some(ContractAction::Maintain(update)) = intent.actions.iter_deref().next() else {
            panic!("missing maintenance")
        };
        assert_eq!(update.data_to_sign(), message);
        assert_eq!(update.signatures.len(), 1);
    }

    #[test]
    fn maintenance_signature_binds_the_counter_but_not_the_state_or_ttl() {
        let mut rng = StdRng::seed_from_u64(14);
        let owner = SigningKey::sample(&mut rng);
        let original = proposal(&owner, 3, b"before a call", TTL);
        let signature = signed(&owner, &original.signing_bytes(), &mut rng);
        let later = proposal(&owner, 3, b"after a call", TTL + 1);
        assert_eq!(later.signing_bytes(), original.signing_bytes());
        let (intent, binding) = later.authorize(&signature, &mut rng).unwrap();
        assert_eq!(binding.expected_state(), b"after a call");
        assert_eq!(intent.ttl, base_crypto::time::Timestamp::from_secs(TTL + 1));

        let moved = proposal(&owner, 4, b"before a call", TTL);
        assert_ne!(moved.signing_bytes(), original.signing_bytes());
        refused(moved.authorize(&signature, &mut rng), "BindingMismatch");
    }
}
