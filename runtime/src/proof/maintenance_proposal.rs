use super::*;
use base_crypto::schnorr::{SigningKey, VerifyingKey};
use ledger::structure::{MaintenanceUpdate, SingleUpdate};
use serde::Deserialize;
use storage::storage::Array;

/// A change the current single-key maintenance authority may authorize.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
#[serde(tag = "kind", rename_all = "camelCase", deny_unknown_fields)]
pub enum MaintenanceAction {
    ReplaceVerifier { operation: String },
    Lock {},
}

/// The host's request. `ttl` bounds the funded intent. The ledger's maintenance
/// signature covers the address, updates and counter, but not the TTL.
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

/// An unsigned maintenance update derived from one authenticated contract state.
///
/// The owner checks [`Self::summary`] and signs [`Self::signing_bytes`] wherever
/// the key lives. Only a signature from the current authority yields an intent.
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

fn verifier_digest(operation: &ContractOperation) -> Result<Option<String>> {
    operation
        .v3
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
        updates: Vec<SingleUpdate>,
        ttl: u64,
    ) -> Result<MaintenanceProposal> {
        let authority = &current.state.maintenance_authority;
        let [ContractMaintenanceVerifyingKey::Schnorr(key)] = authority.committee.as_slice() else {
            return Err(Error::BindingMismatch);
        };
        if authority.threshold != 1 {
            return Err(Error::BindingMismatch);
        }
        Ok(MaintenanceProposal {
            update: MaintenanceUpdate {
                address: parse_contract_address(self.contract_address())?,
                updates: Array::from(updates),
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
