use super::{
    codec::hash_text,
    error::{Result, WitnessPreparationError},
    image::DEVELOPMENT_GENESIS,
    node::Node,
    observed::{ObservedInclusion, ObservedSnapshot},
};
use crate::client::{Observation, Snapshot};
use serde_json::json;

impl Node {
    /// Submit the exact bytes already sealed by the development host's approval service.
    pub async fn submit_development_reference(
        &self,
        reference: &crate::client::PublicTransactionReference,
        approved: &crate::funding::SealedTransaction,
    ) -> std::result::Result<crate::client::Submission, crate::client::HostFailure> {
        use crate::client::HostFailure;

        if self.policy.genesis != DEVELOPMENT_GENESIS {
            return Err(HostFailure);
        }
        let bound = reference.development_submission_view()?;
        let mut sealed = Vec::new();
        serialize::tagged_serialize(approved, &mut sealed).map_err(|_| HostFailure)?;
        if bound.policy() != &self.policy || bound.bytes() != sealed.as_slice() {
            return Err(HostFailure);
        }
        crate::client::ChainAdapter::submit(self, &bound).await
    }

    pub fn observed_snapshot(&self) -> Result<ObservedSnapshot> {
        Ok(ObservedSnapshot {
            observer: self.observer.clone(),
            snapshot: self.sync()?,
        })
    }

    pub async fn observe_attempt_once(
        &self,
        attempt: &mut crate::client::SubmissionAttempt,
        runtime: &mut crate::host::Runtime,
        store: &impl crate::client::JournalStore,
    ) -> std::result::Result<
        Option<crate::client::ObservedReceipt<ObservedInclusion>>,
        crate::client::Error,
    > {
        use crate::client::ObservedReceipt;
        Ok(match attempt.observe_once(runtime, self, store).await? {
            Some(ObservedReceipt::Full(receipt)) => {
                let inclusion = ObservedInclusion {
                    observer: self.observer.clone(),
                    receipt: std::sync::Arc::new(receipt),
                };
                attempt.saved_inclusion = Some(inclusion.clone());
                Some(ObservedReceipt::Full(inclusion))
            }
            Some(ObservedReceipt::Partial(receipt)) => Some(ObservedReceipt::Partial(receipt)),
            None => None,
        })
    }

    /// Prepare a completed typed witness against this node's verified finalized snapshot.
    /// The caller cannot supply a clock value or a replacement block context.
    pub fn prepare_contract_witness_proof(
        &self,
        execution: &mut crate::witness_execution::WitnessExecution,
        rng: &mut (impl rand::Rng + rand::CryptoRng),
    ) -> std::result::Result<crate::witness_execution::WitnessProof, WitnessPreparationError> {
        let snapshot = self.sync().map_err(WitnessPreparationError::Node)?;
        execution
            .prepare_contract_proof_with_snapshot(&snapshot, &self.policy, rng)
            .map_err(WitnessPreparationError::Witness)
    }
}

// Pool refusal after an unknown broadcast does not establish absence of ledger effects.
pub(super) fn pool_submission(
    code: Option<i64>,
    observe: impl FnOnce() -> Result<Observation>,
) -> crate::client::Submission {
    let landed = || {
        matches!(
            observe(),
            Ok(Observation::Finalized(_) | Observation::Partial(_))
        )
    };
    if code == Some(1013) || (matches!(code, Some(1010..=1016)) && landed()) {
        crate::client::Submission::Broadcast
    } else {
        crate::client::Submission::Uncertain
    }
}

impl crate::client::ChainAdapter for Node {
    async fn snapshot(&self) -> std::result::Result<Snapshot, crate::client::HostFailure> {
        self.sync().map_err(|_| crate::client::HostFailure)
    }
    async fn submit(
        &self,
        transaction: &crate::client::BoundTransaction,
    ) -> std::result::Result<crate::client::Submission, crate::client::HostFailure> {
        use crate::client::{HostFailure, Submission};
        let at = hash_text(
            &self
                .rpc
                .call("chain_getFinalizedHead", json!([]))
                .map_err(|_| HostFailure)?,
        )
        .map_err(|_| HostFailure)?;
        self.policy
            .check(
                &self
                    .rpc
                    .chain_identity(&at, &self.policy.profile)
                    .map_err(|_| HostFailure)?,
            )
            .map_err(|_| HostFailure)?;
        self.check_runtime(&at).map_err(|_| HostFailure)?;
        let metadata = self.rpc.metadata(&at).map_err(|_| HostFailure)?;
        let extrinsic = metadata
            .extrinsic(transaction.bytes())
            .map_err(|_| HostFailure)?;
        let response = match self.rpc.send(&json!({"jsonrpc":"2.0","id":1,"method":"author_submitExtrinsic","params":[format!("0x{}",hex::encode(&extrinsic))]})) { Ok(response) => response, Err(_) => return Ok(Submission::Uncertain) };
        if response["id"] != 1 || response["jsonrpc"] != "2.0" {
            return Ok(Submission::Uncertain);
        }
        if let Some(error) = response.get("error") {
            let code = error["code"].as_i64();
            return Ok(pool_submission(code, || {
                self.finalized_observation(transaction)
            }));
        }
        use blake2::Digest;
        let expected = hex::encode(blake2::Blake2b::<blake2::digest::consts::U32>::digest(
            &extrinsic,
        ));
        if hash_text(&response["result"]).ok().as_deref() == Some(expected.as_str()) {
            Ok(Submission::Broadcast)
        } else {
            Ok(Submission::Uncertain)
        }
    }
    async fn observe(
        &self,
        transaction: &crate::client::BoundTransaction,
    ) -> std::result::Result<crate::client::Observation, crate::client::HostFailure> {
        self.finalized_observation(transaction)
            .map_err(|_| crate::client::HostFailure)
    }
}
