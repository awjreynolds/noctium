use super::*;

struct Stored(Vec<u8>);

impl client::JournalStore for Stored {
    async fn load(
        &self,
        _: &str,
    ) -> std::result::Result<client::StoredRecord, client::HostFailure> {
        Ok(client::StoredRecord {
            private_bytes: self.0.clone().into(),
            revision: 2,
        })
    }

    async fn persist(
        &self,
        _: &client::RecoveryRecord,
        _: Option<u64>,
    ) -> std::result::Result<client::StoreAcknowledgement, client::HostFailure> {
        Err(client::HostFailure)
    }

    async fn compare_exchange(
        &self,
        _: &client::RecoveryRecord,
    ) -> std::result::Result<client::CasReceipt, client::HostFailure> {
        Err(client::HostFailure)
    }
}

/// Reload one attempt as a new process would, in the phase its journal reached.
pub(super) fn journaled(
    sealed: &funding::SealedTransaction,
    state: &[u8],
    operation: &str,
    phase: &str,
    commit: bool,
) -> SubmissionAttempt {
    let id = "a".repeat(64);
    let policy = NetworkPolicy {
        network_id: "local-test".into(),
        genesis: "1".repeat(64),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
        max_dust: 1,
    };
    let bytes = encode(sealed).unwrap();
    let bound = client::PublicTransactionReference::from_bytes(policy, &bytes, 20, state)
        .unwrap()
        .bound_view();
    let context = serde_json::json!({
        "protocolVersion": 1, "namespace": "test", "baseRevision": "r0", "attemptId": id,
        "capabilities": [{
            "id": "store", "namespace": "test", "keyPrefix": "cache/", "operations": [host::CAS]
        }], "operations": [], "providers": [], "commitCapability": "store"
    });
    let mut runtime = host::Runtime::new(
        serde_json::from_value(context).unwrap(),
        &BTreeMap::new(),
        bound.contract_address().into(),
        operation.into(),
    )
    .unwrap();
    runtime.execution_finished(true).unwrap();
    let attempt = SubmissionAttempt::new(bound, &id, &mut runtime).unwrap();
    let mut record: Json =
        serde_json::from_slice(&attempt.record().private_bytes().unwrap()).unwrap();
    record["phase"] = phase.into();
    if commit {
        record["cas"] = serde_json::json!({
            "identity": record["identity"], "revision": "r1", "committed": phase != "Conflicted"
        });
    }
    let store = Stored(serde_json::to_vec(&record).unwrap());
    block_on(SubmissionAttempt::recover(&store, &id)).unwrap()
}

pub(super) fn finalized(attempt: &SubmissionAttempt) -> FinalizedReceipt {
    let transaction = attempt.transaction();
    let policy = transaction.policy();
    FinalizedReceipt {
        chain: ChainIdentity {
            network_id: policy.network_id.clone(),
            genesis: policy.genesis.clone(),
            spec_version: policy.spec_version,
            transaction_version: policy.transaction_version,
            profile: policy.profile.clone(),
        },
        block_hash: "2".repeat(64),
        height: 21,
        finalized_hash: "3".repeat(64),
        finalized_height: 22,
        extrinsic_hash: "4".repeat(64),
        extrinsic_index: 2,
        transaction_id: transaction.transaction_id().into(),
        intent_id: transaction.intent_id().into(),
        contract_address: transaction.contract_address().into(),
        event: transaction.event(),
        contract_state: transaction.expected_state().to_vec(),
        secondary_states: BTreeMap::new(),
    }
}
