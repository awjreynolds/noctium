//! Opt-in localnet evidence. Keep the empty host journal private and stop at receipt
//! acceptance. No private application write or CAS is part of this qualification.
use super::*;
use crate::{
    client::{Observation, ObservedReceipt},
    host::Runtime,
    lifecycle::Phase,
    localnet::journal::DirectoryJournal,
};
use std::cell::Cell;

const NAMESPACE: &str = "receipt-replay";

fn open(root: &Path) -> Result<DirectoryJournal> {
    DirectoryJournal::new(&root.join("journal"), Duration::from_secs(2))
        .map_err(|_| anyhow::anyhow!("open private replay journal"))
}

pub(super) fn runtime(
    bound: &BoundTransaction,
    entrypoint: &str,
    base_revision: &str,
) -> Result<Runtime> {
    let context = serde_json::from_value(json!({
        "protocolVersion": 1,
        "namespace": NAMESPACE,
        "baseRevision": base_revision,
        "attemptId": bound.transaction_id(),
        "capabilities": [{
            "id": "store",
            "namespace": NAMESPACE,
            "keyPrefix": "receipt-2665/",
            "operations": [crate::host::CAS]
        }],
        "operations": [],
        "providers": [],
        "commitCapability": "store"
    }))?;
    let mut runtime = Runtime::new(
        context,
        &BTreeMap::new(),
        bound.contract_address().to_owned(),
        entrypoint.into(),
    )?;
    runtime.execution_finished(true)?;
    Ok(runtime)
}

// Count adapter calls even when the RPC acknowledgement is lost. A retry must
// never reach the node during this run.
struct CountedChain<'a, C> {
    inner: &'a C,
    submissions: Cell<u32>,
}

impl<C: ChainAdapter> ChainAdapter for CountedChain<'_, C> {
    async fn snapshot(&self) -> Result<Snapshot, HostFailure> {
        self.inner.snapshot().await
    }

    async fn submit(&self, bound: &BoundTransaction) -> Result<Submission, HostFailure> {
        self.submissions.set(self.submissions.get() + 1);
        if self.submissions.get() != 1 {
            return Err(HostFailure);
        }
        self.inner.submit(bound).await
    }

    async fn observe(&self, bound: &BoundTransaction) -> Result<Observation, HostFailure> {
        self.inner.observe(bound).await
    }
}

pub(super) async fn finalize(
    node: &Node,
    bound: &BoundTransaction,
    entrypoint: &str,
    root: Option<&Path>,
) -> Result<(FinalizedReceipt, Option<Value>)> {
    let Some(root) = root else {
        return Ok((super::finalize(node, bound).await?, None));
    };
    let (receipt, report) = submit_and_observe(node, bound, entrypoint, root).await?;
    Ok((receipt, Some(report)))
}

async fn submit_and_observe(
    chain: &impl ChainAdapter,
    bound: &BoundTransaction,
    entrypoint: &str,
    root: &Path,
) -> Result<(FinalizedReceipt, Value)> {
    let chain = CountedChain {
        inner: chain,
        submissions: Cell::new(0),
    };
    let store = open(root)?;
    let base = store
        .revision(NAMESPACE)
        .map_err(|_| anyhow::anyhow!("read replay journal revision"))?;
    let mut host = runtime(bound, entrypoint, &base)?;
    let mut attempt = SubmissionAttempt::new(bound.clone(), bound.transaction_id(), &mut host)?;
    let (submission, phase) = match attempt.submit_once(&mut host, &chain, &store).await? {
        Submission::Rejected => anyhow::bail!("node rejected transaction"),
        Submission::Broadcast => ("broadcast", Phase::Submitted),
        Submission::Uncertain => ("uncertain", Phase::Uncertain),
    };
    let submitted = attempt.record().private_bytes()?;
    drop((store, attempt, host));

    let receipt =
        observe_recovered(&chain, bound, entrypoint, root, phase, Some(&submitted)).await?;
    ensure!(chain.submissions.get() == 1, "expected one submission");
    Ok((
        receipt,
        json!({
            "submission": submission,
            "submitCount": chain.submissions.get(),
            "recoveredBeforeObservation": true,
            "observedReceipt": "full",
            "reloadedAfterObservation": true,
            "phase": "awaitingCas"
        }),
    ))
}

async fn observe_recovered(
    chain: &impl ChainAdapter,
    bound: &BoundTransaction,
    entrypoint: &str,
    root: &Path,
    phase: Phase,
    submitted: Option<&[u8]>,
) -> Result<FinalizedReceipt> {
    let store = open(root)?;
    let mut attempt = SubmissionAttempt::recover(&store, bound.transaction_id()).await?;
    let recovered = attempt.transaction();
    ensure!(
        attempt.phase()? == phase
            && recovered.bytes() == bound.bytes()
            && recovered.policy() == bound.policy()
            && recovered.after_height() == bound.after_height()
            && recovered.expected_state() == bound.expected_state(),
        "recovered submission differs from bound transaction"
    );
    if let Some(expected) = submitted {
        ensure!(
            attempt.record().private_bytes()?.as_slice() == expected,
            "submitted record changed during recovery"
        );
    }
    let mut host = runtime(
        bound,
        entrypoint,
        &attempt.record().identity().base_revision,
    )?;
    attempt.restore_runtime(&mut host)?;
    let deadline = Instant::now() + Duration::from_secs(60);
    let receipt = loop {
        match attempt.observe_once(&mut host, chain, &store).await? {
            Some(ObservedReceipt::Full(receipt)) => break receipt,
            Some(ObservedReceipt::Partial(_)) => anyhow::bail!("unexpected partial receipt"),
            None => {}
        }
        ensure!(
            Instant::now() < deadline,
            "finalized receipt did not arrive"
        );
        thread::sleep(Duration::from_millis(500));
    };
    bound.check_receipt(&receipt)?;
    let accepted = attempt.record().private_bytes()?;
    drop((attempt, host, store));
    let reloaded = SubmissionAttempt::recover(&open(root)?, bound.transaction_id()).await?;
    ensure!(
        reloaded.phase()? == Phase::AwaitingCas && reloaded.record().private_bytes()? == accepted,
        "accepted record changed after reopening the replay journal"
    );
    Ok(receipt)
}

pub(super) async fn reobserve_first_call(
    node: &Node,
    bound: &BoundTransaction,
    root: Option<&Path>,
) -> Result<FinalizedReceipt> {
    match root {
        Some(root) => observe_recovered(node, bound, "tip", root, Phase::AwaitingCas, None).await,
        None => node
            .finalized_receipt(bound)?
            .context("first call receipt disappeared after the second finalized call"),
    }
}

#[cfg(unix)]
#[test]
fn lost_acknowledgement_recovers_without_resubmission() -> Result<()> {
    use crate::client::ChainIdentity;

    struct LostAck {
        identity: ChainIdentity,
        submissions: Cell<u32>,
    }
    impl ChainAdapter for LostAck {
        async fn snapshot(&self) -> Result<Snapshot, HostFailure> {
            Ok(Snapshot {
                chain: self.identity.clone(),
                finalized_hash: "2".repeat(64),
                height: 20,
                state: ledger::structure::LedgerState::new("undeployed"),
                block: Default::default(),
            })
        }
        async fn submit(&self, _: &BoundTransaction) -> Result<Submission, HostFailure> {
            self.submissions.set(self.submissions.get() + 1);
            Err(HostFailure)
        }
        async fn observe(&self, tx: &BoundTransaction) -> Result<Observation, HostFailure> {
            Ok(Observation::Finalized(FinalizedReceipt {
                chain: self.identity.clone(),
                block_hash: "3".repeat(64),
                height: 21,
                finalized_hash: "4".repeat(64),
                finalized_height: 22,
                extrinsic_hash: "5".repeat(64),
                extrinsic_index: 0,
                transaction_id: tx.transaction_id().into(),
                intent_id: tx.intent_id().into(),
                contract_address: tx.contract_address().into(),
                event: tx.event(),
                contract_state: tx.expected_state().to_vec(),
                secondary_states: BTreeMap::new(),
            }))
        }
    }
    let fixture = crate::client::tests::prepared_driver_fixture()
        .0
        .transaction();
    let mut policy = fixture.policy().clone();
    policy.max_dust = 10u128.pow(22);
    let mut state = Vec::new();
    serialize::tagged_serialize(&ContractState::<Db>::default(), &mut state)?;
    let bound =
        PublicTransactionReference::from_bytes(policy.clone(), fixture.bytes(), 20, &state)?
            .bound_view();
    let chain = LostAck {
        identity: ChainIdentity {
            network_id: policy.network_id,
            genesis: policy.genesis,
            spec_version: policy.spec_version,
            transaction_version: policy.transaction_version,
            profile: policy.profile,
        },
        submissions: Cell::new(0),
    };
    let root = env::temp_dir().join(format!("noctium-replay-{}", rand::random::<u64>()));
    fs::create_dir(&root)?;
    let result = futures::executor::block_on(async {
        let (_, report) = submit_and_observe(&chain, &bound, "deploy", &root).await?;
        ensure!(
            report
                == json!({
                    "submission": "uncertain",
                    "submitCount": 1,
                    "recoveredBeforeObservation": true,
                    "observedReceipt": "full",
                    "reloadedAfterObservation": true,
                    "phase": "awaitingCas"
                }),
            "unexpected journal evidence"
        );
        ensure!(
            observe_recovered(&chain, &bound, "wrong", &root, Phase::AwaitingCas, None)
                .await
                .is_err(),
            "accepted a different host journal"
        );
        observe_recovered(&chain, &bound, "deploy", &root, Phase::AwaitingCas, None).await?;
        ensure!(chain.submissions.get() == 1, "recovery submitted again");
        Ok(())
    });
    fs::remove_dir_all(root)?;
    result
}
