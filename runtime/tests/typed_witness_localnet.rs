//! Opt-in Rust qualification of typed witnesses on a funded local network.
#![cfg(feature = "localnet")]

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use futures::{executor::block_on, future::pending};
use noctium_runtime::{
    Db, Plan,
    artifacts::{self, ContractBundleSet, Role},
    client::{
        CasReceipt, ChainAdapter, FundingAdapter, JournalStore, NetworkPolicy, RecoveryRecord,
        SigningAdapter, Snapshot,
    },
    create_state,
    funding::{DustMaterial, FeePolicy, SealedTransaction, UnsealedTransaction},
    host,
    localnet::{
        DEVELOPMENT_GENESIS, DevelopmentFunding, ExplicitSeal, Node, ProofCache,
        journal::DirectoryJournal,
    },
    proof::{CurrentStateContext, LocalProver, TrustedParameters, WitnessContractTarget},
    witness_execution::{
        GeneratedBinding, WitnessClient, WitnessClientCommand as Command,
        WitnessClientReply as Reply, WitnessExecution,
    },
};
use onchain_runtime::state::{ChargedState, ContractState};
use rand::{
    RngCore, SeedableRng,
    rngs::{OsRng, StdRng},
};
use serde_json::{Value as Json, json};
use std::{
    cell::Cell,
    collections::BTreeMap,
    env,
    path::Path,
    sync::LazyLock,
    thread::sleep,
    time::{Duration, Instant},
};

#[path = "typed_witness_localnet/counter.rs"]
mod counter;
#[path = "typed_witness_localnet/guarded.rs"]
mod guarded;
#[path = "typed_witness_localnet/pair.rs"]
mod pair;
#[path = "common/refusal.rs"]
mod refusal;
#[path = "common/scalar_states.rs"]
mod scalar_states;
use scalar_states::ScalarStates;

const LOOKUP: &str = "noctium.lookup.v1";
const KEY: &str = "cache/last";
const EXPECTED_PARAMETERS_SHA256: &str =
    "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
const EXPECTED_K: u8 = 9;
static STATES: LazyLock<ScalarStates> = LazyLock::new(|| {
    serde_json::from_str(include_str!(
        "../../tests/fixtures/scalar-witness/states.json"
    ))
    .expect("the recorded scalar states")
});

fn decode<T: serialize::Deserializable + serialize::Tagged>(bytes: &[u8]) -> Result<T> {
    let mut input = bytes;
    let value = serialize::tagged_deserialize(&mut input)?;
    ensure!(input.is_empty(), "trailing native bytes");
    Ok(value)
}

fn attempt_id() -> String {
    let mut bytes = [0; 32];
    OsRng.fill_bytes(&mut bytes);
    hex::encode(bytes)
}

fn copy_snapshot(live: &Snapshot) -> Snapshot {
    Snapshot {
        chain: live.chain.clone(),
        finalized_hash: live.finalized_hash.clone(),
        height: live.height,
        state: live.state.clone(),
        block: live.block.clone(),
    }
}

type CallAudit = fn(&[u8], &ContractState<Db>, &str, &str) -> Result<()>;

struct Host<'a> {
    node: &'a Node,
    policy: &'a NetworkPolicy,
    dust: &'a DustMaterial,
    dust_parameters: &'a TrustedParameters,
    store: &'a DirectoryJournal,
    namespace: &'a str,
    key: &'a str,
    audit_call: Option<CallAudit>,
    private_commits: Cell<u64>,
}

fn open_journal() -> Result<DirectoryJournal> {
    DirectoryJournal::new(
        Path::new(&required_env("NOCTIUM_TYPED_WITNESS_JOURNAL")?),
        Duration::from_secs(2),
    )
    .map_err(|_| anyhow!("typed-witness journal unavailable"))
}

impl Host<'_> {
    fn private_revision(&self) -> Result<String> {
        self.store
            .revision(self.namespace)
            .map_err(|_| anyhow!("typed-witness private revision unavailable"))
    }

    async fn fund(&self, proved: &[u8], snapshot: &Snapshot) -> Result<UnsealedTransaction> {
        DevelopmentFunding::new(
            self.node,
            self.dust,
            self.dust_parameters,
            FeePolicy {
                max_dust: self.policy.max_dust,
                margin_blocks: 3,
                max_spends: 8,
            },
            StdRng::from_entropy(),
        )
        .fund(&decode(proved)?, snapshot, self.policy)
        .await
        .map_err(|_| anyhow!("native funding failed"))
    }

    async fn seal(
        &self,
        unsealed: &[u8],
        snapshot: &Snapshot,
        approve: bool,
    ) -> Result<Option<SealedTransaction>> {
        let asked = Cell::new(false);
        let sealed = ExplicitSeal::new(
            |_: &UnsealedTransaction, policy: &NetworkPolicy| {
                asked.set(policy == self.policy);
                approve && asked.get()
            },
            StdRng::from_entropy(),
        )
        .approve_and_sign(&decode(unsealed)?, snapshot, self.policy)
        .await
        .ok();
        ensure!(asked.get(), "signing did not ask for approval");
        ensure!(sealed.is_some() == approve, "signing ignored the approval");
        Ok(sealed)
    }

    async fn exchange(
        &self,
        store: &DirectoryJournal,
        record: &RecoveryRecord,
    ) -> Result<CasReceipt> {
        let receipt = store
            .compare_exchange(record)
            .await
            .map_err(|_| anyhow!("private CAS failed"))?;
        self.private_commits.set(self.private_commits.get() + 1);
        Ok(receipt)
    }

    async fn decline_signing(
        &self,
        client: &mut WitnessClient,
        attempt: &str,
        address: &str,
    ) -> Result<(Option<Json>, usize)> {
        let mut broadcasts = 0;
        let private = (self.private_value()?, self.private_revision()?);
        let mut snapshot = None;
        let mut declined = None;
        let mut status = client.command(Command::Prepare)?;
        for _ in 0..8 {
            let Some(request) = client.request()? else {
                break;
            };
            let payload = || request.private_payload().context("request has no payload");
            let operation = request.metadata["operation"].as_str().unwrap_or_default();
            broadcasts += usize::from(operation == "chain.submit.v1");
            let reply = match operation {
                "chain.snapshot.v1" => {
                    let live = self.node.sync()?;
                    snapshot = Some(copy_snapshot(&live));
                    Reply::Snapshot(live)
                }
                "funding.native.v1" => Reply::Funded(
                    self.fund(payload()?, snapshot.as_ref().context("funding snapshot")?)
                        .await?,
                ),
                "approval.sign.v1" => {
                    ensure!(declined.is_none(), "a declined approval was asked again");
                    let subject = approval_subject(&request.metadata, attempt, address)?;
                    let sealed = self
                        .seal(
                            payload()?,
                            snapshot.as_ref().context("signing snapshot")?,
                            false,
                        )
                        .await?;
                    declined = sealed.is_none().then_some(subject);
                    sealed.map_or(Reply::Failure, Reply::Signed)
                }
                other => bail!("the client requested {other} without an approval"),
            };
            status = client.complete(request.id, reply)?;
        }
        ensure!(
            client.request()?.is_none() && status["busy"] == false,
            "the declined client is still waiting"
        );
        ensure!(
            status["phase"].is_null()
                && status["transactionId"].is_null()
                && status["receipt"].is_null(),
            "a declined approval left a transaction"
        );
        ensure!(
            self.store.is_absent(attempt).await,
            "a declined approval left a journal record"
        );
        ensure!(
            (self.private_value()?, self.private_revision()?) == private,
            "a declined approval changed private state"
        );
        Ok((
            declined.filter(|_| {
                status["status"] == "step_error" && status["error"] == "noctium_client_Approval"
            }),
            broadcasts,
        ))
    }

    async fn commit_again(
        &self,
        target: &WitnessContractTarget,
        attempt: &str,
        descriptor: &[u8],
        context: &[u8],
    ) -> Result<()> {
        let store = open_journal()?;
        let private = (self.private_value()?, self.private_revision()?);
        let mut client = target
            .recover_client(&store, attempt, descriptor, context)
            .await?;
        let mut commands = [Command::Observe, Command::Commit].into_iter();
        let mut revision = None;
        for _ in 0..16 {
            let status = client.poll()?;
            let Some(request) = client.request()? else {
                ensure!(
                    status["status"] != "failed"
                        && status["status"] != "step_error"
                        && status["phase"] == "Committed",
                    "second recovery failed: {status}"
                );
                if let Some(command) = commands.next() {
                    client.command(command)?;
                    continue;
                }
                ensure!(
                    status["privateAcknowledged"] == true && status["privateCommitted"] == true,
                    "second commit was not acknowledged"
                );
                ensure!(
                    (self.private_value()?, self.private_revision()?) == private,
                    "second commit changed private state"
                );
                return Ok(());
            };
            let payload = || request.private_payload().context("request has no payload");
            let reply = match request.metadata["operation"].as_str().unwrap_or_default() {
                "journal.load.v1" => {
                    let record = store
                        .load(attempt)
                        .await
                        .map_err(|_| anyhow!("second journal load failed"))?;
                    revision = Some(record.revision);
                    Reply::Loaded(record)
                }
                "chain.observe.v1" => Reply::Observed(
                    self.node
                        .observe(request.transaction().context("observe binding")?)
                        .await
                        .map_err(|_| anyhow!("second receipt observation failed"))?,
                ),
                "journal.persist.v1" => {
                    let acknowledgement = store
                        .persist(&serde_json::from_slice(payload()?)?, revision)
                        .await
                        .map_err(|_| anyhow!("second journal persist failed"))?;
                    revision = Some(acknowledgement.revision);
                    Reply::Persisted(acknowledgement)
                }
                "private_state.compare_exchange.v1" => Reply::Cas(
                    self.exchange(&store, &serde_json::from_slice(payload()?)?)
                        .await?,
                ),
                other => bail!("second recovery requested {other}"),
            };
            client.complete(request.id, reply)?;
        }
        bail!("second recovery exceeded the request bound")
    }

    fn private_value(&self) -> Result<Option<Json>> {
        self.store
            .private_value(self.namespace, self.key)
            .map_err(|_| anyhow!("typed-witness private value unavailable"))
    }

    fn context(&self, attempt: &str, providers: bool) -> Result<host::Context> {
        let revision = self.private_revision()?;
        let mut context: host::Context = serde_json::from_value(json!({
            "protocolVersion": 1,
            "namespace": self.namespace,
            "baseRevision": revision,
            "attemptId": attempt,
            "providers": [],
            "operations": [],
            "commitCapability": "commit",
            "capabilities": [
                {"id":"private","namespace":self.namespace,"keyPrefix":"cache/","operations":[host::READ, host::STAGE]},
                {"id":"commit","namespace":self.namespace,"keyPrefix":"cache/","operations":[host::CAS]}
            ]
        }))?;
        if providers {
            context.capabilities.push(host::Capability {
                id: "lookup".into(),
                namespace: self.namespace.into(),
                key_prefix: "lookup/".into(),
                operations: vec![LOOKUP.into()],
            });
            context.operations = vec![
                host::Operation {
                    operation: host::READ.into(),
                    argument_schema: BTreeMap::from([("key".into(), "Key".into())]),
                    result_schema: "UIntRange<256>".into(),
                },
                host::Operation {
                    operation: LOOKUP.into(),
                    argument_schema: BTreeMap::from([("seed".into(), "UIntRange<256>".into())]),
                    result_schema: "UIntRange<256>".into(),
                },
            ];
            context.providers = vec![
                host::Provider {
                    input: "cache".into(),
                    operation: host::READ.into(),
                    capability: "private".into(),
                    arguments: BTreeMap::from([("key".into(), json!(KEY))]),
                },
                host::Provider {
                    input: "lookup".into(),
                    operation: LOOKUP.into(),
                    capability: "lookup".into(),
                    arguments: BTreeMap::new(),
                },
            ];
        }
        Ok(context)
    }

    fn block_time_context(&self, attempt: &str) -> Result<host::Context> {
        let mut context = self.context(attempt, false)?;
        context.capabilities.push(host::Capability {
            id: "lookup".into(),
            namespace: self.namespace.into(),
            key_prefix: "lookup/".into(),
            operations: vec![LOOKUP.into()],
        });
        context.operations = vec![host::Operation {
            operation: LOOKUP.into(),
            argument_schema: BTreeMap::from([("seed".into(), "UIntRange<256>".into())]),
            result_schema: "UIntRange<256>".into(),
        }];
        context.providers = vec![host::Provider {
            input: "lookup".into(),
            operation: LOOKUP.into(),
            capability: "lookup".into(),
            arguments: BTreeMap::new(),
        }];
        Ok(context)
    }

    async fn finalize(
        &self,
        client: WitnessClient,
        expected: &ChargedState<Db>,
        staged: Option<&str>,
    ) -> Result<(CurrentStateContext, Json)> {
        self.finalize_with_restart(client, expected, staged, None)
            .await
            .map(|(state, receipt, _)| (state, receipt))
    }

    async fn finalize_with_restart(
        &self,
        mut client: WitnessClient,
        expected: &ChargedState<Db>,
        staged: Option<&str>,
        restart: Option<(&WitnessContractTarget, &str, &[u8])>,
    ) -> Result<(CurrentStateContext, Json, Option<Json>)> {
        let context = restart
            .map(|_| {
                client
                    .recovery_context()
                    .map(|v| zeroize::Zeroizing::new(v.to_vec()))
            })
            .transpose()?;
        let mut submitted = None;
        let mut recovery = None;
        let mut reopened_store = None;
        let mut reloads = 0;
        let initial_commits = self.private_commits.get();
        let mut finality_checked = false;
        let mut exchanged = false;
        let previous = self.private_value()?;
        let mut snapshot: Option<Snapshot> = None;
        let mut revision = None;
        let deadline = Instant::now() + Duration::from_secs(90);
        client.command(Command::Prepare)?;
        loop {
            ensure!(Instant::now() < deadline, "development client timed out");
            let status = client.poll()?;
            if let Some(request) = client.request()? {
                let payload = || {
                    request
                        .private_payload()
                        .context("host request has no payload")
                };
                let reply = match request.metadata["operation"].as_str().unwrap_or_default() {
                    "chain.snapshot.v1" => {
                        let live = self.node.sync()?;
                        snapshot = Some(copy_snapshot(&live));
                        Reply::Snapshot(live)
                    }
                    "funding.native.v1" => Reply::Funded(
                        self.fund(payload()?, snapshot.as_ref().context("funding snapshot")?)
                            .await?,
                    ),
                    "approval.sign.v1" => Reply::Signed(
                        self.seal(
                            payload()?,
                            snapshot.as_ref().context("signing snapshot")?,
                            true,
                        )
                        .await?
                        .context("native signing failed")?,
                    ),
                    "chain.submit.v1" => {
                        ensure!(submitted.is_none(), "unexpected rebroadcast");
                        let tx = request.transaction().context("submit binding")?;
                        let outcome = self
                            .node
                            .submit(tx)
                            .await
                            .map_err(|_| anyhow!("native submission failed"))?;
                        if let Some((target, attempt, descriptor)) = restart {
                            // Lose the acknowledgement before the original driver sees it.
                            submitted = Some(artifacts::digest(tx.bytes()));
                            drop(request);
                            drop(client);
                            snapshot = None;
                            revision = None;
                            ensure!(
                                self.private_value()? == previous,
                                "early write after broadcast"
                            );
                            let reopened = open_journal()?;
                            client = target
                                .recover_client(
                                    &reopened,
                                    attempt,
                                    descriptor,
                                    context.as_ref().context("missing recovery context")?,
                                )
                                .await?;
                            reopened_store = Some(reopened);
                            continue;
                        }
                        Reply::Submitted(outcome)
                    }
                    "journal.load.v1" => {
                        let (_, attempt, _) = restart.context("unexpected reload")?;
                        ensure!(
                            reloads == 0 && submitted.is_some() && payload()? == attempt.as_bytes(),
                            "wrong reload identity"
                        );
                        let record = reopened_store
                            .as_ref()
                            .context("closed journal")?
                            .load(attempt)
                            .await
                            .map_err(|_| anyhow!("journal reload failed"))?;
                        revision = Some(record.revision);
                        reloads += 1;
                        Reply::Loaded(record)
                    }
                    "chain.observe.v1" => Reply::Observed(
                        self.node
                            .observe(request.transaction().context("observe binding")?)
                            .await
                            .map_err(|_| anyhow!("native receipt observation failed"))?,
                    ),
                    "journal.persist.v1" => {
                        let record = serde_json::from_slice(payload()?)?;
                        let acknowledgement = reopened_store
                            .as_ref()
                            .unwrap_or(self.store)
                            .persist(&record, revision)
                            .await
                            .map_err(|_| anyhow!("journal persist failed"))?;
                        revision = Some(acknowledgement.revision);
                        Reply::Persisted(acknowledgement)
                    }
                    "private_state.compare_exchange.v1" => {
                        ensure!(
                            finality_checked && !exchanged,
                            "early or repeated private CAS"
                        );
                        exchanged = true;
                        let record: RecoveryRecord = serde_json::from_slice(payload()?)?;
                        let journal: Json = serde_json::from_slice(record.journal_bytes())?;
                        let writes = journal["writes"].as_object().context("journal writes")?;
                        ensure!(
                            self.private_value()? == previous,
                            "private value changed before CAS"
                        );
                        if let Some(value) = staged {
                            ensure!(
                                writes.len() == 1 && writes[self.key]["value"] == value,
                                "wrong private write"
                            );
                        } else {
                            ensure!(writes.is_empty(), "unexpected private write");
                        }
                        Reply::Cas(
                            self.exchange(reopened_store.as_ref().unwrap_or(self.store), &record)
                                .await?,
                        )
                    }
                    _ => bail!("unexpected native service request"),
                };
                client.complete(request.id, reply)?;
                continue;
            }
            ensure!(
                status["status"] != "failed" && status["status"] != "step_error",
                "native client failed: {status}"
            );
            match status["phase"].as_str().unwrap_or_default() {
                "Prepared" => {
                    client.command(Command::Submit)?;
                }
                "Submitted" | "Uncertain" => {
                    sleep(Duration::from_millis(500));
                    client.command(Command::Observe)?;
                }
                "AwaitingCas" => {
                    if restart.is_some() {
                        let digest = artifacts::digest(&client.transaction()?);
                        ensure!(
                            reloads == 1 && submitted.as_ref() == Some(&digest),
                            "recovered transaction differs from broadcast"
                        );
                        recovery = Some(json!({
                            "boundary": "clientDroppedBeforeSubmitAck",
                            "submittedSha256": submitted,
                            "recoveredSha256": digest,
                            "journalReloaded": reloads == 1,
                            "journalReloadCount": reloads,
                            "privateCommitsBeforeFinality": self.private_commits.get() - initial_commits,
                            "broadcasts": 1
                        }));
                    }
                    let bytes = client.receipt_state()?;
                    let accepted: ContractState<Db> = decode(&bytes)?;
                    ensure!(
                        accepted.data.get_ref() == expected.get_ref(),
                        "wrong finalized state"
                    );
                    let address = status["contractAddress"]
                        .as_str()
                        .context("finalized address")?;
                    ensure!(
                        self.node.finalized_contract_state(address)?.bytes == bytes,
                        "receipt state differs from finalized snapshot"
                    );
                    ensure!(
                        self.private_value()? == previous,
                        "private value changed before finality"
                    );
                    if let (Some(audit), Some(value)) = (self.audit_call, staged) {
                        audit(&client.transaction()?, &accepted, address, value)?;
                    }
                    finality_checked = true;
                    client.command(Command::Commit)?;
                }
                "Committed" => {
                    ensure!(
                        status["privateAcknowledged"] == true && status["privateCommitted"] == true,
                        "private commit failed"
                    );
                    ensure!(exchanged, "missing private CAS");
                    let current = self.private_value()?;
                    if let Some(value) = staged {
                        ensure!(
                            current
                                .as_ref()
                                .is_some_and(|write| write["value"] == value),
                            "private value did not commit"
                        );
                    } else {
                        ensure!(current == previous, "deployment changed private state");
                    }
                    ensure!(
                        restart.is_some() == recovery.is_some(),
                        "missing recovery evidence"
                    );
                    return Ok((
                        client.current_state_context()?,
                        status["receipt"].clone(),
                        recovery,
                    ));
                }
                _ => bail!("unexpected native client status: {status}"),
            }
        }
    }
}

// Independently check the exact public statement against the verifier installed
// in the finalized state before authorizing the private exchange.
fn audit_proved_call(
    bytes: &[u8],
    state: &ContractState<Db>,
    address: &str,
    entrypoint: &[u8],
    verifier_pin: &str,
    impact: &[transient_crypto::curve::Fr],
) -> Result<()> {
    use ledger::structure::{ContractAction, PedersenDowngradeable, ProofVersioned, Transaction};
    use noctium_runtime::funding::CONTRACT_SEGMENT;
    use transient_crypto::{curve::Fr, proofs::ParamsVerifier};

    let Transaction::Standard(tx) = decode::<SealedTransaction>(bytes)? else {
        bail!("expected a funded transaction");
    };
    let intent = tx
        .intents
        .get(&CONTRACT_SEGMENT)
        .context("missing contract intent")?;
    let mut actions = intent.actions.iter_deref();
    let (Some(ContractAction::Call(call)), None) = (actions.next(), actions.next()) else {
        bail!("expected one contract call");
    };
    ensure!(
        call.entry_point.0 == entrypoint && hex::encode(call.address.0.0) == address,
        "wrong call target"
    );
    let operation = state
        .operations
        .get(&call.entry_point)
        .context("missing installed operation")?;
    let verifier = operation.v4_vk().context("missing V4 verifier")?;
    let mut encoded = Vec::new();
    serialize::tagged_serialize(verifier, &mut encoded)?;
    ensure!(
        artifacts::digest(&encoded) == verifier_pin,
        "wrong installed operation verifier"
    );
    let ProofVersioned::V4(proof) = &call.proof else {
        bail!("expected V4 call proof");
    };
    let binding = <transient_crypto::commitment::PureGeneratorPedersen as PedersenDowngradeable<
        Db,
    >>::downgrade(&intent.binding_commitment);
    let fields = call.public_inputs(binding)?;
    ensure!(
        fields.len() == impact.len() + 2
            && fields[1] == call.communication_commitment
            && &fields[2..] == impact,
        "unexpected call public statement"
    );
    let params = std::fs::read(
        Path::new(&required_env("NOCTIUM_TYPED_WITNESS_PARAMETER_CACHE")?).join("bls_midnight_2p9"),
    )?;
    ensure!(
        artifacts::digest(&params) == EXPECTED_PARAMETERS_SHA256,
        "wrong call verifier parameters"
    );
    let params = ParamsVerifier::read(params.as_slice())?;
    verifier.verify(&params, proof, fields.iter().copied())?;
    for index in 0..fields.len() {
        let mut changed = fields.clone();
        changed[index] = Fr::from(u64::from(fields[index] == Fr::from(0u64)));
        ensure!(
            verifier
                .verify(&params, proof, changed.into_iter())
                .is_err(),
            "accepted changed public field {index}"
        );
    }
    Ok(())
}

fn run_source(execution: &mut WitnessExecution, attempt: &str) -> Result<Vec<String>> {
    let expected = ["cache", "cache", "lookup", "cache", "lookup"];
    let mut calls = Vec::new();
    for _ in 0..64 {
        let status = execution.advance()?;
        match status["status"].as_str().unwrap_or_default() {
            "completed" => {
                ensure!(
                    calls
                        .iter()
                        .map(String::as_str)
                        .eq(expected.iter().copied()),
                    "wrong provider sequence: {calls:?}"
                );
                ensure!(
                    status["result"] == "14",
                    "typed witness returned the wrong value"
                );
                return Ok(calls);
            }
            "need_host" => {
                let request = &status["request"];
                let name = request["name"].as_str().context("provider name")?;
                let index = calls.len();
                ensure!(
                    expected.get(index).copied() == Some(name),
                    "unexpected provider {name} at {index}"
                );
                calls.push(name.to_owned());
                let private = execution.private_request()?;
                ensure!(
                    private["invocationWrites"][KEY]["value"] == "1",
                    "staged cache value was not visible"
                );
                let (operation, capability, value) = match name {
                    "cache" => {
                        ensure!(
                            private["arguments"]["key"] == KEY,
                            "cache read used the wrong key"
                        );
                        (host::READ, "private", json!("1"))
                    }
                    "lookup" => {
                        ensure!(
                            private["arguments"]["seed"] == "7",
                            "lookup received the wrong seed"
                        );
                        (LOOKUP, "lookup", json!("14"))
                    }
                    _ => bail!("unknown typed provider {name}"),
                };
                execution.resume_typed(GeneratedBinding::reply(
                    request,
                    attempt,
                    (name, operation, capability, "UIntRange<256>"),
                    value,
                )?)?;
            }
            other => bail!("unexpected source status {other}"),
        }
    }
    bail!("typed witness exceeded the request bound")
}

fn run_block_time_source(execution: &mut WitnessExecution, attempt: &str) -> Result<()> {
    for _ in 0..8 {
        let status = execution.advance()?;
        match status["status"].as_str().unwrap_or_default() {
            "completed" => {
                ensure!(status["result"] == "14", "wrong block-time witness result");
                return Ok(());
            }
            "need_host" => {
                let request = &status["request"];
                ensure!(request["name"] == "lookup", "unexpected provider request");
                let private = execution.private_request()?;
                ensure!(private["arguments"]["seed"] == "7", "wrong lookup seed");
                execution.resume_typed(GeneratedBinding::reply(
                    request,
                    attempt,
                    ("lookup", LOOKUP, "lookup", "UIntRange<256>"),
                    json!("14"),
                )?)?;
            }
            other => bail!("unexpected block-time source status {other}"),
        }
    }
    bail!("block-time witness exceeded the request bound")
}

fn required_env(name: &str) -> Result<String> {
    env::var(name).with_context(|| format!("missing {name}"))
}

#[derive(Clone, Copy, PartialEq)]
enum Scenario {
    Scalar,
    Guarded,
    Counter,
    Pair,
}

fn approval_subject(metadata: &Json, attempt: &str, address: &str) -> Result<Json> {
    let field = |name: &str, expected: &str| {
        let value = metadata[name]
            .as_str()
            .with_context(|| format!("the approval request has no {name}"))?;
        ensure!(
            value.len() == 64
                && value
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)),
            "the approval request has a malformed {name}"
        );
        ensure!(
            value == expected,
            "the approval request names another {name}"
        );
        Ok(value.to_owned())
    };
    Ok(json!({
        "attemptId": field("attemptId", attempt)?,
        "contractAddress": field("contractAddress", address)?,
    }))
}

#[test]
fn approval_request_records_only_its_attempt_and_address() {
    let (attempt, address) = ("a1".repeat(32), "b2".repeat(32));
    let request = json!({
        "attemptId": attempt, "contractAddress": address, "intentSha256": "c3".repeat(32),
    });
    assert_eq!(
        approval_subject(&request, &attempt, &address).unwrap(),
        json!({"attemptId": attempt, "contractAddress": address})
    );
    for (name, other) in [("attemptId", &address), ("contractAddress", &attempt)] {
        for (value, reason) in [
            (Json::Null, "has no"),
            (json!("A1".repeat(32)), "has a malformed"),
            (json!("a1".repeat(31)), "has a malformed"),
            (json!(other), "names another"),
        ] {
            let mut changed = request.clone();
            changed[name] = value;
            refusal::refused(
                approval_subject(&changed, &attempt, &address),
                &format!("the approval request {reason} {name}"),
            );
        }
    }
}

fn check_private_outcome(approval_denied: bool, private_commits: u64) -> Result<()> {
    ensure!(approval_denied, "expected noctium_client_Approval");
    ensure!(private_commits == 1, "expected exactly one private commit");
    Ok(())
}

#[test]
fn qualification_requires_denied_approval_and_one_private_commit() {
    check_private_outcome(true, 1).unwrap();
    for (denied, commits, reason) in [
        (false, 1, "expected noctium_client_Approval"),
        (true, 0, "expected exactly one private commit"),
        (true, 2, "expected exactly one private commit"),
    ] {
        refusal::refused(check_private_outcome(denied, commits), reason);
    }
}

async fn run(scenario: Scenario) -> Result<Json> {
    let bundle_pin = required_env("NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256")?;
    let bundle = artifacts::verify(
        Path::new(&required_env("NOCTIUM_TYPED_WITNESS_BUNDLE")?),
        Some(&bundle_pin),
    )?;
    let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    let circuit_sha256 = artifacts::digest(bundle.file(Role::Circuit)?);
    let compiler_digest = bundle.manifest().compiler.source_digest.clone();
    let control_sha256 = artifacts::digest(bundle.file(Role::WitnessControl)?);
    let plan_sha256 = artifacts::digest(bundle.file(Role::Plan)?);
    let pair_identity = if scenario == Scenario::Pair {
        Some(pair::check_bundle(&bundle, &bundle_pin)?)
    } else {
        None
    };
    let (key, entrypoint, cell, audit_call): (_, _, _, Option<CallAudit>) = match scenario {
        Scenario::Scalar => {
            ensure!(
                circuit_sha256 == STATES.circuit_sha256,
                "bundle circuit differs from published K9 typed-witness receipts"
            );
            (KEY, "claim", "total", None)
        }
        Scenario::Guarded => {
            guarded::check_bundle(&bundle)?;
            (guarded::KEY, "claim", "total", Some(guarded::audit_call))
        }
        Scenario::Counter => {
            counter::check_bundle(&bundle)?;
            (counter::KEY, "advance", "count", Some(counter::audit_call))
        }
        Scenario::Pair => (KEY, "claim", "total", Some(pair::audit_call)),
    };
    let cache = ProofCache::new(
        required_env("NOCTIUM_TYPED_WITNESS_PARAMETER_CACHE")?.into(),
        "https://srs.midnight.network/".parse()?,
    )?;
    let verifier = bundle.file(Role::VerifierKey)?;
    ensure!(
        verifier.starts_with(b"midnight:verifier-key[v8]:")
            && verifier.len() >= 60
            && verifier[53] == verifier[59],
        "invalid verifier size"
    );
    let k = verifier[53];
    ensure!(k == EXPECTED_K, "unexpected parameter size");
    let verifier_digest = artifacts::digest(verifier);
    let parameters = cache.parameters(k).await?;
    ensure!(
        parameters.sha256() == EXPECTED_PARAMETERS_SHA256,
        "unexpected trusted K9 parameter digest"
    );
    let policy = NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: noctium_runtime::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    };
    let endpoint = required_env("NOCTIUM_TYPED_WITNESS_NODE")?;
    if scenario == Scenario::Pair {
        pair::check_endpoint(&endpoint)?;
    }
    let node = Node::connect(
        &endpoint,
        policy.clone(),
        Duration::from_secs(30),
        64 * 1024 * 1024,
        100_000,
    )?;
    if scenario == Scenario::Pair {
        pair::check_runtime(&node)?;
    }
    let mut seed = [0u8; 32];
    seed[31] = 1;
    node.attach_dust_seed(&seed)?;
    let dust = cache.dust().await?;
    let dust_parameters = cache.parameters(dust.k()).await?;
    let ttl = node.sync()?.block.tblock.to_secs() + 1_800;
    let state_config = serde_json::to_vec(&json!({"state":{}}))?;
    let target = WitnessContractTarget::from_state_config(
        ContractBundleSet::new(vec![bundle])?,
        &state_config,
        ttl,
        &mut OsRng,
    )?;
    let namespace = format!("rust-typed-witness-{}", target.contract_address());
    let store = open_journal()?;
    let host = Host {
        node: &node,
        policy: &policy,
        dust: &dust,
        dust_parameters: &dust_parameters,
        store: &store,
        namespace: &namespace,
        key,
        audit_call,
        private_commits: Cell::new(0),
    };
    ensure!(
        host.private_value()?.is_none(),
        "private fixture namespace is not fresh"
    );
    let descriptor = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "policy": {
            "networkId": policy.network_id,
            "genesis": policy.genesis,
            "specVersion": policy.spec_version,
            "transactionVersion": policy.transaction_version,
            "profile": policy.profile,
            "maxDust": policy.max_dust.to_string()
        },
        "capabilities": {"chain":"chain", "funding":"wallet", "signing":"signer", "journal":"store"}
    }))?;
    let deployment_setup = serde_json::to_vec(&json!({
        "hostContext": host.context(&attempt_id(), false)?,
        "stages": []
    }))?;
    target.check_keys(&parameters)?;
    let deployment = target.start_deployment_client(entrypoint, &descriptor, &deployment_setup)?;
    let expected_state =
        |total: &str| create_state(&plan, &BTreeMap::from([(cell.into(), json!(total))]));
    let (initial, deployment_receipt) = host
        .finalize(deployment, &expected_state("0")?, None)
        .await?;
    ensure!(
        deployment_receipt["event"] == "Deploy",
        "wrong deployment receipt"
    );

    if let Some(mut identity) = pair_identity {
        identity.extend(
            pair::call(
                &host,
                &target,
                initial,
                &parameters,
                ttl,
                &descriptor,
                &plan,
            )
            .await?,
        );
        identity.insert("deployment".into(), deployment_receipt);
        identity.insert("genesis".into(), json!(policy.genesis));
        identity.insert("profile".into(), json!(policy.profile));
        identity.insert("parametersSha256".into(), json!(parameters.sha256()));
        identity.insert("compilerDigest".into(), json!(compiler_digest));
        return Ok(Json::Object(identity));
    }
    if scenario == Scenario::Counter {
        let calls = counter::calls(
            &host,
            &target,
            initial,
            &parameters,
            ttl,
            &descriptor,
            &plan,
        )
        .await?;
        return Ok(json!({
            "entrypoint": "NoctiumExamples.PrivateStateCounter.advance", "manifestSha256": bundle_pin,
            "circuitSha256": circuit_sha256, "impactSha256": plan_sha256,
            "witnessControlSha256": control_sha256, "parametersSha256": parameters.sha256(),
            "genesis": policy.genesis, "deployment": deployment_receipt, "calls": calls,
        }));
    }
    if scenario == Scenario::Guarded {
        let calls = guarded::calls(
            &host,
            &target,
            initial,
            &parameters,
            ttl,
            &descriptor,
            &plan,
        )
        .await?;
        return Ok(json!({
            "entrypoint": "GuardedWitness.claim", "manifestSha256": bundle_pin,
            "circuitSha256": circuit_sha256, "impactSha256": plan_sha256,
            "parametersSha256": parameters.sha256(), "genesis": policy.genesis,
            "deployment": deployment_receipt, "calls": calls,
        }));
    }
    let operation = target.operation("claim", &parameters, ttl)?;
    let attempt = attempt_id();
    let mut current = Some(initial);
    let mut execution = WitnessExecution::begin_contract_operation(
        &operation,
        &mut current,
        BTreeMap::from([
            ("expected".into(), json!("14")),
            ("seed".into(), json!("7")),
        ]),
        host.context(&attempt, true)?,
        &parameters,
        &node.sync()?.state.parameters,
    )?;
    let callbacks = run_source(&mut execution, &attempt)?;
    let mut proof = execution.prepare_contract_proof(&mut OsRng)?;
    let mut proved = proof
        .prove(
            &LocalProver::new(StdRng::from_entropy()),
            &parameters,
            1_048_576,
            pending(),
        )
        .await?;
    ensure!(
        proved.contract_address() == target.contract_address(),
        "proof changed the contract target"
    );
    let mut client = proved.start_call_client(&descriptor)?;
    let context = zeroize::Zeroizing::new(client.recovery_context()?.to_vec());
    let deployed = node.finalized_contract_state(target.contract_address())?;
    let (approval, declined_broadcasts) = host
        .decline_signing(&mut client, &attempt, target.contract_address())
        .await?;
    let approval_denied = approval.is_some();
    ensure!(
        node.finalized_contract_state(target.contract_address())?
            .bytes
            == deployed.bytes,
        "a declined approval changed the contract"
    );
    let deployment_commits = host.private_commits.get();
    let (final_state, receipt, recovery) = host
        .finalize_with_restart(
            client,
            &expected_state("14")?,
            Some("14"),
            Some((&target, &attempt, &descriptor)),
        )
        .await?;
    host.commit_again(&target, &attempt, &descriptor, &context)
        .await?;
    let private_commits = host.private_commits.get() - deployment_commits;
    check_private_outcome(approval_denied, private_commits)?;
    ensure!(receipt["event"] == "Call", "wrong call receipt");
    ensure!(
        receipt["contractAddress"] == target.contract_address(),
        "call changed contract address"
    );
    let finalized = node.finalized_contract_state(target.contract_address())?;
    let state_sha256 = artifacts::digest(&finalized.bytes);
    ensure!(
        state_sha256 == STATES.call_sha256,
        "finalized state differs from browser and Swift receipts"
    );
    ensure!(
        finalized.bytes.len() == STATES.state_bytes,
        "unexpected finalized state length"
    );
    ensure!(
        receipt["contractStateSha256"] == state_sha256,
        "receipt state hash differs from finalized bytes"
    );
    ensure!(
        receipt["contractStateBytes"] == finalized.bytes.len(),
        "receipt state length differs from finalized bytes"
    );
    ensure!(
        host.private_value()?
            .as_ref()
            .is_some_and(|value| value["value"] == "14"),
        "private commit missing"
    );
    let reopened = open_journal()?;
    let private_revision = reopened
        .revision(&namespace)
        .map_err(|_| anyhow!("typed-witness private revision unavailable"))?;
    ensure!(
        private_revision == "r2",
        "expected one call private commit after deployment"
    );
    ensure!(
        reopened
            .private_value(&namespace, KEY)
            .map_err(|_| anyhow!("reopened private value unavailable"))?
            .as_ref()
            .is_some_and(|value| value["value"] == "14"),
        "private value missing after journal reopen"
    );
    let _ = final_state;
    let mut recovery = recovery.context("missing restart evidence")?;
    let before_finality = recovery
        .as_object_mut()
        .context("invalid restart evidence")?
        .remove("privateCommitsBeforeFinality")
        .context("missing commit count")?;

    Ok(json!({
        "entrypoint": "TypedWitness.ScalarWitness.claim",
        "compilerDigest": compiler_digest,
        "witnessControlSha256": control_sha256,
        "k": k,
        "verifierKeySha256": verifier_digest,
        "recovery": recovery,
        "profile": policy.profile,
        "genesis": policy.genesis,
        "maxDust": policy.max_dust.to_string(),
        "manifestSha256": bundle_pin,
        "circuitSha256": circuit_sha256,
        "impactSha256": plan_sha256,
        "parametersSha256": parameters.sha256(),
        "providerCalls": callbacks,
        "sourceResult": "14",
        "privateValue": "14",
        "approvalDenied": approval_denied,
        "approvalRequest": approval,
        "approval": {
            "brokerDecision": "approve", "declinedDecision": "deny",
            "declinedBroadcasts": declined_broadcasts, "privateCommitsBeforeFinality": before_finality
        },
        "privateCommits": private_commits,
        "privateRevision": private_revision,
        "deployment": deployment_receipt,
        "receipt": receipt,
        "exactState": {"bytes": finalized.bytes.len(), "sha256": state_sha256},
        "privateCommitAfterFinality": true
    }))
}

async fn run_block_time() -> Result<Json> {
    let bundle_pin = required_env("NOCTIUM_BLOCK_TIME_WITNESS_MANIFEST_SHA256")?;
    let bundle = artifacts::verify(
        Path::new(&required_env("NOCTIUM_BLOCK_TIME_WITNESS_BUNDLE")?),
        Some(&bundle_pin),
    )?;
    let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    let cache = ProofCache::new(
        required_env("NOCTIUM_BLOCK_TIME_PARAMETER_CACHE")?.into(),
        "https://srs.midnight.network/".parse()?,
    )?;
    let parameters = cache.parameters(EXPECTED_K).await?;
    ensure!(
        parameters.sha256() == EXPECTED_PARAMETERS_SHA256,
        "unexpected trusted K9 parameter digest"
    );
    let policy = NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: noctium_runtime::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    };
    let node = Node::connect(
        &required_env("NOCTIUM_BLOCK_TIME_WITNESS_NODE")?,
        policy.clone(),
        Duration::from_secs(30),
        64 * 1024 * 1024,
        100_000,
    )?;
    let mut seed = [0u8; 32];
    seed[31] = 1;
    node.attach_dust_seed(&seed)?;
    let dust = cache.dust().await?;
    let dust_parameters = cache.parameters(dust.k()).await?;
    let initial_block = node.sync()?.block;
    let now = initial_block.tblock.to_secs();
    let ttl = now + 3_600;
    let cutoff = now + 3_000;
    let target = WitnessContractTarget::from_state_config(
        ContractBundleSet::new(vec![bundle])?,
        br#"{"state":{}}"#,
        ttl,
        &mut OsRng,
    )?;
    let namespace = format!("rust-block-time-witness-{}", target.contract_address());
    let store = DirectoryJournal::new(
        Path::new(&required_env("NOCTIUM_BLOCK_TIME_WITNESS_JOURNAL")?),
        Duration::from_secs(2),
    )
    .map_err(|_| anyhow!("block-time witness journal unavailable"))?;
    let host = Host {
        node: &node,
        policy: &policy,
        dust: &dust,
        dust_parameters: &dust_parameters,
        store: &store,
        namespace: &namespace,
        key: KEY,
        audit_call: None,
        private_commits: Cell::new(0),
    };
    ensure!(
        host.private_value()?.is_none(),
        "block-time journal is not fresh"
    );
    let descriptor = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "policy": {
            "networkId": policy.network_id,
            "genesis": policy.genesis,
            "specVersion": policy.spec_version,
            "transactionVersion": policy.transaction_version,
            "profile": policy.profile,
            "maxDust": policy.max_dust.to_string()
        },
        "capabilities": {"chain":"chain", "funding":"wallet", "signing":"signer", "journal":"store"}
    }))?;
    let deployment_setup = serde_json::to_vec(&json!({
        "hostContext": host.context(&attempt_id(), false)?,
        "stages": []
    }))?;
    target.check_keys(&parameters)?;
    let deployment = target.start_deployment_client("checkTime", &descriptor, &deployment_setup)?;
    let expected_state =
        |total: &str| create_state(&plan, &BTreeMap::from([("total".into(), json!(total))]));
    let (initial, deployment_receipt) = host
        .finalize(deployment, &expected_state("0")?, None)
        .await?;
    ensure!(
        deployment_receipt["event"] == "Deploy",
        "wrong deployment receipt"
    );

    let operation = target.operation("checkTime", &parameters, ttl)?;
    let attempt = attempt_id();
    let mut current = Some(initial);
    let mut execution = WitnessExecution::begin_contract_operation(
        &operation,
        &mut current,
        BTreeMap::from([
            ("expected".into(), json!("14")),
            ("seed".into(), json!("7")),
            ("cutoff".into(), json!(cutoff.to_string())),
            ("enabled".into(), json!(true)),
        ]),
        host.block_time_context(&attempt)?,
        &parameters,
        &node.sync()?.state.parameters,
    )?;
    run_block_time_source(&mut execution, &attempt)?;
    let mut refusals = refusal::Refusals::default();
    refusals.add(
        "a proof without the finalized block",
        execution.prepare_contract_proof(&mut OsRng),
        "noctium_proof_InvalidPrivateInput",
    );
    let mut proof = node.prepare_contract_witness_proof(&mut execution, &mut OsRng)?;
    let mut proved = proof
        .prove(
            &LocalProver::new(StdRng::from_entropy()),
            &parameters,
            1_048_576,
            pending(),
        )
        .await?;
    let (finalized_state, receipt) = host
        .finalize(
            proved.start_call_client(&descriptor)?,
            &expected_state("14")?,
            None,
        )
        .await?;
    ensure!(receipt["event"] == "Call", "wrong block-time call receipt");
    ensure!(
        receipt["contractAddress"] == target.contract_address(),
        "block-time call changed contract address"
    );
    let finalized = node.finalized_contract_state(target.contract_address())?;
    ensure!(
        decode::<ContractState<Db>>(&finalized.bytes)?
            .data
            .get_ref()
            == expected_state("14")?.get_ref(),
        "wrong finalized block-time state"
    );
    ensure!(
        receipt["contractStateSha256"] == artifacts::digest(&finalized.bytes),
        "receipt state hash differs from finalized bytes"
    );
    let _ = finalized_state;
    Ok(json!({
        "entrypoint": "TypedWitnessBlockTime.checkTime",
        "manifestSha256": bundle_pin,
        "parametersSha256": parameters.sha256(),
        "sourceResult": "14",
        "deployment": deployment_receipt,
        "receipt": receipt,
        "exactStateSha256": artifacts::digest(&finalized.bytes),
        "refused": refusals.reasons()
    }))
}

#[test]
#[ignore = "requires the pinned K9 bundle, SRS/dust cache, and funded development node"]
fn rust_typed_witness_k7_finalizes_and_commits() {
    println!(
        "{}",
        block_on(run(Scenario::Scalar)).expect("Rust K9 typed-witness localnet qualification")
    );
}

#[test]
#[ignore = "requires the pinned block-time witness bundle, SRS/dust cache, and funded development node"]
fn rust_typed_witness_block_time_uses_finalized_node_context() {
    println!(
        "{}",
        block_on(run_block_time()).expect("Rust block-time typed-witness localnet qualification")
    );
}
