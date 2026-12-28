//! Funded qualification of one private record stage and its host commit boundary.
#![cfg(feature = "localnet")]
#[path = "common/refusal.rs"]
mod refusal;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use coin_structure::contract::ContractAddress;
use futures::{executor::block_on, future::pending};
use ledger::structure::LedgerParameters;
use noctium_runtime::{
    CheckedCircuit, Db, Plan,
    artifacts::{self, ContractBundleSet, Role},
    check,
    client::{
        ChainAdapter, FundingAdapter, JournalStore, NetworkPolicy, RecoveryRecord, SigningAdapter,
        Snapshot,
    },
    control::{InvocationTarget, Session},
    create_state, field_decimal,
    funding::{DustMaterial, FeePolicy, UnsealedTransaction},
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit,
    localnet::{
        DEVELOPMENT_GENESIS, DevelopmentFunding, ExplicitSeal, Node, ProofCache,
        journal::DirectoryJournal,
    },
    prepare,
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
use serialize::{Tagged, tagged_deserialize};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env,
    path::Path,
    thread::sleep,
    time::{Duration, Instant},
};
use transient_crypto::curve::{EmbeddedFr, EmbeddedGroupAffine, Fr};
use transient_crypto::proofs::Zkir;

const STEM: &str = "PrivateStateMixed.Meter.advance";
const PREFIX: &str = "noctium/PrivateStateMixed.Wallet/";
const CAPABILITY: &str = "private_state:PrivateStateMixed.Wallet";
const KEYS: [&str; 6] = [
    "saved",
    "enabled",
    "secret",
    "recipient",
    "receipt",
    "amount",
];

fn required(name: &str) -> Result<String> {
    env::var(name).with_context(|| format!("missing {name}"))
}

fn identity() -> String {
    let mut bytes = [0; 32];
    OsRng.fill_bytes(&mut bytes);
    hex::encode(bytes)
}

fn decode<T: serialize::Deserializable + Tagged>(bytes: &[u8]) -> Result<T> {
    let mut input = bytes;
    let value = tagged_deserialize(&mut input)?;
    ensure!(input.is_empty(), "trailing native bytes");
    Ok(value)
}

fn record(amount: &str, okay: bool) -> Json {
    json!({"kind":"struct","id":"MeterReceipt","fields":[
        {"name":"amount","value":{"kind":"uint","maximum":"255","value":amount}},
        {"name":"okay","value":{"kind":"bool","value":okay}}
    ]})
}

fn point(scalar: u64) -> Json {
    let point = EmbeddedGroupAffine::generator() * EmbeddedFr::from(scalar);
    json!({"kind":"jubjubPoint","x":field_decimal(point.x().unwrap()),
        "y":field_decimal(point.y().unwrap())})
}

fn initial_values() -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("saved".into(), json!("1")),
        ("enabled".into(), json!(true)),
        ("secret".into(), json!({"kind":"jubjubScalar","value":"7"})),
        ("recipient".into(), point(7)),
        ("receipt".into(), record("2", true)),
        ("amount".into(), json!("19")),
    ])
}

fn final_values() -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("saved".into(), json!("2")),
        ("enabled".into(), json!(false)),
        ("secret".into(), json!({"kind":"jubjubScalar","value":"11"})),
        ("recipient".into(), point(11)),
        ("receipt".into(), record("3", false)),
        ("amount".into(), json!("42")),
    ])
}

fn witness_types(control: &Json) -> Result<BTreeMap<String, String>> {
    let witnesses = control["witnesses"]
        .as_array()
        .context("witness signatures")?;
    let mut types = BTreeMap::new();
    for witness in witnesses {
        let key = witness["privateKey"]
            .as_str()
            .context("private witness key")?;
        let name = key.strip_prefix(PREFIX).context("unexpected private key")?;
        types.insert(
            name.to_owned(),
            witness["resultType"]
                .as_str()
                .context("result type")?
                .to_owned(),
        );
    }
    ensure!(types.len() == KEYS.len(), "unexpected private schema");
    Ok(types)
}

fn context(control: &Json, namespace: &str, attempt: &str, providers: bool) -> Result<Context> {
    let signatures = control["witnesses"]
        .as_array()
        .context("witness signatures")?;
    let mut provider_rows = Vec::new();
    if providers {
        for signature in signatures {
            provider_rows.push(Provider {
                input: signature["name"].as_str().context("witness name")?.into(),
                operation: host::READ.into(),
                capability: CAPABILITY.into(),
                arguments: BTreeMap::from([("key".into(), signature["privateKey"].clone())]),
            });
        }
    }
    Ok(Context {
        protocol_version: 1,
        namespace: namespace.into(),
        base_revision: "r0".into(),
        attempt_id: attempt.into(),
        capabilities: vec![
            Capability {
                id: CAPABILITY.into(),
                namespace: namespace.into(),
                key_prefix: PREFIX.into(),
                operations: vec![host::READ.into(), host::STAGE.into()],
            },
            Capability {
                id: "commit".into(),
                namespace: namespace.into(),
                key_prefix: PREFIX.into(),
                operations: vec![host::CAS.into()],
            },
        ],
        operations: if providers {
            vec![Operation {
                operation: host::READ.into(),
                argument_schema: BTreeMap::from([("key".into(), "Key".into())]),
                result_schema: host::SOURCE_CELL_TYPE.into(),
            }]
        } else {
            vec![]
        },
        providers: provider_rows,
        commit_capability: "commit".into(),
        limits: Limits::default(),
    })
}

fn stages(types: &BTreeMap<String, String>, values: &BTreeMap<String, Json>) -> Json {
    Json::Array(
        values
            .iter()
            .map(|(name, value)| {
                json!({
                    "abiVersion":1,"operation":host::STAGE,"capability":CAPABILITY,
                    "key":format!("{PREFIX}{name}"),"type":types[name],"value":value
                })
            })
            .collect(),
    )
}

struct Host<'a> {
    node: &'a Node,
    policy: &'a NetworkPolicy,
    dust: &'a DustMaterial,
    dust_parameters: &'a TrustedParameters,
    store: &'a DirectoryJournal,
    namespace: &'a str,
}

impl Host<'_> {
    fn values(&self) -> Result<BTreeMap<String, Option<Json>>> {
        KEYS.iter()
            .map(|name| {
                let key = format!("{PREFIX}{name}");
                let value = self
                    .store
                    .private_value(self.namespace, &key)
                    .map_err(|_| anyhow!("private record read failed"))?;
                Ok(((*name).into(), value))
            })
            .collect()
    }

    fn revision(&self) -> Result<String> {
        self.store
            .revision(self.namespace)
            .map_err(|_| anyhow!("private revision unavailable"))
    }

    async fn finalize(
        &self,
        mut client: WitnessClient,
        expected: &ChargedState<Db>,
        expected_writes: &BTreeMap<String, Json>,
    ) -> Result<(CurrentStateContext, Json, String)> {
        let before = self.values()?;
        let before_revision = self.revision()?;
        let mut snapshot: Option<Snapshot> = None;
        let mut revision = None;
        let deadline = Instant::now() + Duration::from_secs(120);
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
                        snapshot = Some(Snapshot {
                            chain: live.chain.clone(),
                            finalized_hash: live.finalized_hash.clone(),
                            height: live.height,
                            state: live.state.clone(),
                            block: live.block.clone(),
                        });
                        Reply::Snapshot(live)
                    }
                    "funding.native.v1" => Reply::Funded(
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
                        .fund(
                            &decode(payload()?)?,
                            snapshot.as_ref().context("funding snapshot")?,
                            self.policy,
                        )
                        .await
                        .map_err(|_| anyhow!("native funding failed"))?,
                    ),
                    "approval.sign.v1" => Reply::Signed(
                        ExplicitSeal::new(
                            |_: &UnsealedTransaction, policy: &NetworkPolicy| policy == self.policy,
                            StdRng::from_entropy(),
                        )
                        .approve_and_sign(
                            &decode(payload()?)?,
                            snapshot.as_ref().context("signing snapshot")?,
                            self.policy,
                        )
                        .await
                        .map_err(|_| anyhow!("native signing failed"))?,
                    ),
                    "chain.submit.v1" => Reply::Submitted(
                        self.node
                            .submit(request.transaction().context("submit binding")?)
                            .await
                            .map_err(|_| anyhow!("native submission failed"))?,
                    ),
                    "chain.observe.v1" => Reply::Observed(
                        self.node
                            .observe(request.transaction().context("observe binding")?)
                            .await
                            .map_err(|_| anyhow!("native observation failed"))?,
                    ),
                    "journal.persist.v1" => {
                        let record = serde_json::from_slice(payload()?)?;
                        let acknowledgement = self
                            .store
                            .persist(&record, revision)
                            .await
                            .map_err(|_| anyhow!("journal persist failed"))?;
                        revision = Some(acknowledgement.revision);
                        Reply::Persisted(acknowledgement)
                    }
                    host::CAS => {
                        let record: RecoveryRecord = serde_json::from_slice(payload()?)?;
                        let journal: Json = serde_json::from_slice(record.journal_bytes())?;
                        let writes = journal["writes"].as_object().context("journal writes")?;
                        ensure!(writes.len() == expected_writes.len(), "wrong write count");
                        for (name, expected_value) in expected_writes {
                            ensure!(
                                writes[&format!("{PREFIX}{name}")]["value"] == *expected_value,
                                "wrong private record write"
                            );
                        }
                        ensure!(
                            self.values()? == before,
                            "private record changed before finality"
                        );
                        let first = self
                            .store
                            .compare_exchange(&record)
                            .await
                            .map_err(|_| anyhow!("private CAS failed"))?;
                        ensure!(first.committed, "private CAS did not commit");
                        let replay = self
                            .store
                            .compare_exchange(&record)
                            .await
                            .map_err(|_| anyhow!("private CAS replay failed"))?;
                        ensure!(
                            replay.committed
                                && replay.revision == first.revision
                                && replay.identity.attempt_id == first.identity.attempt_id,
                            "repeated receipt created a new update"
                        );
                        Reply::Cas(first)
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
                        self.values()? == before,
                        "private record changed before finality"
                    );
                    client.command(Command::Commit)?;
                }
                "Committed" => {
                    ensure!(
                        status["privateAcknowledged"] == true && status["privateCommitted"] == true,
                        "private commit failed"
                    );
                    for (name, value) in expected_writes {
                        ensure!(
                            self.values()?[name]
                                .as_ref()
                                .is_some_and(|v| &v["value"] == value),
                            "private record missing after commit"
                        );
                    }
                    ensure!(
                        self.revision()? != before_revision,
                        "private revision did not advance"
                    );
                    let digest = artifacts::digest(&serde_json::to_vec(&self.values()?)?);
                    return Ok((
                        client.current_state_context()?,
                        status["receipt"].clone(),
                        digest,
                    ));
                }
                _ => bail!("unexpected native client status: {status}"),
            }
        }
    }
}

fn disabled_record_refused(error: &Json, reads: &[String]) -> bool {
    reads == KEYS
        && error
            == &json!({
                "code":"execution_rejected","message":"enabled must hold",
                "span":{"file":"tests/PrivateStateMixed.lean","line":35,"column":1}
            })
}

#[test]
fn only_the_disabled_record_refusal_after_all_reads_counts() {
    let reads = KEYS.map(String::from);
    let file = "tests/PrivateStateMixed.lean";
    let source =
        std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join(file))
            .unwrap();
    let line = source
        .lines()
        .position(|line| line.starts_with("noctium_witness_circuit consume "))
        .unwrap()
        + 1;
    let rejection = json!({
        "code":"execution_rejected","message":"enabled must hold",
        "span":{"file":file,"line":line,"column":1}
    });
    assert!(disabled_record_refused(&rejection, &reads));
    assert!(!disabled_record_refused(&rejection, &reads[..5]));
    let mut swapped = reads.clone();
    swapped.swap(0, 1);
    assert!(!disabled_record_refused(&rejection, &swapped));
    for (pointer, replacement) in [
        ("/code", json!("provider_failed")),
        ("/message", json!("other")),
        ("/span/line", json!(line + 1)),
    ] {
        let mut changed = rejection.clone();
        *changed.pointer_mut(pointer).unwrap() = replacement;
        assert!(!disabled_record_refused(&changed, &reads));
    }
    assert!(!disabled_record_refused(
        &json!({"code":"execution_rejected"}),
        &reads
    ));
}

fn run_source(
    execution: &mut WitnessExecution,
    attempt: &str,
    stored: &BTreeMap<String, Json>,
    should_complete: bool,
) -> Result<Vec<String>> {
    let staged = final_values();
    let mut reads = Vec::new();
    for _ in 0..32 {
        let status = execution.advance()?;
        match status["status"].as_str().unwrap_or_default() {
            "completed" => {
                ensure!(should_complete, "rejected source completed");
                ensure!(reads.len() == 8, "unexpected source read count");
                return Ok(reads);
            }
            "failed" => {
                ensure!(
                    !should_complete && disabled_record_refused(&status["error"], &reads),
                    "unexpected source failure after {reads:?}: {}",
                    status.as_json()
                );
                return Ok(reads);
            }
            "need_host" => {
                let request = &status["request"];
                let private = execution.private_request()?;
                let key = private["arguments"]["key"]
                    .as_str()
                    .context("private read key")?;
                let name = key
                    .strip_prefix(PREFIX)
                    .context("unexpected private read")?;
                ensure!(KEYS.contains(&name), "unknown private read");
                let name_in_request = request["name"].as_str().context("private witness name")?;
                let schema = request["schema"]
                    .as_str()
                    .context("private witness schema")?;
                let value = if let Some(write) = private["invocationWrites"].get(key) {
                    ensure!(
                        write["value"] == staged[name],
                        "wrong tentative record state"
                    );
                    staged[name].clone()
                } else {
                    stored[name].clone()
                };
                reads.push(name.to_owned());
                execution.resume_typed(GeneratedBinding::reply(
                    request,
                    attempt,
                    (name_in_request, host::READ, CAPABILITY, schema),
                    value,
                )?)?;
            }
            other => bail!("unexpected source status {other}"),
        }
    }
    bail!("private record source exceeded the request bound")
}

#[expect(
    clippy::too_many_arguments,
    reason = "Pass each transcript input separately for single-field mutations"
)]
fn reject_changed_native_transcript(
    parameters: &LedgerParameters,
    control: &Json,
    plan: &Plan,
    circuit: &CheckedCircuit,
    relation: &Json,
    contract_address: &str,
    namespace: &str,
    revision: &str,
    stored: &BTreeMap<String, Json>,
) -> Result<refusal::Refusals> {
    let attempt = identity();
    let mut host_context = context(control, namespace, &attempt, true)?;
    host_context.base_revision = revision.into();
    let binding = control["binding"].as_str().context("witness binding")?;
    let pin = hex::encode(Sha256::digest(binding.as_bytes()));
    let mut session = Session::from_json_with_invocation_target(
        control.clone(),
        call_inputs(),
        host_context,
        Some(&pin),
        Some(InvocationTarget {
            contract_address: contract_address.into(),
            entrypoint: "advance".into(),
        }),
    )?;
    let staged = final_values();
    for _ in 0..32 {
        let status = session.advance()?;
        match status["status"].as_str().unwrap_or_default() {
            "completed" => break,
            "need_host" => {
                let request = &status["request"];
                let private = session.private_request()?;
                let key = private["arguments"]["key"]
                    .as_str()
                    .context("private read key")?;
                let name = key
                    .strip_prefix(PREFIX)
                    .context("unexpected private read")?;
                let schema = request["schema"]
                    .as_str()
                    .context("private witness schema")?;
                let value = if private["invocationWrites"].get(key).is_some() {
                    staged[name].clone()
                } else {
                    stored[name].clone()
                };
                session.resume_typed(GeneratedBinding::reply(
                    request,
                    &attempt,
                    (
                        request["name"].as_str().context("private witness name")?,
                        host::READ,
                        CAPABILITY,
                        schema,
                    ),
                    value,
                )?)?;
            }
            other => bail!("unexpected source status in native rejection case: {other}"),
        }
    }
    let completion = session.private_completion(relation)?;
    let inputs = serde_json::from_value(completion["inputs"].clone())?;
    let state = create_state(plan, &BTreeMap::from([("count".into(), json!("1"))]))?;
    let mut native = prepare(
        plan,
        &inputs,
        &state,
        parameters,
        ContractAddress::default(),
    )?;
    check(&native, circuit)?;
    native.preimage.private_transcript[2] = Fr::from(0u64);
    let mut refusals = refusal::Refusals::default();
    refusals.add(
        "a changed stored value in the private transcript",
        native.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );
    Ok(refusals)
}

fn call_inputs() -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("expected".into(), json!("2")),
        (
            "replacement".into(),
            json!({"kind":"jubjubScalar","value":"11"}),
        ),
        ("replacementAmount".into(), json!("23")),
    ])
}

async fn run() -> Result<Json> {
    let bundle_pin = required("NOCTIUM_PRIVATE_RECORD_STAGE_MANIFEST_SHA256")?;
    let bundle = artifacts::verify(
        Path::new(&required("NOCTIUM_PRIVATE_RECORD_STAGE_BUNDLE")?),
        Some(&bundle_pin),
    )?;
    // A deployment installs every entrypoint of the contract.
    let conditional = artifacts::verify(
        Path::new(&required(
            "NOCTIUM_PRIVATE_RECORD_STAGE_CONDITIONAL_BUNDLE",
        )?),
        Some(&required(
            "NOCTIUM_PRIVATE_RECORD_STAGE_CONDITIONAL_MANIFEST_SHA256",
        )?),
    )?;
    let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    let control: Json = serde_json::from_slice(bundle.file(Role::WitnessControl)?)?;
    let types = witness_types(&control)?;
    let circuit_sha256 = artifacts::digest(bundle.file(Role::Circuit)?);
    let relation: Json = serde_json::from_slice(bundle.file(Role::Circuit)?)?;
    let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
    let cache = ProofCache::new(
        required("NOCTIUM_PRIVATE_RECORD_STAGE_PARAMETER_CACHE")?.into(),
        "https://srs.midnight.network/".parse()?,
    )?;
    let parameters = cache.parameters(circuit.k()).await?;
    let dust = cache.dust().await?;
    let dust_parameters = cache.parameters(dust.k()).await?;
    let policy = NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: noctium_runtime::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    };
    let node = Node::connect(
        &required("NOCTIUM_PRIVATE_RECORD_STAGE_NODE")?,
        policy.clone(),
        Duration::from_secs(30),
        64 * 1024 * 1024,
        100_000,
    )?;
    let mut seed = [0; 32];
    seed[31] = 1;
    node.attach_dust_seed(&seed)?;
    let ttl = node.sync()?.block.tblock.to_secs() + 1_800;
    let target = WitnessContractTarget::from_state_config(
        ContractBundleSet::new(vec![bundle, conditional])?,
        br#"{"state":{"initial":"1"}}"#,
        ttl,
        &mut OsRng,
    )?;
    let namespace = format!("private-record-stage-{}", target.contract_address());
    let store = DirectoryJournal::new(
        Path::new(&required("NOCTIUM_PRIVATE_RECORD_STAGE_JOURNAL")?),
        Duration::from_secs(2),
    )
    .map_err(|_| anyhow!("private record journal unavailable"))?;
    let host = Host {
        node: &node,
        policy: &policy,
        dust: &dust,
        dust_parameters: &dust_parameters,
        store: &store,
        namespace: &namespace,
    };
    ensure!(
        host.values()?.values().all(Option::is_none),
        "private namespace is not fresh"
    );
    let descriptor = serde_json::to_vec(&json!({
        "abiVersion":1,
        "policy": {"networkId":policy.network_id,"genesis":policy.genesis,
            "specVersion":policy.spec_version,"transactionVersion":policy.transaction_version,
            "profile":policy.profile,"maxDust":policy.max_dust.to_string()},
        "capabilities":{"chain":"chain","funding":"wallet","signing":"signer","journal":"store"}
    }))?;
    let old = initial_values();
    let persisted_before_call = BTreeMap::from([("amount".into(), old["amount"].clone())]);
    let initial_private_digest = artifacts::digest(&serde_json::to_vec(&host.values()?)?);
    let deployment_setup = serde_json::to_vec(&json!({
        "hostContext":context(&control, &namespace, &identity(), false)?,
        "stages":stages(&types, &persisted_before_call),
    }))?;
    let expected =
        |count: &str| create_state(&plan, &BTreeMap::from([("count".into(), json!(count))]));
    target.check_keys(&noctium_runtime::circuit_keys::local_parameters()?)?;
    let (mut current, deployment_receipt, initialized_digest) = host
        .finalize(
            target
                .start_deployment_client("advance", &descriptor, &deployment_setup)
                .context("start private record deployment")?,
            &expected("1")?,
            &persisted_before_call,
        )
        .await
        .context("finalize private record deployment")?;
    ensure!(
        host.values()?["amount"]
            .as_ref()
            .is_some_and(|v| v["value"] == old["amount"]),
        "initial private amount did not persist"
    );
    let operation = target.operation("advance", &parameters, ttl)?;

    let cancelled_attempt = identity();
    let mut cancelled_context = context(&control, &namespace, &cancelled_attempt, true)?;
    cancelled_context.base_revision = host.revision()?;
    let mut saved = Some(current);
    let mut cancelled = WitnessExecution::begin_contract_operation(
        &operation,
        &mut saved,
        call_inputs(),
        cancelled_context,
        &parameters,
        &node.sync()?.state.parameters,
    )?;
    let reads = run_source(&mut cancelled, &cancelled_attempt, &old, true)?;
    let (_, returned) = cancelled.cancel_contract_operation()?;
    current = returned;
    let refusals = reject_changed_native_transcript(
        &node.sync()?.state.parameters,
        &control,
        &plan,
        &circuit,
        &relation,
        target.contract_address(),
        &namespace,
        &host.revision()?,
        &old,
    )?;

    let accepted_attempt = identity();
    let mut accepted_context = context(&control, &namespace, &accepted_attempt, true)?;
    accepted_context.base_revision = host.revision()?;
    let mut saved = Some(current);
    let mut accepted = WitnessExecution::begin_contract_operation(
        &operation,
        &mut saved,
        call_inputs(),
        accepted_context,
        &parameters,
        &node.sync()?.state.parameters,
    )?;
    ensure!(
        run_source(&mut accepted, &accepted_attempt, &old, true)? == reads,
        "accepted source read order differs from cancelled source"
    );
    let mut proof = accepted.prepare_contract_proof(&mut OsRng)?;
    let mut proved = proof
        .prove(
            &LocalProver::new(StdRng::from_entropy()),
            &parameters,
            1_048_576,
            pending(),
        )
        .await?;
    let (current, accepted_receipt, final_private_digest) = host
        .finalize(
            proved.start_call_client(&descriptor)?,
            &expected("2")?,
            &final_values(),
        )
        .await?;
    let finalized = node.finalized_contract_state(target.contract_address())?;
    let final_state_digest = artifacts::digest(&finalized.bytes);
    ensure!(
        accepted_receipt["contractStateSha256"] == final_state_digest,
        "receipt differs from finalized state"
    );

    let rejected_attempt = identity();
    let mut rejected_context = context(&control, &namespace, &rejected_attempt, true)?;
    rejected_context.base_revision = host.revision()?;
    let mut saved = Some(current);
    let mut rejected = WitnessExecution::begin_contract_operation(
        &operation,
        &mut saved,
        call_inputs(),
        rejected_context,
        &parameters,
        &node.sync()?.state.parameters,
    )?;
    let mut invalid = old.clone();
    invalid.insert("enabled".into(), json!(false));
    run_source(&mut rejected, &rejected_attempt, &invalid, false)?;

    Ok(json!({
        "entrypoint":STEM,
        "manifestSha256":bundle_pin,
        "circuitSha256":circuit_sha256,
        "parametersSha256":parameters.sha256(),
        "initialPrivateSha256":initial_private_digest,
        "initializedPrivateSha256":initialized_digest,
        "finalPrivateSha256":final_private_digest,
        "finalStateSha256":final_state_digest,
        "sourceReadOrder":reads,
        "deployment":deployment_receipt,
        "acceptedCall":accepted_receipt,
        "cancelledBeforeSubmission":true,
        "refused":refusals.reasons(),
        "repeatedCasReceiptIdempotent":true,
    }))
}

#[test]
#[ignore = "requires a fresh private record bundle and funded isolated development node"]
fn private_record_stage_commits_once_after_finality() -> Result<()> {
    let result = block_on(run())?;
    println!("{result}");
    Ok(())
}
