//! Opt-in funded qualification of one writable nested Bytes40 Cell lifecycle.
#![cfg(feature = "localnet")]
#[path = "common/refusal.rs"]
mod refusal;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use coin_structure::contract::ContractAddress;
use futures::{executor::block_on, future::pending};
use noctium_runtime::{
    Db, Plan,
    artifacts::{self, ContractBundleSet, Role},
    check,
    client::{
        ChainAdapter, FundingAdapter, JournalStore, NetworkPolicy, RecoveryRecord, SigningAdapter,
        Snapshot,
    },
    construct_state,
    funding::{DustMaterial, FeePolicy, UnsealedTransaction},
    load_circuit,
    localnet::{
        DEVELOPMENT_GENESIS, DevelopmentFunding, ExplicitSeal, Node, ProofCache,
        journal::DirectoryJournal,
    },
    prepare,
    proof::{self, CurrentStateContext, LocalProver, TrustedParameters, WitnessContractTarget},
    witness_execution::{
        WitnessClient, WitnessClientCommand as Command, WitnessClientReply as Reply,
    },
};
use onchain_runtime::state::ContractState;
use rand::{
    RngCore, SeedableRng,
    rngs::{OsRng, StdRng},
};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env,
    path::Path,
    thread::sleep,
    time::{Duration, Instant},
};
use transient_crypto::{curve::Fr, proofs::Zkir};

fn required(name: &str) -> Result<String> {
    env::var(name).with_context(|| format!("missing {name}"))
}

fn decode<T: serialize::Deserializable + serialize::Tagged>(bytes: &[u8]) -> Result<T> {
    let mut input = bytes;
    let value = serialize::tagged_deserialize(&mut input)?;
    ensure!(input.is_empty(), "trailing native bytes");
    Ok(value)
}

fn attempt_id() -> String {
    let mut bytes = [0u8; 32];
    OsRng.fill_bytes(&mut bytes);
    hex::encode(bytes)
}

fn payload() -> Vec<u8> {
    let mut bytes = (1..=35).collect::<Vec<u8>>();
    bytes.extend_from_slice(&[0, 0, 0, 0, 0]);
    bytes
}

fn fixed_bytes_json(bytes: &[u8]) -> Json {
    json!({"kind":"bytes", "values":bytes})
}

fn write_inputs(bytes: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("payloadArg".into(), fixed_bytes_json(bytes)),
        ("markerArg".into(), json!("81985529216486895")),
        ("counterArg".into(), json!("18446744073709551615")),
    ])
}

fn state_digest(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

struct Host<'a> {
    node: &'a Node,
    policy: &'a NetworkPolicy,
    dust: &'a DustMaterial,
    dust_parameters: &'a TrustedParameters,
    store: &'a DirectoryJournal,
    namespace: String,
}

impl Host<'_> {
    fn context(&self, attempt: &str) -> Result<noctium_runtime::host::Context> {
        let revision = self
            .store
            .revision(&self.namespace)
            .map_err(|_| anyhow!("journal revision unavailable"))?;
        Ok(serde_json::from_value(json!({
            "protocolVersion":1, "namespace":self.namespace,
            "baseRevision":revision, "attemptId":attempt,
            "providers":[], "operations":[], "commitCapability":"commit",
            "capabilities":[{"id":"commit", "namespace":self.namespace,
                "keyPrefix":"unused/", "operations":["private_state.compare_exchange.v1"]}],
        }))?)
    }

    async fn finalize(
        &self,
        mut client: WitnessClient,
    ) -> Result<(CurrentStateContext, Json, Vec<u8>)> {
        let mut snapshot = None;
        let mut revision = None;
        let mut finalized_bytes = None;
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
                            .map_err(|_| anyhow!("native receipt observation failed"))?,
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
                    "private_state.compare_exchange.v1" => {
                        let record: RecoveryRecord = serde_json::from_slice(payload()?)?;
                        let journal: Json = serde_json::from_slice(record.journal_bytes())?;
                        ensure!(
                            journal["writes"]
                                .as_object()
                                .is_some_and(|writes| writes.is_empty()),
                            "unexpected private-state writes"
                        );
                        Reply::Cas(
                            self.store
                                .compare_exchange(&record)
                                .await
                                .map_err(|_| anyhow!("private CAS failed"))?,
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
                    let bytes = client.receipt_state()?;
                    let address = status["contractAddress"]
                        .as_str()
                        .context("receipt address")?;
                    ensure!(
                        self.node.finalized_contract_state(address)?.bytes == bytes,
                        "finalized state differs from receipt"
                    );
                    finalized_bytes = Some(bytes);
                    client.command(Command::Commit)?;
                }
                "Committed" => {
                    ensure!(
                        status["privateAcknowledged"] == true && status["privateCommitted"] == true,
                        "empty private journal commit failed"
                    );
                    return Ok((
                        client.current_state_context()?,
                        status["receipt"].clone(),
                        finalized_bytes.context("missing finalized state")?,
                    ));
                }
                _ => bail!("unexpected native client status: {status}"),
            }
        }
    }
}

fn exact_state(bytes: &[u8], expected: &onchain_runtime::state::StateValue) -> Result<()> {
    let actual: ContractState<Db> = decode(bytes)?;
    ensure!(
        actual.data.get_ref() == expected,
        "finalized data differs from checked native state"
    );
    Ok(())
}

async fn run() -> Result<Json> {
    let entries = ["writeRecord", "inspect", "clearRecord"];
    let mut bundles = Vec::new();
    let mut plans = BTreeMap::new();
    let mut relations = BTreeMap::new();
    let mut pins = BTreeMap::new();
    for entry in entries {
        let path = required(&format!(
            "NOCTIUM_NESTED_BYTES40_{}_BUNDLE",
            entry.to_uppercase()
        ))?;
        let pin = required(&format!(
            "NOCTIUM_NESTED_BYTES40_{}_MANIFEST_SHA256",
            entry.to_uppercase()
        ))?;
        let bundle = artifacts::verify(Path::new(&path), Some(&pin))?;
        let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        let relation = load_circuit(bundle.file(Role::Circuit)?)?;
        ensure!(plan.entrypoint == entry, "wrong bundled entrypoint");
        plans.insert(entry, plan);
        relations.insert(entry, relation);
        pins.insert(entry, pin);
        bundles.push(bundle);
    }
    let cache = ProofCache::new(
        required("NOCTIUM_NESTED_BYTES40_PARAMETER_CACHE")?.into(),
        "https://srs.midnight.network/".parse()?,
    )?;
    let policy = NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: noctium_runtime::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    };
    let node = Node::connect(
        &required("NOCTIUM_NESTED_BYTES40_NODE")?,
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
    let ttl = node.sync()?.block.tblock.to_secs() + 1_800;
    let bundle_set = ContractBundleSet::new(bundles).context("build complete bundle set")?;
    let target =
        WitnessContractTarget::from_state_config(bundle_set, br#"{"state":{}}"#, ttl, &mut OsRng)
            .context("construct complete contract target")?;
    let namespace = format!("nested-bytes40-{}", target.contract_address());
    let store = DirectoryJournal::new(
        Path::new(&required("NOCTIUM_NESTED_BYTES40_JOURNAL")?),
        Duration::from_secs(2),
    )
    .map_err(|_| anyhow!("journal unavailable"))?;
    let host = Host {
        node: &node,
        policy: &policy,
        dust: &dust,
        dust_parameters: &dust_parameters,
        store: &store,
        namespace,
    };
    let descriptor = serde_json::to_vec(&json!({
        "abiVersion":1,
        "policy":{"networkId":policy.network_id,"genesis":policy.genesis,
            "specVersion":policy.spec_version,"transactionVersion":policy.transaction_version,
            "profile":policy.profile,"maxDust":policy.max_dust.to_string()},
        "capabilities":{"chain":"chain","funding":"wallet","signing":"signer","journal":"store"}
    }))?;
    let expected_default = construct_state(&plans["writeRecord"], &BTreeMap::new())?;
    let setup = serde_json::to_vec(&json!({
        "hostContext":host.context(&attempt_id())?, "stages":[]
    }))?;
    target.check_keys(&noctium_runtime::circuit_keys::local_parameters()?)?;
    let client = target
        .start_deployment_client("writeRecord", &descriptor, &setup)
        .context("start deployment client")?;
    let (deployed, deployment_receipt, deployment_bytes) =
        host.finalize(client).await.context("finalize deployment")?;
    exact_state(&deployment_bytes, expected_default.get_ref())?;
    let mut current = Some(deployed);
    let mut receipts = vec![deployment_receipt];
    let mut refusals = refusal::Refusals::default();
    let mut digests = vec![state_digest(&deployment_bytes)];

    let accepted_inputs = write_inputs(&payload());
    let native_write = prepare(
        &plans["writeRecord"],
        &accepted_inputs,
        &expected_default,
        &node.sync()?.state.parameters,
        ContractAddress::default(),
    )?;
    ensure!(
        check(&native_write, &relations["writeRecord"])? == native_write.activity_schedule,
        "native write relation mismatch"
    );
    for (entry, inputs, expected) in [
        (
            "writeRecord",
            accepted_inputs,
            native_write.after.state.clone(),
        ),
        ("inspect", BTreeMap::new(), native_write.after.state.clone()),
        ("clearRecord", BTreeMap::new(), expected_default.clone()),
    ] {
        let relation = &relations[entry];
        let parameters = cache.parameters(relation.k()).await?;
        let operation = target.operation(entry, &parameters, ttl)?;
        let proof = operation.prepare_call(
            &mut current,
            &parameters,
            inputs,
            &node.sync()?.state.parameters,
            &mut OsRng,
        )?;
        let proved = proof
            .prove(
                &LocalProver::new(StdRng::from_entropy()),
                &parameters,
                1_048_576,
                pending(),
            )
            .await?;
        let mut proved = Some(proved);
        let setup = serde_json::to_vec(&json!({
            "hostContext":host.context(&attempt_id())?, "stages":[]
        }))?;
        let client = target.start_call_client(&operation, &mut proved, &descriptor, &setup)?;
        let (next, receipt, bytes) = host.finalize(client).await?;
        exact_state(&bytes, expected.get_ref())?;
        current = Some(next);
        receipts.push(receipt);
        digests.push(state_digest(&bytes));
        if entry == "writeRecord" {
            let invalid = write_inputs(&payload()[..39]);
            refusals.add(
                "a payload of 39 bytes instead of 40",
                prepare(
                    &plans["writeRecord"],
                    &invalid,
                    &expected,
                    &node.sync()?.state.parameters,
                    ContractAddress::default(),
                ),
                "invalid input 'payloadArg': byte input length mismatch",
            );
            let refusal = operation.prepare_call(
                &mut current,
                &parameters,
                invalid,
                &node.sync()?.state.parameters,
                &mut OsRng,
            );
            ensure!(
                matches!(refusal, Err(proof::Error::InvalidPrivateInput)),
                "the call did not refuse the payload of 39 bytes as invalid input"
            );
            ensure!(current.is_some(), "rejected input consumed current state");
            let mut altered = prepare(
                &plans["writeRecord"],
                &write_inputs(&payload()),
                &expected,
                &node.sync()?.state.parameters,
                ContractAddress::default(),
            )?;
            check(&altered, &relations["writeRecord"])?;
            let first_input = altered
                .preimage
                .inputs
                .first_mut()
                .context("packed write input")?;
            *first_input = *first_input + Fr::from(1u64);
            refusals.add(
                "a changed packed input",
                altered.preimage.check(relations["writeRecord"].as_ir()),
                "Public transcript input mismatch",
            );
        }
    }
    ensure!(digests[1] == digests[2], "inspect changed state bytes");
    let final_state = node.finalized_contract_state(target.contract_address())?;
    ensure!(
        state_digest(&final_state.bytes) == digests[3],
        "finalized reset state differs"
    );
    ensure!(
        digests[0] == digests[3],
        "reset did not restore original contract state"
    );

    Ok(json!({
        "source":"tests/NestedFixedBytesRecordCell.lean", "profile":policy.profile,
        "genesis":policy.genesis, "contractAddress":target.contract_address(),
        "bundleManifests":pins, "parameterCache":"pinned public local cache",
        "payloadBytes":40, "trailingZeroBytes":5,
        "refused":refusals.reasons(),
        "stateSha256":digests,
        "receipts":receipts,
    }))
}

#[test]
#[ignore = "requires fresh nested Bytes40 bundles and funded development node"]
fn writable_nested_bytes40_lifecycle_finalizes() -> Result<()> {
    let evidence = block_on(run())?;
    println!("{}", serde_json::to_string(&evidence)?);
    Ok(())
}
