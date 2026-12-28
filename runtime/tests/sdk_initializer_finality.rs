//! Fund the SDK initializer replay actions on a disposable node.
#![cfg(feature = "localnet")]

#[path = "sdk_initializer_finality/call.rs"]
mod call;
#[path = "sdk_initializer_finality/channel.rs"]
mod channel;
#[path = "common/refusal.rs"]
mod common_refusal;
#[path = "sdk_initializer_finality/driver.rs"]
mod driver;
#[path = "sdk_initializer_finality/key_test.rs"]
mod key_test;
#[path = "sdk_initializer_finality/read.rs"]
mod read;
#[path = "sdk_initializer_finality/refusal.rs"]
mod refusal;
#[path = "sdk_initializer_finality/verify.rs"]
mod verify;

use anyhow::{Context, Result, ensure};
use base_crypto::{fab::AlignedValue, time::Timestamp};
use futures::executor::block_on;
use ledger::structure::{ContractAction, ContractDeploy, Transaction};
use noctium_runtime::{
    Db,
    artifacts::digest,
    assembly::NativeIntent,
    client::{
        BoundTransaction, ChainAdapter, ContractEvent, FinalizedReceipt, NetworkPolicy,
        PublicTransactionReference, Submission,
    },
    deployment_audit::{decode, encode},
    funding::{CONTRACT_SEGMENT, FeePolicy, SealedTransaction, UnsealedTransaction},
    localnet::{DEVELOPMENT_GENESIS, DevelopmentFunding, ExplicitSeal, Node, ProofCache, Rpc},
};
use onchain_runtime::state::{ContractOperation, ContractState, EntryPointBuf, StateValue};
use parity_scale_codec::{Compact, Decode};
use rand::{SeedableRng, rngs::StdRng};
use refusal::InspectRefusal;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env,
    fs::{self, File},
    io::Write,
    path::Path,
    time::{Duration, Instant},
};

const SEEDS: [u64; 3] = [0, 19, 65535];
const ADDRESS_CORPUS: &str = "d4ec7815aeec61fc0b01a48324073d9015070583df22d543ef614716dd0fc9e9";

fn check_state(
    state: &ContractState<Db>,
    seed: u64,
    spent: bool,
    inspect: &ContractOperation,
) -> Result<()> {
    let StateValue::Array(cells) = state.data.get_ref() else {
        anyhow::bail!("constructor state is not an array");
    };
    ensure!(cells.len() == 2, "wrong constructor cell count");
    let expected: [AlignedValue; 2] = [u16::try_from(seed)?.into(), u8::from(spent).into()];
    for (index, value) in expected.into_iter().enumerate() {
        let Some(StateValue::Cell(cell)) = cells.get(index) else {
            anyhow::bail!("missing constructor cell {index}");
        };
        ensure!(
            **cell == value,
            "wrong constructor cell {index} for seed {seed}"
        );
    }

    ensure!(state.operations.size() == 1, "wrong operation count");
    let operation = state
        .operations
        .get(&EntryPointBuf(b"inspect".to_vec()))
        .context("missing inspect slot")?;
    ensure!(*operation == *inspect, "wrong inspect operation");
    Ok(())
}

fn load_actions(
    dir: &Path,
    inspect: &ContractOperation,
) -> Result<Vec<(Vec<u8>, ContractDeploy<Db>)>> {
    let mut corpus = Sha256::new();
    let mut actions = Vec::new();
    for seed in SEEDS {
        let tagged = fs::read(dir.join(format!("{seed}.deploy.bin")))?;
        let deploy: ContractDeploy<Db> = decode(&tagged)?;
        ensure!(encode(&deploy)? == tagged, "noncanonical tagged deploy");
        check_state(&deploy.initial_state, seed, false, inspect)?;
        ensure!(
            hex::encode(deploy.address().0.0) == digest(&tagged),
            "deploy address"
        );
        corpus.update(deploy.address().0.0);
        actions.push((tagged, deploy));
    }
    ensure!(
        hex::encode(corpus.finalize()) == ADDRESS_CORPUS,
        "deploy corpus pin"
    );
    Ok(actions)
}

fn check_deploy_action(transaction: &[u8], tagged: &[u8]) -> Result<()> {
    let tx: SealedTransaction = decode(transaction)?;
    let Transaction::Standard(tx) = tx else {
        anyhow::bail!("wrong sealed transaction type");
    };
    let intent = tx
        .intents
        .get(&CONTRACT_SEGMENT)
        .context("missing deploy intent")?;
    let mut actions = intent.actions.iter_deref();
    let Some(ContractAction::Deploy(deploy)) = actions.next() else {
        anyhow::bail!("missing deploy action");
    };
    ensure!(
        actions.next().is_none() && encode(&**deploy)? == tagged,
        "sealed deploy action differs from replay"
    );
    Ok(())
}

fn hex_bytes(value: &Value) -> Result<Vec<u8>> {
    let text = value.as_str().context("missing RPC hex data")?;
    Ok(hex::decode(
        text.strip_prefix("0x").context("RPC hex prefix")?,
    )?)
}

fn native_bytes(mut encoded: &[u8]) -> Result<&[u8]> {
    // The development runtime uses an unsigned v4 extrinsic with two call indices.
    let size = Compact::<u32>::decode(&mut encoded)?.0 as usize;
    ensure!(
        size == encoded.len() && size >= 4 && encoded[0] == 4,
        "extrinsic envelope"
    );
    encoded = &encoded[3..];
    let payload = Compact::<u32>::decode(&mut encoded)?.0 as usize;
    ensure!(
        (1..=4 * 1024 * 1024).contains(&payload) && payload == encoded.len(),
        "extrinsic payload"
    );
    Ok(encoded)
}

fn observe(
    node: &Node,
    rpc: &Rpc,
    bound: &BoundTransaction,
    receipt: &FinalizedReceipt,
    expected: &[u8],
) -> Result<()> {
    let hash = hex::encode(hex_bytes(
        &rpc.call("chain_getBlockHash", json!([receipt.height]))?,
    )?);
    ensure!(hash == receipt.block_hash, "canonical inclusion block");
    let block = rpc.call("chain_getBlock", json!([format!("0x{hash}")]))?;
    let encoded = hex_bytes(&block["block"]["extrinsics"][receipt.extrinsic_index as usize])?;
    let native = native_bytes(&encoded)?;
    ensure!(
        rpc.metadata(&hash)?.extrinsic(native)? == encoded && native == bound.bytes(),
        "canonical included extrinsic"
    );
    let reference = PublicTransactionReference::from_bytes(
        bound.policy().clone(),
        native,
        receipt.height.checked_sub(1).context("genesis inclusion")?,
        expected,
    )?;
    let seen = node
        .observe_public_reference(&reference)?
        .context("missing public reference receipt")?;
    reference.check_receipt(&seen)?;
    ensure!(
        seen.height == receipt.height
            && seen.block_hash == hash
            && seen.extrinsic_index == receipt.extrinsic_index
            && seen.extrinsic_hash == receipt.extrinsic_hash,
        "public observation differs from the bound receipt"
    );
    ensure!(
        node.finalized_contract_state(&receipt.contract_address)?
            .bytes
            == expected,
        "wrong state at the finalized head"
    );
    Ok(())
}

#[test]
#[ignore = "requires tagged initializer replay actions, the pinned inspect files and K7 SRS"]
fn sdk_initializer_action_preflight() -> Result<()> {
    let material = block_on(call::InspectMaterial::load())?;
    let actions = env::var("NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS")?;
    load_actions(Path::new(&actions), &material.operation)?;
    Ok(())
}

#[test]
#[ignore = "requires tagged initializer replay actions and a funded disposable node"]
fn sdk_initializer_funded_finality() -> Result<()> {
    funded(false, None)
}

#[test]
#[ignore = "requires the pinned inspect files and K9 SRS"]
fn sdk_inspection_preflight() -> Result<()> {
    block_on(call::InspectMaterial::load())?;
    Ok(())
}

#[test]
#[ignore = "requires a funded disposable node and the inspect fixture"]
fn sdk_inspection_funded_finality() -> Result<()> {
    funded(true, None)
}

#[test]
#[ignore = "requires generated inspection client and funded disposable node"]
fn sdk_generated_inspection_funded_finality() -> Result<()> {
    funded(true, Some(channel::Host::Node))
}

#[test]
#[ignore = "requires the installed SDK bundle and funded disposable node"]
fn sdk_node_bundle_inspection_funded_finality() -> Result<()> {
    funded(true, Some(channel::Host::NodeBundle))
}

#[test]
#[ignore = "requires the staged Chrome driver and funded disposable node"]
fn sdk_browser_inspection_funded_finality() -> Result<()> {
    funded(true, Some(channel::Host::Chrome))
}

fn funded(inspect: bool, generated: Option<channel::Host>) -> Result<()> {
    let material = &block_on(call::InspectMaterial::load())?;
    let actions = env::var("NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS")?;
    let actions = load_actions(Path::new(&actions), &material.operation)?;
    let output = env::var("NOCTIUM_CONSTRUCTOR_FINALITY")?;
    ensure!(
        !Path::new(&output).try_exists()?,
        "finality output already exists"
    );

    block_on(async {
        let endpoint = env::var("NOCTIUM_CONSTRUCTOR_NODE")?;
        let url = reqwest::Url::parse(&endpoint)?;
        ensure!(
            url.scheme() == "http"
                && matches!(url.host_str(), Some("127.0.0.1" | "[::1]"))
                && url.port().is_some()
                && url.username().is_empty()
                && url.password().is_none()
                && url.path() == "/"
                && url.query().is_none()
                && url.fragment().is_none(),
            "expected a disposable loopback node"
        );
        let policy = NetworkPolicy {
            network_id: "undeployed".into(),
            genesis: DEVELOPMENT_GENESIS.into(),
            spec_version: 3_000_000,
            transaction_version: 4,
            profile: noctium_runtime::profile::NAME.into(),
            max_dust: 10u128.pow(22),
        };
        let timeout = Duration::from_secs(30);
        let node = Node::connect(&endpoint, policy.clone(), timeout, 64 << 20, 100_000)?;
        node.check_development_runtime()?;
        let rpc = Rpc::new(&endpoint, timeout, 64 << 20)?;

        // The public disposable development fixture funds this seed at genesis.
        let mut fixture = [0; 32];
        fixture[31] = 1;
        node.attach_dust_seed(&fixture)?;
        let cache = ProofCache::new(
            env::var("NOCTIUM_CONSTRUCTOR_DUST_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let dust = cache.dust().await.context("load DUST material")?;
        let parameters = cache
            .parameters(dust.k())
            .await
            .context("load DUST parameters")?;
        let funding = || {
            DevelopmentFunding::new(
                &node,
                &dust,
                &parameters,
                FeePolicy {
                    max_dust: policy.max_dust,
                    margin_blocks: 3,
                    max_spends: 8,
                },
                StdRng::from_entropy(),
            )
        };
        let signer = || {
            ExplicitSeal::new(
                |_: &UnsealedTransaction, candidate: &NetworkPolicy| candidate == &policy,
                StdRng::from_entropy(),
            )
        };
        let mut rows = Vec::new();

        for (seed, (tagged, deploy)) in SEEDS.into_iter().zip(actions) {
            let snapshot = node.sync()?;
            let ttl = Timestamp::from_secs(snapshot.block.tblock.to_secs() + 1800);
            let native_address = deploy.address();
            let address = hex::encode(native_address.0.0);
            let expected = encode(&deploy.initial_state)?;
            let mut client = if let Some(host) = generated {
                Some(driver::Driver::deploy(
                    host,
                    seed,
                    &address,
                    material,
                    &deploy.initial_state,
                )?)
            } else {
                None
            };
            let intent = NativeIntent::empty(&mut StdRng::from_entropy(), ttl).add_deploy(deploy);
            let (_, proved) = intent
                .prove(
                    CONTRACT_SEGMENT,
                    zswap::prove::zkir_v4::ZkirV4ProvingProvider {
                        rng: StdRng::from_entropy(),
                        resolver: &dust,
                        params: &parameters,
                    },
                    &snapshot.state.parameters.cost_model.runtime_cost_model,
                )
                .await?;
            let bound =
                BoundTransaction::prepare(&proved, policy.clone(), &node, &funding(), &signer())
                    .await
                    .with_context(|| format!("fund and bind deploy for seed {seed}"))?;
            ensure!(
                bound.event() == ContractEvent::Deploy
                    && bound.contract_address() == address
                    && bound.expected_state() == expected,
                "wrong bound deployment for seed {seed}"
            );
            check_deploy_action(bound.bytes(), &tagged)?;
            let receipt = settle(&node, &rpc, &bound, &expected, seed).await?;
            let finalized = decode(&receipt.contract_state)?;
            check_state(&finalized, seed, false, &material.operation)?;
            let mut row = json!({"seedValue":seed.to_string(),"receipt":project(&receipt)});
            if inspect {
                if let Some(peer) = &mut client {
                    peer.commit(&receipt, &material.impact, None)?;
                }
                let before = node.sync()?;
                refusal::check_refusal(
                    &node,
                    native_address,
                    material,
                    &before.state.parameters,
                    &receipt.contract_state,
                    seed,
                    InspectRefusal::CallNotAllowed,
                    &mut client,
                )?;
                if let Some(peer) = &mut client {
                    peer.refuse("permission")?;
                }
                let (proved, predicted, opening, result) = material
                    .prove(
                        &before,
                        native_address,
                        &receipt.contract_state,
                        seed,
                        driver::inputs(&mut client, true)?,
                    )
                    .await?;
                let call = BoundTransaction::prepare_proved_call(
                    &proved,
                    noctium_runtime::client::CallOrigin::from_snapshot(&proved, &before.state)?,
                    policy.clone(),
                    &node,
                    &funding(),
                    &signer(),
                )
                .await
                .with_context(|| format!("fund and bind inspect for seed {seed}"))?;
                ensure!(
                    call.event() == ContractEvent::Call
                        && call.contract_address() == address
                        && call.expected_state() == predicted,
                    "wrong bound inspection for seed {seed}"
                );
                verify::inspect(
                    call.bytes(),
                    &material.operation,
                    &address,
                    seed,
                    opening,
                    &material.verifier_params,
                )?;
                let accepted = settle(&node, &rpc, &call, &predicted, seed).await?;
                let finalized = decode(&accepted.contract_state)?;
                check_state(&finalized, seed, true, &material.operation)?;
                if let Some(peer) = &mut client {
                    peer.commit(&accepted, &material.impact, Some(result))?;
                }
                refusal::check_refusal(
                    &node,
                    native_address,
                    material,
                    &node.sync()?.state.parameters,
                    &accepted.contract_state,
                    seed,
                    InspectRefusal::AlreadySpent,
                    &mut client,
                )?;
                if let Some(mut peer) = client {
                    peer.refuse("spent")?;
                    row["transcriptSha256"] = Value::String(peer.finish()?);
                }
                row["call"] = project(&accepted);
            }
            rows.push(row);
        }

        let mut file = File::create_new(output)?;
        serde_json::to_writer_pretty(&mut file, &rows)?;
        file.write_all(b"\n")?;
        Ok(())
    })
}

async fn settle(
    node: &Node,
    rpc: &Rpc,
    bound: &BoundTransaction,
    expected: &[u8],
    seed: u64,
) -> Result<FinalizedReceipt> {
    ensure!(
        node.submit(bound)
            .await
            .is_ok_and(|answer| answer == Submission::Broadcast),
        "broadcast failed for seed {seed}"
    );
    let deadline = Instant::now() + Duration::from_secs(120);
    let receipt = loop {
        if let Some(receipt) = node.finalized_receipt(bound)? {
            break receipt;
        }
        ensure!(
            Instant::now() < deadline,
            "finality timeout for seed {seed}"
        );
        std::thread::sleep(Duration::from_millis(500));
    };
    bound.check_receipt(&receipt)?;

    observe(node, rpc, bound, &receipt, expected)?;
    Ok(receipt)
}

fn project(receipt: &FinalizedReceipt) -> Value {
    json!({
        "event": receipt.event,
        "transactionId": receipt.transaction_id,
        "contractAddress": receipt.contract_address,
        "height": receipt.height.to_string(),
        "blockHash": receipt.block_hash,
        "finalizedHeight": receipt.finalized_height.to_string(),
        "finalizedHash": receipt.finalized_hash,
        "extrinsicHash": receipt.extrinsic_hash,
        "extrinsicIndex": receipt.extrinsic_index,
        "contractStateSha256": digest(&receipt.contract_state),
        "contractStateBytes": receipt.contract_state.len(),
    })
}
