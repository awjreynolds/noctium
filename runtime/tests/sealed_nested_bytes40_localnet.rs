//! Opt-in funded qualification of a sealed nested Bytes40 Cell and writable neighbor.
#![cfg(feature = "localnet")]
#[path = "common/refusal.rs"]
mod refusal;

use anyhow::{Context as _, Result, bail, ensure};
use futures::{executor::block_on, future::pending};
use noctium_runtime::{
    Db, Plan, artifacts,
    client::{ChainAdapter, NetworkPolicy, Submission},
    construct_state,
    funding::{CONTRACT_SEGMENT, FeePolicy, UnsealedTransaction},
    localnet::{DevelopmentFunding, ExplicitSeal, Node, ProofCache},
    proof::{self, LocalProver, PreparedProof},
};
use onchain_runtime::state::{ContractState, StateValue};
use rand::{
    SeedableRng,
    rngs::{OsRng, StdRng},
};
use serde_json::{Value as Json, json};
use serialize::Serializable;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    path::Path,
    time::{Duration, Instant},
};
use transient_crypto::{curve::Fr, fab::AlignedValueExt};

fn settings(name: &str) -> Result<String> {
    std::env::var(name).with_context(|| format!("missing {name}"))
}

fn payload() -> Vec<u8> {
    let mut bytes = (1..=35).collect::<Vec<u8>>();
    bytes.extend_from_slice(&[0, 0, 0, 0, 0]);
    bytes
}

fn constructor_arguments(bytes: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("payload".into(), json!({"kind":"bytes", "values":bytes})),
        ("marker".into(), json!("81985529216486895")),
        ("count".into(), json!("18446744073709551615")),
    ])
}

fn config(bytes: &[u8]) -> Vec<u8> {
    serde_json::to_vec(&json!({"state":constructor_arguments(bytes), "inputs":{}})).unwrap()
}

fn decoded_state(bytes: &[u8]) -> Result<ContractState<Db>> {
    let mut cursor = bytes;
    let state = serialize::tagged_deserialize(&mut cursor)?;
    ensure!(cursor.is_empty(), "trailing state bytes");
    Ok(state)
}

fn slot_bytes(state: &ContractState<Db>, index: usize) -> Result<Vec<u8>> {
    let StateValue::Array(slots) = state.data.get_ref() else {
        bail!("expected root state array");
    };
    let mut bytes = Vec::new();
    slots
        .get(index)
        .context("missing state slot")?
        .serialize(&mut bytes)?;
    Ok(bytes)
}

async fn run() -> Result<Json> {
    let bundle_path = settings("NOCTIUM_SEALED_NESTED_BYTES40_BUNDLE")?;
    let pin = settings("NOCTIUM_SEALED_NESTED_BYTES40_MANIFEST_SHA256")?;
    let bundle = artifacts::verify(Path::new(&bundle_path), Some(&pin))?;
    let cache = ProofCache::new(
        settings("NOCTIUM_SEALED_NESTED_BYTES40_PARAMETER_CACHE")?.into(),
        reqwest::Url::parse("https://srs.midnight.network/")?,
    )?;
    let policy = NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf".into(),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: noctium_runtime::profile::NAME.into(),
        max_dust: 10_000_000_000_000_000_000_000,
    };
    let endpoint = std::env::var("NOCTIUM_SEALED_NESTED_BYTES40_RPC")
        .unwrap_or_else(|_| "http://127.0.0.1:29944".into());
    let node = Node::connect(
        &endpoint,
        policy.clone(),
        Duration::from_secs(30),
        64 * 1024 * 1024,
        100_000,
    )?;
    let mut seed = [0u8; 32];
    seed[31] = 1;
    node.attach_dust_seed(&seed)?;
    let snapshot = node.sync()?;
    let ttl = snapshot.block.tblock.to_secs() + 1800;

    let source = bundle.file(artifacts::Role::Plan)?;
    let plan: Plan = serde_json::from_slice(source)?;
    ensure!(plan.entrypoint == "touch", "wrong selected entrypoint");
    let expected_data = construct_state(&plan, &constructor_arguments(&payload()))?;
    bundle.check_keys(&noctium_runtime::circuit_keys::local_parameters()?)?;
    let mut refusals = refusal::Refusals::default();
    refusals.add(
        "a payload of 39 bytes instead of 40",
        construct_state(&plan, &constructor_arguments(&payload()[..39])),
        "byte input length mismatch",
    );
    let prepared = PreparedProof::from_config(
        &bundle,
        &config(&payload()),
        &snapshot.state.parameters,
        ttl,
        &mut OsRng,
    )?;
    ensure!(
        matches!(
            PreparedProof::from_config(
                &bundle,
                &config(&payload()[..39]),
                &snapshot.state.parameters,
                ttl,
                &mut OsRng
            ),
            Err(proof::Error::InvalidPrivateInput)
        ),
        "the deployment did not refuse the payload of 39 bytes as invalid input"
    );
    let k = prepared.k();
    let parameters = cache.parameters(k).await?;
    let call = prepared
        .prove(
            &LocalProver::new(StdRng::from_entropy()),
            &parameters,
            1_048_576,
            pending(),
        )
        .await?;
    let dust = cache.dust().await?;
    let dust_parameters = cache.parameters(dust.k()).await?;
    let (_, deploy) = prepared
        .deployment_intent()
        .context("missing deployment")?
        .prove(
            CONTRACT_SEGMENT,
            zswap::prove::zkir_v4::ZkirV4ProvingProvider {
                rng: StdRng::from_entropy(),
                resolver: &dust,
                params: &dust_parameters,
            },
            &snapshot.state.parameters.cost_model.runtime_cost_model,
        )
        .await?;

    let mut receipts = Vec::new();
    use noctium_runtime::client::TransactionSource;
    for source in [
        TransactionSource::Action(&deploy),
        TransactionSource::Call(&call),
    ] {
        let funding = DevelopmentFunding::new(
            &node,
            &dust,
            &dust_parameters,
            FeePolicy {
                max_dust: policy.max_dust,
                margin_blocks: 3,
                max_spends: 8,
            },
            StdRng::from_entropy(),
        );
        let signing = ExplicitSeal::new(
            |_: &UnsealedTransaction, requested: &NetworkPolicy| *requested == policy,
            StdRng::from_entropy(),
        );
        let bound = source
            .bind(policy.clone(), &node, &funding, &signing)
            .await?;
        ensure!(
            node.submit(&bound)
                .await
                .is_ok_and(|result| result == Submission::Broadcast),
            "development transaction was not broadcast"
        );
        let deadline = Instant::now() + Duration::from_secs(90);
        let receipt = loop {
            if let Some(receipt) = node.finalized_receipt(&bound)? {
                bound.check_receipt(&receipt)?;
                break receipt;
            }
            ensure!(
                Instant::now() < deadline,
                "development transaction did not finalize"
            );
            std::thread::sleep(Duration::from_millis(500));
        };
        receipts.push(receipt);
    }

    let deployed = decoded_state(&receipts[0].contract_state)?;
    let touched = decoded_state(&receipts[1].contract_state)?;
    ensure!(
        deployed.data == expected_data,
        "constructor state differs from native construction"
    );
    let sealed_before = slot_bytes(&deployed, 0)?;
    let sealed_after = slot_bytes(&touched, 0)?;
    ensure!(
        sealed_after == sealed_before,
        "sealed record bytes changed after touch"
    );
    let StateValue::Array(slots) = touched.data.get_ref() else {
        bail!("expected touched root state array");
    };
    let Some(StateValue::Cell(neighbor)) = slots.get(1).map(|slot| &*slot) else {
        bail!("missing neighboring Cell");
    };
    let mut fields = Vec::new();
    neighbor.value_only_field_repr(&mut fields);
    ensure!(fields == [Fr::from(37u64)], "neighbor did not settle to 37");
    ensure!(
        receipts[0].contract_address == receipts[1].contract_address,
        "call used another contract address"
    );

    Ok(json!({
        "source":"tests/SealedNestedBytes40Cell.lean", "entrypoint":"touch",
        "profile":policy.profile, "genesis":policy.genesis,
        "manifestSha256":pin, "k":k, "parametersSha256":parameters.sha256(),
        "sealedSlotSha256":hex::encode(Sha256::digest(&sealed_after)),
        "constructorStateMatchedDeployment":true, "sealedSlotUnchanged":true,
        "neighbor": "37", "refused":refusals.reasons(),
        "receipts":receipts.iter().map(|receipt| json!({
            "event":receipt.event, "height":receipt.height,
            "blockHash":receipt.block_hash, "transactionId":receipt.transaction_id,
            "contractAddress":receipt.contract_address,
            "stateSha256":hex::encode(Sha256::digest(&receipt.contract_state)),
        })).collect::<Vec<_>>(),
    }))
}

#[test]
#[ignore = "requires fresh sealed nested Bytes40 bundle and funded development node"]
fn sealed_nested_bytes40_neighbor_finalizes() -> Result<()> {
    let evidence = block_on(run())?;
    println!("{}", serde_json::to_string(&evidence)?);
    Ok(())
}
