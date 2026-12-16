//! One synthetic funded BoundedScalars operation and an independent public audit.
#![cfg(all(feature = "localnet", feature = "zkir-321"))]

use anyhow::{Context, Result, ensure};
use futures::{executor::block_on, future::pending};
use noctium_runtime::{
    Db, Plan,
    artifacts::{self, Role, VerifiedBundle},
    check,
    client::{
        BoundTransaction, ChainAdapter, ContractEvent, FinalizedReceipt, NetworkPolicy,
        PublicTransactionReference, Submission,
    },
    create_state, field_value,
    funding::{CONTRACT_SEGMENT, FeePolicy, UnsealedTransaction},
    localnet::{DevelopmentFunding, ExplicitSeal, Node, ProofCache},
    prepare,
    proof::{LocalProver, PreparedProof, TrustedParameters},
    zkir::IrSource,
};
use onchain_runtime::state::{ContractOperation, ContractState, EntryPointBuf, StateValue};
use rand::{
    SeedableRng,
    rngs::{OsRng, StdRng},
};
use serde_json::{Value as Json, json};
use serialize::{tagged_deserialize, tagged_serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env, fs,
    path::Path,
    time::{Duration, Instant},
};
use transient_crypto::{
    curve::Fr,
    proofs::{VerifierKey, Zkir},
};

const GENESIS: &str = "823383ec0302be8417cfcbcc62f21df08f4047bca37aaea89e3f54b550ebae1d";
const SOURCE_SHA: &str = "e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e";
const PROFILE_SHA: &str = "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093";
const COMPILER_MANIFEST_SHA: &str =
    "3f33edf973b476d9cca7a8913b9aa41da24e7d9b8a085e501aca426471dde208";
const ZKIR_SHA: &str = "42295d09dfeaf9420f607ea848875522a867dd6f34ce5e7c97c35b393b3c1364";
const IMPACT_SHA: &str = "e1d29e220ab016de0df7366381ae4c634a4fdad193e34a1387ff8d3d328d1f2c";
const SRS_SHA: &str = "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d";
const VK_SHA: &str = "d8f9d926a3fd6b9edf6dcf59978727b9ea2b39d494f59e060840ce3fd9af4326";

fn sha(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}
fn setting(name: &str) -> Result<String> {
    Ok(env::var(name).with_context(|| name.to_string())?)
}
fn policy() -> NetworkPolicy {
    NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: GENESIS.into(),
        spec_version: 2_001_100,
        transaction_version: 4,
        profile: noctium_runtime::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    }
}
fn node() -> Result<Node> {
    Ok(Node::connect(
        &setting("NOCTIUM_BOUNDED_NODE")?,
        policy(),
        Duration::from_secs(30),
        64 * 1024 * 1024,
        100_000,
    )?)
}
fn decoded(bytes: &[u8]) -> Result<ContractState<Db>> {
    let mut input = bytes;
    let state = tagged_deserialize(&mut input)?;
    ensure!(input.is_empty(), "trailing state bytes");
    Ok(state)
}
fn total(state: &ContractState<Db>) -> Result<u64> {
    let StateValue::Array(cells) = state.data.get_ref() else {
        anyhow::bail!("state array");
    };
    let StateValue::Cell(value) = cells.get(0).context("total state slot")? else {
        anyhow::bail!("total cell");
    };
    for n in [0u64, 510] {
        if **value == field_value(Fr::from(n)) {
            return Ok(n);
        }
    }
    anyhow::bail!("unexpected total")
}
fn inputs(expected: u64) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("expected".into(), json!(expected.to_string())),
        ("left".into(), json!("255")),
        ("right".into(), json!("255")),
    ])
}
fn config() -> Vec<u8> {
    serde_json::to_vec(&json!({"state":{"total":"0"},"inputs":inputs(510)})).unwrap()
}
struct Material {
    bundle: VerifiedBundle,
    plan: Plan,
    circuit: IrSource,
    parameters: TrustedParameters,
}
fn material(root: &Path) -> Result<Material> {
    let bundle = artifacts::verify(
        &root.join("bundle"),
        Some(&setting("NOCTIUM_BOUNDED_BUNDLE_SHA")?),
    )?;
    let plan_bytes = bundle.file(Role::Plan)?;
    let circuit_bytes = bundle.file(Role::Circuit)?;
    ensure!(
        sha(plan_bytes) == IMPACT_SHA && sha(circuit_bytes) == ZKIR_SHA,
        "relation pins"
    );
    let plan: Plan = serde_json::from_slice(plan_bytes)?;
    ensure!(plan.entrypoint == "apply", "wrong operation");
    let circuit = IrSource::load(circuit_bytes)?;
    ensure!(circuit.k() == 7, "wrong row power");
    let srs = fs::read(root.join("params/bls_midnight_2p7"))?;
    let parameters = TrustedParameters::from_bytes(&srs, 7, SRS_SHA)?;
    ensure!(
        bundle.manifest().profile == policy().profile,
        "profile identity"
    );
    ensure!(
        sha(bundle.source("examples/BoundedScalars.lean")?) == SOURCE_SHA,
        "source identity"
    );
    ensure!(
        sha(bundle.file(Role::Profile)?) == PROFILE_SHA,
        "profile bytes"
    );
    ensure!(
        sha(bundle.file(Role::Metadata)?) == COMPILER_MANIFEST_SHA,
        "compiler manifest"
    );
    Ok(Material {
        bundle,
        plan,
        circuit,
        parameters,
    })
}
async fn verifier(material: &Material) -> Result<VerifierKey> {
    let (_, regenerated) = material.circuit.keygen(&material.parameters).await?;
    let mut bytes = Vec::new();
    tagged_serialize(&regenerated, &mut bytes)?;
    ensure!(
        sha(&bytes) == VK_SHA && bytes == material.bundle.file(Role::VerifierKey)?,
        "verifier key identity"
    );
    Ok(regenerated)
}
struct Finalized {
    transaction: String,
    after_height: u64,
    receipt: FinalizedReceipt,
}
impl Finalized {
    fn public(&self) -> Json {
        json!({"transaction":self.transaction,"afterHeight":self.after_height,"receipt":self.receipt})
    }
}
async fn finalize(
    node: &Node,
    intent: &noctium_runtime::proof::ProvedNativeIntent,
    dust: &noctium_runtime::funding::DustMaterial,
    params: &TrustedParameters,
) -> Result<Finalized> {
    let policy = policy();
    let funding = DevelopmentFunding::new(
        node,
        dust,
        params,
        FeePolicy {
            max_dust: policy.max_dust,
            margin_blocks: 3,
            max_spends: 8,
        },
        StdRng::from_entropy(),
    );
    let signer = ExplicitSeal::new(
        |_: &UnsealedTransaction, p: &NetworkPolicy| p == &policy,
        StdRng::from_entropy(),
    );
    let bound = BoundTransaction::prepare(intent, policy.clone(), node, &funding, &signer).await?;
    ensure!(
        node.submit(&bound)
            .await
            .is_ok_and(|result| result == Submission::Broadcast),
        "submission not broadcast"
    );
    let deadline = Instant::now() + Duration::from_secs(120);
    loop {
        if let Some(receipt) = node.finalized_receipt(&bound)? {
            bound.check_receipt(&receipt)?;
            return Ok(Finalized {
                transaction: hex::encode(bound.bytes()),
                after_height: bound.after_height(),
                receipt,
            });
        }
        ensure!(Instant::now() < deadline, "finality timeout");
        std::thread::sleep(Duration::from_millis(500));
    }
}

#[test]
#[ignore = "requires pinned bundle and disposable funded development node"]
fn bounded_scalars_funded_finality() -> Result<()> {
    block_on(async {
        let root = setting("NOCTIUM_BOUNDED_ROOT")?;
        let material = material(Path::new(&root))?;
        let key = verifier(&material).await?;
        let node = node()?;
        let mut seed = [0u8; 32];
        seed[31] = 1;
        node.attach_dust_seed(&seed)?;
        let cache = ProofCache::new(
            Path::new(&root).join("params"),
            "https://srs.midnight.network/".parse()?,
        )?;
        let dust = cache.dust().await.context("load DUST material")?;
        let dust_params = cache
            .parameters(dust.k())
            .await
            .context("load DUST parameters")?;
        let ttl = node.sync()?.block.tblock.to_secs() + 1800;
        let zero = create_state(
            &material.plan,
            &BTreeMap::from([("total".into(), json!("0"))]),
        )?;
        let bad = prepare(
            &material.plan,
            &inputs(509),
            &zero,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        ensure!(
            check(&bad, &material.circuit).is_err(),
            "509 native check accepted"
        );
        let good = prepare(
            &material.plan,
            &inputs(510),
            &zero,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        ensure!(
            check(&good, &material.circuit).is_ok(),
            "510 native check failed"
        );
        let prepared = PreparedProof::from_config(&material.bundle, &config(), ttl, &mut OsRng)?;
        ensure!(prepared.k() == 7, "wrong prepared relation");
        let call = prepared
            .prove(
                &LocalProver::new(StdRng::from_entropy()),
                &material.parameters,
                1_048_576,
                pending(),
            )
            .await?;
        let (_, deploy) = prepared
            .deployment_intent()
            .context("missing deployment")?
            .prove(
                CONTRACT_SEGMENT,
                builtin_zkir::LocalProvingProvider {
                    rng: StdRng::from_entropy(),
                    resolver: &dust,
                    params: &dust_params,
                },
                &node.sync()?.state.parameters.cost_model.runtime_cost_model,
            )
            .await?;
        let first = finalize(&node, &deploy, &dust, &dust_params).await?;
        let before = decoded(&first.receipt.contract_state)?;
        ensure!(
            first.receipt.event == ContractEvent::Deploy && total(&before)? == 0,
            "initial zero state"
        );
        let expected_ops = ContractState::<Db>::default().operations.insert(
            EntryPointBuf(b"apply".to_vec()),
            ContractOperation::new(Some(key), None),
        );
        ensure!(before.operations == expected_ops, "deployment key slot");
        ensure!(
            node.finalized_contract_state(&first.receipt.contract_address)?
                .bytes
                == first.receipt.contract_state,
            "state changed before call"
        );
        let second = finalize(&node, call.native(), &dust, &dust_params).await?;
        let after = decoded(&second.receipt.contract_state)?;
        ensure!(
            second.receipt.event == ContractEvent::Call
                && total(&after)? == 510
                && after.operations == expected_ops
                && first.receipt.contract_address == second.receipt.contract_address,
            "finalized 510 operation"
        );
        let public = json!({"schemaVersion":1,"deployment":first.public(),"call":second.public()});
        fs::write(
            setting("NOCTIUM_BOUNDED_PUBLIC")?,
            serde_json::to_vec_pretty(&public)?,
        )?;
        println!(
            "NOCTIUM_BOUNDED_FINALITY={}",
            json!({
            "genesis":GENESIS,"profile":policy().profile,"manifestSha256":
                material.bundle.authenticated_manifest_sha256(),
            "compilerRevision":material.bundle.manifest().compiler.source_revision.as_str(),
            "sourceSha256":SOURCE_SHA,"compilerManifestSha256":COMPILER_MANIFEST_SHA,
            "zkirSha256":ZKIR_SHA,"impactSha256":IMPACT_SHA,"srsSha256":SRS_SHA,
            "verifierKeySha256":VK_SHA,"address":second.receipt.contract_address,
            "inclusionHash":second.receipt.block_hash,"inclusionHeight":second.receipt.height,
            "transactionId":second.receipt.transaction_id,"intentId":second.receipt.intent_id,
            "stateSha256":sha(&second.receipt.contract_state),"initialTotal":0,"finalTotal":510,
            "rejectedExpected":509,"rejectedBeforeSubmission":true})
        );
        Ok(())
    })
}

fn audit_reference(node: &Node, public: &Json) -> Result<FinalizedReceipt> {
    let stored: FinalizedReceipt = serde_json::from_value(public["receipt"].clone())?;
    let transaction = hex::decode(public["transaction"].as_str().context("transaction")?)?;
    let reference = PublicTransactionReference::from_bytes(
        policy(),
        &transaction,
        public["afterHeight"].as_u64().context("height")?,
        &stored.contract_state,
    )?;
    ensure!(
        reference.transaction_id() == stored.transaction_id,
        "transaction ID"
    );
    let live = node
        .observe_public_reference(&reference)?
        .context("not finalized")?;
    let mut a = serde_json::to_value(&stored)?;
    let mut b = serde_json::to_value(&live)?;
    for value in [&mut a, &mut b] {
        value
            .as_object_mut()
            .context("receipt object")?
            .remove("finalizedHash");
        value
            .as_object_mut()
            .context("receipt object")?
            .remove("finalizedHeight");
    }
    ensure!(a == b, "stored receipt differs from canonical inclusion");
    Ok(live)
}
fn audit(node: &Node, material: &Material, public: &Json, expected: &Json) -> Result<()> {
    ensure!(
        public["schemaVersion"] == 1
            && expected["genesis"] == GENESIS
            && expected["profile"] == policy().profile
            && expected["manifestSha256"].as_str()
                == material.bundle.authenticated_manifest_sha256()
            && expected["compilerRevision"]
                == material.bundle.manifest().compiler.source_revision.as_str()
            && expected["sourceSha256"] == SOURCE_SHA
            && expected["compilerManifestSha256"] == COMPILER_MANIFEST_SHA
            && expected["zkirSha256"] == ZKIR_SHA
            && expected["impactSha256"] == IMPACT_SHA
            && expected["srsSha256"] == SRS_SHA
            && expected["verifierKeySha256"] == VK_SHA,
        "expected identity mismatch"
    );
    let key = block_on(verifier(material))?;
    let deploy = audit_reference(node, &public["deployment"])?;
    let call = audit_reference(node, &public["call"])?;
    ensure!(
        deploy.event == ContractEvent::Deploy
            && call.event == ContractEvent::Call
            && deploy.contract_address == call.contract_address
            && call.contract_address == expected["address"]
            && call.block_hash == expected["inclusionHash"]
            && call.height == expected["inclusionHeight"]
            && call.transaction_id == expected["transactionId"]
            && call.intent_id == expected["intentId"],
        "operation inclusion identity"
    );
    let ops = ContractState::<Db>::default().operations.insert(
        EntryPointBuf(b"apply".to_vec()),
        ContractOperation::new(Some(key), None),
    );
    let before = decoded(&deploy.contract_state)?;
    let after = decoded(&call.contract_state)?;
    ensure!(
        before.operations == ops
            && after.operations == ops
            && total(&before)? == 0
            && total(&after)? == 510,
        "installed slot or tagged state"
    );
    ensure!(
        sha(&call.contract_state) == expected["stateSha256"],
        "poststate digest"
    );
    ensure!(
        node.finalized_contract_state(&call.contract_address)?.bytes == call.contract_state,
        "canonical poststate"
    );
    Ok(())
}
#[test]
#[ignore = "requires public-only evidence and live disposable node"]
fn independently_audit_bounded_scalars_finality() -> Result<()> {
    let root = setting("NOCTIUM_BOUNDED_ROOT")?;
    let material = material(Path::new(&root))?;
    let node = node()?;
    let public: Json = serde_json::from_slice(&fs::read(setting("NOCTIUM_BOUNDED_PUBLIC")?)?)?;
    let expected: Json = serde_json::from_slice(&fs::read(setting("NOCTIUM_BOUNDED_EXPECTED")?)?)?;
    audit(&node, &material, &public, &expected)?;
    for field in [
        "genesis",
        "profile",
        "manifestSha256",
        "verifierKeySha256",
        "inclusionHash",
        "stateSha256",
    ] {
        let mut bad = expected.clone();
        bad[field] = json!("00".repeat(32));
        ensure!(
            audit(&node, &material, &public, &bad).is_err(),
            "altered {field} accepted"
        );
    }
    let mut bad = public.clone();
    bad["call"]["receipt"]["blockHash"] = json!("00".repeat(32));
    ensure!(
        audit(&node, &material, &bad, &expected).is_err(),
        "altered inclusion accepted"
    );
    let mut bad = public.clone();
    let deployment: FinalizedReceipt =
        serde_json::from_value(bad["deployment"]["receipt"].clone())?;
    let mut state = decoded(&deployment.contract_state)?;
    state.operations = ContractState::<Db>::default().operations;
    let mut bytes = Vec::new();
    tagged_serialize(&state, &mut bytes)?;
    bad["deployment"]["receipt"]["contractState"] = json!(bytes);
    ensure!(
        audit(&node, &material, &bad, &expected).is_err(),
        "altered apply slot accepted"
    );
    let mut bad = public.clone();
    bad["call"]["receipt"]["contractState"] = json!([0]);
    ensure!(
        audit(&node, &material, &bad, &expected).is_err(),
        "altered poststate accepted"
    );
    println!("NOCTIUM_BOUNDED_AUDIT=passed");
    Ok(())
}
