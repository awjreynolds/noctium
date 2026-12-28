//! One synthetic funded BoundedScalars operation and an independent public audit.
#![cfg(feature = "localnet")]

#[path = "common/input.rs"]
mod input;
use anyhow::{Context, Result, ensure};
use base_crypto::fab::AlignedValue;
use futures::{executor::block_on, future::pending};
use noctium_runtime::{
    CheckedCircuit, Db, Plan,
    artifacts::{self, Role, VerifiedBundle},
    check,
    client::{
        ChainAdapter, ContractEvent, FinalizedReceipt, NetworkPolicy, PublicTransactionReference,
        Submission,
    },
    create_state, field_value,
    funding::{CONTRACT_SEGMENT, FeePolicy, UnsealedTransaction},
    load_circuit,
    localnet::{DevelopmentFunding, ExplicitSeal, Node, ProofCache},
    prepare,
    proof::{LocalProver, PreparedProof, TrustedParameters},
};
use onchain_runtime::state::{
    ChargedState, ContractOperation, ContractState, EntryPointBuf, StateValue,
};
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

#[path = "common/refusal.rs"]
mod refusal;
use refusal::{refused, refused_in};

const GENESIS: &str = "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf";
const SOURCE_SHA: &str = "5777e0bfef7818517c9f83e1c65212460066b05a9adac49335118026645d6e27";
const PROFILE_SHA: &str = "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871";
const COMPILER_MANIFEST_SHA: &str =
    "5a392ff56b83ecb396d2294d1b8f59d8bd734cb9c1819c2269524412c53d4e5a";
const ZKIR_SHA: &str = "8aeb08d81940acc480c24f1fc0bb7a091217b4f4c93fdcf15852016a8005093f";
const IMPACT_SHA: &str = "cb80e401350591ef169db405d57ddd848485d226bb59b2d98d2066132638f53f";
const SRS_SHA: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
const VK_SHA: &str = "d7fb711d2985bbdcffd7159e8a73c185c81a6bccba7520f72018e67782834978";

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
        spec_version: 3_000_000,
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
    for n in [0u16, 510] {
        if **value == AlignedValue::from(n) {
            return Ok(n.into());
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
    serde_json::to_vec(&json!({"state":{},"inputs":inputs(510)})).unwrap()
}

#[test]
#[ignore = "needs the ledger output of examples/BoundedScalars.lean"]
fn total_is_read_only_at_the_width_that_the_plan_declares() -> Result<()> {
    let directory = input::input_path(
        "NOCTIUM_BOUNDED_SCALARS_REPLAY_DIR",
        "the ledger output of examples/BoundedScalars.lean",
    );
    let plan: Plan = serde_json::from_slice(&fs::read(
        directory.join("BoundedScalars.apply.impact.json"),
    )?)?;
    let holding = |data| ContractState::<Db> {
        data,
        ..Default::default()
    };
    let zero = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))]))?;
    let called = prepare(
        &plan,
        &inputs(510),
        &zero,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    ensure!(total(&holding(zero))? == 0, "initial total");
    ensure!(
        total(&holding(called.after.state.clone()))? == 510,
        "total after the call"
    );
    for n in [0u64, 510] {
        let field = StateValue::Array(vec![StateValue::from(field_value(Fr::from(n)))].into());
        let refusal = total(&holding(ChargedState::new(field))).unwrap_err();
        assert_eq!(refusal.to_string(), "unexpected total");
    }
    Ok(())
}
struct Material {
    bundle: VerifiedBundle,
    plan: Plan,
    circuit: CheckedCircuit,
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
    let circuit = load_circuit(circuit_bytes)?;
    ensure!(circuit.k() == 9, "wrong row power");
    let srs = fs::read(root.join("params/bls_midnight_2p9"))?;
    let parameters = TrustedParameters::from_bytes(&srs, 9, SRS_SHA)?;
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
async fn finalize<'a>(
    node: &Node,
    intent: impl Into<noctium_runtime::client::TransactionSource<'a>>,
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
    let bound = intent
        .into()
        .bind(policy.clone(), node, &funding, &signer)
        .await?;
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
            &node.sync()?.state.parameters,
            coin_structure::contract::ContractAddress::default(),
        )?;
        refused_in(
            "an expected sum of 509",
            bad.preimage.check(material.circuit.as_ir()),
            "Failed direct assertion",
        );
        let good = prepare(
            &material.plan,
            &inputs(510),
            &zero,
            &node.sync()?.state.parameters,
            coin_structure::contract::ContractAddress::default(),
        )?;
        ensure!(
            check(&good, &material.circuit).is_ok(),
            "510 native check failed"
        );
        material
            .bundle
            .check_keys(&noctium_runtime::circuit_keys::local_parameters()?)?;
        let prepared = PreparedProof::from_config(
            &material.bundle,
            &config(),
            &node.sync()?.state.parameters,
            ttl,
            &mut OsRng,
        )?;
        ensure!(prepared.k() == 9, "wrong prepared relation");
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
                zswap::prove::zkir_v4::ZkirV4ProvingProvider {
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
        let second = finalize(&node, &call, &dust, &dust_params).await?;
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
            "compilerDigest":material.bundle.manifest().compiler.source_digest.as_str(),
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
            && expected["compilerDigest"]
                == material.bundle.manifest().compiler.source_digest.as_str()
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
    for (field, reason) in [
        ("genesis", "expected identity mismatch"),
        ("profile", "expected identity mismatch"),
        ("manifestSha256", "expected identity mismatch"),
        ("verifierKeySha256", "expected identity mismatch"),
        ("inclusionHash", "operation inclusion identity"),
        ("stateSha256", "poststate digest"),
    ] {
        let mut bad = expected.clone();
        bad[field] = json!("00".repeat(32));
        refused_in(field, audit(&node, &material, &public, &bad), reason);
    }
    let mut bad = public.clone();
    bad["call"]["receipt"]["blockHash"] = json!("00".repeat(32));
    refused(
        audit(&node, &material, &bad, &expected),
        "stored receipt differs from canonical inclusion",
    );
    let mut bad = public.clone();
    let deployment: FinalizedReceipt =
        serde_json::from_value(bad["deployment"]["receipt"].clone())?;
    let mut state = decoded(&deployment.contract_state)?;
    state.operations = ContractState::<Db>::default().operations;
    let mut bytes = Vec::new();
    tagged_serialize(&state, &mut bytes)?;
    bad["deployment"]["receipt"]["contractState"] = json!(bytes);
    refused_in(
        "a deployment without its apply operation",
        audit(&node, &material, &bad, &expected),
        "noctium_client_Receipt",
    );
    let mut bad = public.clone();
    bad["call"]["receipt"]["contractState"] = json!([0]);
    refused_in(
        "an altered poststate",
        audit(&node, &material, &bad, &expected),
        "noctium_localnet_receipt_PrimaryState",
    );
    println!("NOCTIUM_BOUNDED_AUDIT=passed");
    Ok(())
}
