use super::*;
use crate::{
    Plan,
    artifacts::{self, ContractBundleSet, Role},
    client::ContractEvent,
    deployment_audit::encode,
    proof::WitnessContractTarget,
};
use anyhow::{Context, ensure};
use futures::executor::block_on;
use onchain_runtime::state::{ContractState, EntryPointBuf};
use rand::{SeedableRng, rngs::StdRng};
use serde::Deserialize;
use serde_json::json;
use std::{
    env, fs,
    io::Write,
    path::{Path, PathBuf},
};

const ENDPOINT: &str = "http://127.0.0.1:39944";
const WITNESS_SOURCE: &str = "contracts/WitnessSource.lean";

struct Operation {
    name: &'static str,
    contract: &'static str,
    entrypoint: &'static str,
}

const WITNESS: Operation = Operation {
    name: "TypedWitness.PairWitness.claim",
    contract: "TypedWitness.PairWitness",
    entrypoint: "claim",
};
const ARGUMENTS: Operation = Operation {
    name: "TypedWitness.PairCallArguments.claim",
    contract: "TypedWitness.PairCallArguments",
    entrypoint: "claim",
};
const CALLER: Operation = Operation {
    name: "TypedWitness.PairCaller.forward",
    contract: "TypedWitness.PairCaller",
    entrypoint: "forward",
};

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct BundlePin {
    bundle: PathBuf,
    manifest_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DeploymentConfig {
    #[serde(rename = "TypedWitness.PairWitness.claim")]
    witness: BundlePin,
    #[serde(rename = "TypedWitness.PairCallArguments.claim")]
    arguments: BundlePin,
    #[serde(rename = "TypedWitness.PairCaller.forward")]
    caller: BundlePin,
}

struct BoundBundle {
    bundles: ContractBundleSet,
    plan: Plan,
    evidence: Json,
}

impl BoundBundle {
    fn open(pin: &BundlePin, operation: &Operation) -> anyhow::Result<Self> {
        ensure!(pin.bundle.is_absolute(), "expected an absolute bundle path");
        let bundle = artifacts::verify(&pin.bundle, Some(&pin.manifest_sha256))?;
        ensure!(
            bundle.manifest().profile == crate::profile::NAME,
            "wrong bundle profile"
        );
        let imported_sha = artifacts::digest(bundle.source(WITNESS_SOURCE)?);
        ensure!(
            imported_sha == artifacts::digest(include_bytes!("../../../contracts/WitnessSource.lean")),
            "bundle was compiled from a different WitnessSource fixture"
        );
        let source_sha = if operation.name == PRIVATE_CALLER.name {
            let bytes = bundle.source("tests/PairPrivateCaller.lean")?;
            ensure!(
                bytes == include_bytes!("../../../tests/PairPrivateCaller.lean"),
                "private caller fixture differs from the compiled source"
            );
            artifacts::digest(bytes)
        } else {
            imported_sha
        };
        let plan_bytes = bundle.file(Role::Plan)?;
        let plan: Plan = serde_json::from_slice(plan_bytes)?;
        let evidence = json!({
            "operation": operation.name,
            "contractName": operation.contract,
            "entrypoint": operation.entrypoint,
            "manifestSha256": pin.manifest_sha256,
            "compilerManifestSha256": artifacts::digest(bundle.file(Role::Metadata)?),
            "sourceSha256": source_sha,
            "circuitSha256": artifacts::digest(bundle.file(Role::Circuit)?),
            "planSha256": artifacts::digest(plan_bytes),
            "verifierKeySha256": artifacts::digest(bundle.file(Role::VerifierKey)?),
        });
        let bundles = ContractBundleSet::new(vec![bundle])?;
        ensure!(
            bundles.contract_name() == operation.contract
                && plan.entrypoint == operation.entrypoint
                && bundles.len() == 1
                && bundles.operation(operation.entrypoint).is_some(),
            "crossed deployment bundle operation"
        );
        Ok(Self {
            bundles,
            plan,
            evidence,
        })
    }
}

fn verified_bundles(config: &DeploymentConfig) -> anyhow::Result<[BoundBundle; 3]> {
    let witness = BoundBundle::open(&config.witness, &WITNESS)?;
    let arguments = BoundBundle::open(&config.arguments, &ARGUMENTS)?;
    let caller = BoundBundle::open(&config.caller, &CALLER)?;
    ensure!(
        witness.evidence["compilerManifestSha256"] == arguments.evidence["compilerManifestSha256"]
            && arguments.evidence["compilerManifestSha256"]
                == caller.evidence["compilerManifestSha256"],
        "crossed compiler manifests"
    );
    Ok([witness, arguments, caller])
}

#[test]
#[ignore = "requires the three authenticated WitnessSource bundles, without a node"]
fn sdk_pair_deployment_bundle_preflight() -> anyhow::Result<()> {
    let path = env::var("NOCTIUM_SDK_PAIR_DEPLOY_CONFIG")?;
    let config: DeploymentConfig = serde_json::from_slice(&fs::read(path)?)?;
    verified_bundles(&config)?;
    for (pin, operation) in [(&config.witness, &ARGUMENTS), (&config.arguments, &CALLER)] {
        crate::refusal::refused_in(
            operation.name,
            BoundBundle::open(pin, operation),
            "crossed deployment bundle operation",
        );
    }
    let crossed_pin = BundlePin {
        bundle: config.witness.bundle,
        manifest_sha256: config.arguments.manifest_sha256,
    };
    crate::refusal::refused(
        BoundBundle::open(&crossed_pin, &WITNESS),
        "manifest differs from trusted external digest",
    );
    Ok(())
}

fn require_loopback(endpoint: &str) -> anyhow::Result<()> {
    ensure!(
        endpoint == ENDPOINT,
        "expected the disposable development endpoint"
    );
    Ok(())
}

fn canonical_address(text: &str) -> anyhow::Result<[u8; 32]> {
    ensure!(
        text.len() == 64
            && text
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)),
        "expected a canonical 32-byte hex identity"
    );
    let mut address = [0; 32];
    hex::decode_to_slice(text, &mut address)?;
    Ok(address)
}

fn check_receipt(receipt: &FinalizedReceipt, policy: &NetworkPolicy) -> anyhow::Result<()> {
    policy.check(&receipt.chain)?;
    ensure!(
        receipt.event == ContractEvent::Deploy && receipt.secondary_states.is_empty(),
        "wrong finalized deployment event"
    );
    ensure!(
        receipt.height > 0
            && receipt.height <= receipt.finalized_height
            && ((receipt.height == receipt.finalized_height)
                == (receipt.block_hash == receipt.finalized_hash)),
        "wrong finalized deployment heights"
    );
    for id in [
        &receipt.block_hash,
        &receipt.finalized_hash,
        &receipt.transaction_id,
        &receipt.intent_id,
        &receipt.extrinsic_hash,
        &receipt.contract_address,
    ] {
        canonical_address(id)?;
    }
    Ok(())
}

fn check_deployment_order(receipts: &[&FinalizedReceipt; 3]) -> anyhow::Result<()> {
    for (index, receipt) in receipts.iter().enumerate() {
        for earlier in &receipts[..index] {
            ensure!(
                earlier.finalized_height < receipt.height
                    && earlier.contract_address != receipt.contract_address
                    && earlier.transaction_id != receipt.transaction_id
                    && earlier.intent_id != receipt.intent_id
                    && earlier.extrinsic_hash != receipt.extrinsic_hash,
                "crossed or repeated pair deployment receipt"
            );
        }
    }
    Ok(())
}

// Compare the finalized aligned value directly with the public deployment
// request. This check is independent of the plan-driven state constructor.
fn check_initial_cell(state: &ContractState<Db>, summary: &Json) -> anyhow::Result<()> {
    use base_crypto::{fab::AlignedValue, hash::HashOutput};
    use onchain_runtime::state::StateValue;

    let StateValue::Array(slots) = state.data.get_ref() else {
        anyhow::bail!("expected pair ledger array");
    };
    ensure!(slots.len() == 1, "expected one pair ledger slot");
    let Some(StateValue::Cell(cell)) = slots.get(0) else {
        anyhow::bail!("expected pair ledger cell");
    };
    let expected = if summary == &json!({"total": "0"}) {
        AlignedValue::from(0u8)
    } else {
        let route = summary["route"]
            .as_str()
            .context("missing caller address")?;
        ensure!(
            summary == &json!({"route":route}),
            "unexpected caller state"
        );
        AlignedValue::from(HashOutput(canonical_address(route)?))
    };
    ensure!(**cell == expected, "wrong aligned initial ledger value");
    Ok(())
}

fn check_cells(
    state: &ContractState<Db>,
    plan: &Plan,
    expected: &BTreeMap<String, Json>,
) -> anyhow::Result<()> {
    let data = crate::create_state(plan, expected)?;
    ensure!(
        state.data.get_ref() == data.get_ref(),
        "wrong finalized pair state cells"
    );
    Ok(())
}

fn check_verifier_bytes(installed: &[u8], expected: &[u8]) -> anyhow::Result<String> {
    ensure!(
        installed == expected,
        "installed V4 verifier differs from authenticated bundle"
    );
    Ok(artifacts::digest(installed))
}

fn check_installed_operation(
    state: &ContractState<Db>,
    entrypoint: &str,
    expected: &[u8],
) -> anyhow::Result<String> {
    ensure!(
        state.operations.size() == 1,
        "unexpected finalized operation map"
    );
    let operation = state
        .operations
        .get(&EntryPointBuf(entrypoint.as_bytes().to_vec()))
        .context("expected entrypoint missing from finalized state")?;
    ensure!(
        operation.v2_vk().is_none() && operation.ir.is_none(),
        "unexpected legacy verifier or IR"
    );
    let verifier = operation
        .v4_vk()
        .context("expected installed V4 verifier")?;
    check_verifier_bytes(&encode(verifier)?, expected)
}

fn caller_state(address: &str) -> anyhow::Result<BTreeMap<String, Json>> {
    Ok(BTreeMap::from([(
        "route".into(),
        json!({"kind":"bytes", "values":canonical_address(address)?}),
    )]))
}

async fn deploy(
    funded: &FundedLedgerTest,
    bundle: BoundBundle,
    operation: &Operation,
    constructor_arguments: &BTreeMap<String, Json>,
    expected_state: &BTreeMap<String, Json>,
    summary: Json,
) -> anyhow::Result<(FinalizedReceipt, Json)> {
    let BoundBundle {
        bundles,
        plan,
        mut evidence,
    } = bundle;
    let expected_verifier = bundles
        .operation(operation.entrypoint)
        .context("missing authenticated entrypoint")?
        .file(Role::VerifierKey)?
        .to_vec();
    let config = serde_json::to_vec(&json!({"state": constructor_arguments}))?;
    let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
    let target = WitnessContractTarget::from_state_config(
        bundles,
        &config,
        ttl,
        &mut StdRng::from_entropy(),
    )?;
    let (_, receipt) = funded.deploy(&target, operation.entrypoint).await?;
    check_receipt(&receipt, &funded.node.policy)?;
    ensure!(
        funded
            .node
            .finalized_contract_state(&receipt.contract_address)?
            .bytes
            == receipt.contract_state,
        "finalized head differs from the deployment receipt"
    );
    let actual: ContractState<Db> = native_decode(&receipt.contract_state)?;
    ensure!(
        encode(&actual)? == receipt.contract_state,
        "noncanonical finalized state bytes"
    );
    check_cells(&actual, &plan, expected_state)?;
    check_initial_cell(&actual, &summary)?;
    evidence["installedVerifierSha256"] = json!(check_installed_operation(
        &actual,
        operation.entrypoint,
        &expected_verifier
    )?);
    evidence["state"] = summary;
    evidence["receipt"] = json!({
        "height": receipt.height.to_string(),
        "blockHash": receipt.block_hash,
        "finalizedHeight": receipt.finalized_height.to_string(),
        "finalizedHash": receipt.finalized_hash,
        "transactionId": receipt.transaction_id,
        "intentId": receipt.intent_id,
        "contractAddress": receipt.contract_address,
        "event": receipt.event,
        "extrinsicHash": receipt.extrinsic_hash,
        "extrinsicIndex": receipt.extrinsic_index,
        "contractStateBytes": receipt.contract_state.len(),
        "contractStateSha256": artifacts::digest(&receipt.contract_state),
    });
    Ok((receipt, evidence))
}

#[test]
#[ignore = "finalizes three deployments on an explicitly supplied disposable development ledger"]
fn sdk_pair_deployed_identity() -> anyhow::Result<()> {
    block_on(async {
        let setting = |name| env::var(name).with_context(|| format!("missing {name}"));
        let endpoint = setting("NOCTIUM_SDK_PAIR_DEPLOY_NODE")?;
        require_loopback(&endpoint)?;
        let config: DeploymentConfig =
            serde_json::from_slice(&fs::read(setting("NOCTIUM_SDK_PAIR_DEPLOY_CONFIG")?)?)?;
        let evidence = setting("NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE")?;
        ensure!(
            !Path::new(&evidence).exists(),
            "deployment evidence path already exists"
        );
        let [witness, arguments, caller] = verified_bundles(&config)?;
        let cache = ProofCache::new(
            setting("NOCTIUM_SDK_PAIR_DEPLOY_CACHE")?.into(),
            endpoint.parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let (code, metadata) = funded.node.runtime_fingerprint();
        funded.node.check_development_runtime()?;
        let zero = BTreeMap::from([("total".into(), json!("0"))]);
        let empty = BTreeMap::new();
        let (witness, first) =
            deploy(&funded, witness, &WITNESS, &empty, &zero, json!(zero)).await?;
        let (arguments, second) =
            deploy(&funded, arguments, &ARGUMENTS, &empty, &zero, json!(zero)).await?;
        let route = caller_state(&arguments.contract_address)?;
        let (caller, third) = deploy(
            &funded,
            caller,
            &CALLER,
            &route,
            &route,
            json!({"route": arguments.contract_address}),
        )
        .await?;
        check_deployment_order(&[&witness, &arguments, &caller])?;
        let report = json!({
            "schemaVersion": 1,
            "profile": funded.node.policy.profile,
            "genesis": funded.node.policy.genesis,
            "networkId": funded.node.policy.network_id,
            "runtimeCodeFingerprint": code,
            "runtimeMetadataFingerprint": metadata,
            "releaseCredit": false,
            "deployments": [first, second, third],
        });
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(evidence)?;
        file.write_all(&serde_json::to_vec_pretty(&report)?)?;
        file.write_all(b"\n")?;
        Ok(())
    })
}

fn fixture_policy() -> NetworkPolicy {
    NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
        max_dust: 1,
    }
}

fn fixture_receipt(tag: u8) -> FinalizedReceipt {
    let policy = fixture_policy();
    FinalizedReceipt {
        chain: crate::client::ChainIdentity {
            network_id: policy.network_id,
            genesis: policy.genesis,
            spec_version: policy.spec_version,
            transaction_version: policy.transaction_version,
            profile: policy.profile,
        },
        block_hash: hex::encode([tag; 32]),
        height: u64::from(tag),
        finalized_hash: hex::encode([tag; 32]),
        finalized_height: u64::from(tag),
        extrinsic_hash: hex::encode([tag + 1; 32]),
        extrinsic_index: 0,
        transaction_id: hex::encode([tag + 2; 32]),
        intent_id: hex::encode([tag + 3; 32]),
        contract_address: hex::encode([tag + 4; 32]),
        event: ContractEvent::Deploy,
        contract_state: Vec::new(),
        secondary_states: BTreeMap::new(),
    }
}

#[test]
fn verify_pair_finalized_receipts_reject_wrong_network_and_crossed_order() -> anyhow::Result<()> {
    let [first, second, third] = [fixture_receipt(7), fixture_receipt(14), fixture_receipt(21)];
    check_receipt(&first, &fixture_policy())?;
    check_deployment_order(&[&first, &second, &third])?;
    let mut crossed = second.clone();
    crossed.contract_address.clone_from(&first.contract_address);
    refused(
        check_deployment_order(&[&first, &crossed, &third]),
        "crossed or repeated pair deployment receipt",
    );
    refused(
        check_deployment_order(&[&second, &first, &third]),
        "crossed or repeated pair deployment receipt",
    );
    crossed = first.clone();
    crossed.chain.genesis = hex::encode([9; 32]);
    refused(
        check_receipt(&crossed, &fixture_policy()),
        "noctium_client_Network",
    );
    crossed = first.clone();
    crossed.event = ContractEvent::Call;
    refused(
        check_receipt(&crossed, &fixture_policy()),
        "wrong finalized deployment event",
    );
    crossed = first.clone();
    crossed.finalized_height += 1;
    refused(
        check_receipt(&crossed, &fixture_policy()),
        "wrong finalized deployment heights",
    );
    refused(
        require_loopback("http://127.0.0.1:39944/"),
        "expected the disposable development endpoint",
    );
    refused(
        require_loopback("http://midnight.example:39944"),
        "expected the disposable development endpoint",
    );
    Ok(())
}

#[test]
fn verify_pair_state_rejects_crossed_route_and_changed_total() -> anyhow::Result<()> {
    let mut plan: Plan = serde_json::from_slice(include_bytes!(
        "../../tests/fixtures/witness/321/TypedWitness.PairWitness.claim.impact.json"
    ))?;
    let total = |n: &str| BTreeMap::from([("total".into(), json!(n))]);
    let mut state = ContractState::<Db> {
        data: crate::create_state(&plan, &total("0"))?,
        ..Default::default()
    };
    check_cells(&state, &plan, &total("0"))?;
    refused(
        check_cells(&state, &plan, &total("1")),
        "wrong finalized pair state cells",
    );

    check_initial_cell(&state, &json!({"total":"0"}))?;
    state.data = crate::create_state(&plan, &total("1"))?;
    refused(
        check_initial_cell(&state, &json!({"total":"0"})),
        "wrong aligned initial ledger value",
    );

    plan.state[0].name = "route".into();
    plan.state[0].kind = json!({"cell": "Bytes<32>"});
    let bytes = (0u8..32).collect::<Vec<_>>();
    let values = caller_state(&hex::encode(&bytes))?;
    assert_eq!(values["route"]["values"], json!(bytes));
    state.data = crate::create_state(&plan, &values)?;
    check_initial_cell(&state, &json!({"route":hex::encode(&bytes)}))?;
    let reversed: Vec<_> = bytes.iter().rev().copied().collect();
    refused(
        check_initial_cell(&state, &json!({"route":hex::encode(reversed)})),
        "wrong aligned initial ledger value",
    );
    let witness = fixture_receipt(7);
    let arguments = fixture_receipt(14);
    let mut caller = fixture_receipt(21);
    state.data = crate::create_state(&plan, &caller_state(&arguments.contract_address)?)?;
    caller.contract_state = encode(&state)?;
    let finalized = native_decode(&caller.contract_state)?;
    check_cells(
        &finalized,
        &plan,
        &caller_state(&arguments.contract_address)?,
    )?;
    refused(
        check_cells(&finalized, &plan, &caller_state(&witness.contract_address)?),
        "wrong finalized pair state cells",
    );
    refused(
        caller_state(&"AB".repeat(32)),
        "expected a canonical 32-byte hex identity",
    );
    Ok(())
}

#[test]
fn verify_pair_pins_and_installed_verifier_require_exact_identity() -> anyhow::Result<()> {
    let fixture = json!({"bundle": "/tmp/pair", "manifestSha256": "a".repeat(64)});
    let both = json!({
        "TypedWitness.PairWitness.claim": fixture,
        "TypedWitness.PairCallArguments.claim": fixture,
        "TypedWitness.PairCaller.forward": fixture,
    });
    serde_json::from_value::<DeploymentConfig>(both.clone())?;
    let mut missing = both;
    missing.as_object_mut().unwrap().remove(CALLER.name);
    refused(
        serde_json::from_value::<DeploymentConfig>(missing),
        "missing field `TypedWitness.PairCaller.forward`",
    );
    refused(
        check_installed_operation(&ContractState::default(), "claim", b"verifier"),
        "unexpected finalized operation map",
    );
    assert_eq!(
        check_verifier_bytes(b"verifier", b"verifier")?,
        artifacts::digest(b"verifier")
    );
    refused(
        check_verifier_bytes(b"verifier", b"verifieq"),
        "installed V4 verifier differs from authenticated bundle",
    );
    Ok(())
}
