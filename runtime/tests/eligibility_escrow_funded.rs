#![cfg(feature = "localnet")]
//! Synthetic DUST only. Two proof owners finalize one registry and vault intent.
use anyhow::{Context, Result, ensure};
use base_crypto::{hash::HashOutput, time::Timestamp};
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::{
    ContractAction, ContractDeploy, PedersenDowngradeable, ProofVersioned, Transaction,
};
use noctium_runtime::{
    CheckedCircuit, Db, Plan,
    artifacts::{self, Role, VerifiedBundle},
    assembly::{CheckedNativeCall, CompositionOffer, NativeIntent},
    check,
    client::{
        ChainAdapter, ContractEvent, Error as ClientError, FinalizedReceipt, NetworkPolicy,
        PublicTransactionReference, Submission,
    },
    create_state, field_decimal,
    funding::{CONTRACT_SEGMENT, FeePolicy, SealedTransaction, UnsealedTransaction},
    load_circuit,
    localnet::{DevelopmentFunding, ExplicitSeal, Node, ProofCache},
    prepare,
    proof::{
        CompositionDraft, CompositionMaterial, Error as CompositionError, IndependentComposition,
        TrustedParameters,
    },
};
use onchain_runtime::{
    context::QueryContext,
    error::TranscriptRejected,
    state::{ChargedState, ContractOperation, ContractState, EntryPointBuf},
    vm_error::OnchainProgramError,
};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::{Value as Json, json};
use serialize::{tagged_deserialize, tagged_serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env, fs,
    io::{BufRead, BufReader, Write},
    path::Path,
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    time::{Duration, Instant},
};
use transient_crypto::{
    curve::Fr,
    hash::transient_hash,
    proofs::{ParamsVerifier, VerifierKey, Zkir},
};

#[path = "support/eligibility_escrow_fields.rs"]
mod escrow_fields;
#[path = "common/refusal.rs"]
mod refusal;
use refusal::{refused, refused_in};

const ROLE: &str = "NOCTIUM_ELIGIBILITY_FUNDED_OWNER";
const FRAME: &str = "NOCTIUM_ELIGIBILITY_OWNER ";
const TEST: &str = "eligibility_registry_and_vault_fund_one_intent";
const NODE: &str = "http://127.0.0.1:27944";
const GENESIS: &str = "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf";

struct Material {
    bundle: VerifiedBundle,
    plan: Plan,
    circuit: CheckedCircuit,
    parameters: TrustedParameters,
    verifier_parameters: ParamsVerifier,
}

fn material(root: &Path, role: &str) -> Result<Material> {
    let upper = role.to_ascii_uppercase();
    let bundle = artifacts::verify(
        &root.join(format!("{role}-bundle")),
        Some(&env::var(format!("NOCTIUM_ELIGIBILITY_{upper}_SHA256"))?),
    )?;
    let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
    let k = circuit.k();
    ensure!(
        (role == "registry" && k == 9 && plan.entrypoint == "authorize")
            || (role == "vault" && k == 9 && plan.entrypoint == "release"),
        "unexpected eligibility relation"
    );
    let srs = fs::read(root.join(format!("params/bls_midnight_2p{k}")))?;
    let parameters = TrustedParameters::from_bytes(
        &srs,
        k,
        &env::var(format!("NOCTIUM_ELIGIBILITY_{upper}_SRS_SHA256"))?,
    )?;
    Ok(Material {
        bundle,
        plan,
        circuit,
        parameters,
        verifier_parameters: ParamsVerifier::read(srs.as_slice())?,
    })
}

fn bytes(value: &[u8; 32]) -> Json {
    json!({"kind":"bytes","values":value})
}
fn tag_field() -> Fr {
    transient_hash(&[17u64, 9, 7].map(Fr::from))
}
fn tag() -> String {
    field_decimal(tag_field())
}
fn registry_state(plan: &Plan, used: bool) -> Result<ChargedState<Db>> {
    create_state(
        plan,
        &BTreeMap::from([
            ("eligibleBeneficiary".into(), json!("7")),
            ("eligibilityTag".into(), json!(tag())),
            ("used".into(), json!(used)),
        ]),
    )
}
fn vault_state(plan: &Plan, registry: &ContractAddress, paid: bool) -> Result<ChargedState<Db>> {
    create_state(
        plan,
        &BTreeMap::from([
            ("registry".into(), bytes(&registry.0.0)),
            ("locked".into(), json!(if paid { "0" } else { "42" })),
            ("credited".into(), json!(if paid { "42" } else { "0" })),
            ("payee".into(), json!(if paid { "7" } else { "0" })),
        ]),
    )
}
fn address(value: &str) -> Result<ContractAddress> {
    Ok(ContractAddress(HashOutput(
        hex::decode(value)?
            .try_into()
            .map_err(|_| anyhow::anyhow!("address length"))?,
    )))
}
fn decoded_state(bytes: &[u8]) -> Result<ContractState<Db>> {
    let mut reader = bytes;
    let state = tagged_deserialize(&mut reader)?;
    ensure!(reader.is_empty(), "trailing state bytes");
    Ok(state)
}
fn expected_state(initial: &ContractState<Db>, data: ChargedState<Db>) -> Result<Vec<u8>> {
    let mut state = initial.clone();
    state.data = data;
    let mut bytes = Vec::new();
    tagged_serialize(&state, &mut bytes)?;
    Ok(bytes)
}
fn deployment(
    data: ChargedState<Db>,
    entry: &str,
    bundle: &VerifiedBundle,
) -> Result<ContractDeploy<Db>> {
    let mut state = ContractState::<Db> {
        data,
        ..Default::default()
    };
    let verifier = bundle.check_keys(&noctium_runtime::circuit_keys::local_parameters()?)?;
    let entry = EntryPointBuf(entry.as_bytes().to_vec());
    state.operations = state.operations.insert(entry, verifier.operation());
    Ok(ContractDeploy::new(&mut StdRng::from_entropy(), state))
}
fn send(writer: &mut impl Write, value: &Json) -> Result<()> {
    writeln!(writer, "{FRAME}{value}")?;
    writer.flush()?;
    Ok(())
}
fn receive(reader: &mut impl BufRead) -> Result<Json> {
    loop {
        let mut line = String::new();
        ensure!(reader.read_line(&mut line)? > 0, "owner closed channel");
        ensure!(line.len() <= 34 * 1024 * 1024, "owner frame exceeds limit");
        if let Some((_, payload)) = line.split_once(FRAME) {
            return Ok(serde_json::from_str(payload)?);
        }
    }
}
fn payload(message: &Json, key: &str) -> Result<Vec<u8>> {
    Ok(hex::decode(
        message[key].as_str().context(format!("missing {key}"))?,
    )?)
}
struct Owner {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}
impl Owner {
    fn spawn(role: &str) -> Result<Self> {
        let mut child = Command::new(env::current_exe()?)
            .args(["--exact", TEST, "--ignored", "--nocapture"])
            .env(ROLE, role)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        Ok(Self {
            stdin: child.stdin.take().context("owner input")?,
            stdout: BufReader::new(child.stdout.take().context("owner output")?),
            child,
        })
    }
    fn send(&mut self, v: &Json) -> Result<()> {
        send(&mut self.stdin, v)
    }
    fn receive(&mut self) -> Result<Json> {
        receive(&mut self.stdout)
    }
    fn finish(&mut self) -> Result<()> {
        ensure!(self.child.wait()?.success(), "owner failed");
        Ok(())
    }
}
impl Drop for Owner {
    fn drop(&mut self) {
        if self.child.try_wait().ok().flatten().is_none() {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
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
    ensure!(
        env::var("NOCTIUM_ELIGIBILITY_NODE")? == NODE,
        "unapproved development endpoint"
    );
    Ok(Node::connect(
        NODE,
        policy(),
        Duration::from_secs(30),
        64 * 1024 * 1024,
        100_000,
    )?)
}

fn check_owner_snapshot_digest(
    snapshot: &ContractState<Db>,
    deployment_sha256: Option<&str>,
) -> Result<()> {
    let mut entering = Vec::new();
    tagged_serialize(snapshot, &mut entering)?;
    ensure!(
        deployment_sha256 == Some(hex::encode(Sha256::digest(&entering)).as_str()),
        "owner snapshot differs from finalized deployment"
    );
    Ok(())
}

#[expect(
    clippy::result_large_err,
    reason = "Match the exact upstream transcript rejection in the test"
)]
async fn owner_worker(role: &str) -> Result<()> {
    let root = env::var("NOCTIUM_ELIGIBILITY_BUNDLES")?;
    let material = material(Path::new(&root), role)?;
    let node = node()?;
    let mut stdin = BufReader::new(std::io::stdin());
    let mut stdout = std::io::stdout();
    let request = receive(&mut stdin)?;
    ensure!(request["kind"] == "start", "owner expected start");
    let contract = address(request["address"].as_str().context("missing address")?)?;
    let registry = address(request["registry"].as_str().context("missing registry")?)?;
    let ttl = request["ttl"].as_u64().context("missing TTL")?;
    let snapshot = node.sync()?;
    let initial = snapshot
        .state
        .contract
        .get(&contract)
        .context("missing owner contract")?
        .clone();
    check_owner_snapshot_digest(&initial, request["deploymentStateSha256"].as_str())?;
    let values = if role == "registry" {
        BTreeMap::from([
            ("beneficiary".into(), json!("7")),
            ("tag".into(), json!(tag())),
            ("credential".into(), json!("9")),
        ])
    } else {
        BTreeMap::from([
            ("opening".into(), json!("11")),
            ("beneficiary".into(), json!("7")),
            ("tag".into(), json!(tag())),
        ])
    };
    let execution = prepare(
        &material.plan,
        &values,
        &initial.data,
        &snapshot.state.parameters,
        contract,
    )?;
    ensure!(
        check(&execution, &material.circuit)? == execution.activity_schedule,
        "owner relation check mismatch"
    );
    let expected = if role == "registry" {
        registry_state(&material.plan, true)?
    } else {
        vault_state(&material.plan, &registry, true)?
    };
    ensure!(
        execution.after.state == expected,
        "owner transition mismatch"
    );
    let call = CheckedNativeCall {
        execution: &execution,
        circuit: &material.circuit,
        initial_context: QueryContext::new(initial.data.clone(), contract),
        entry_point: EntryPointBuf(material.plan.entrypoint.as_bytes().to_vec()),
        communication_commitment_rand: Fr::from(if role == "registry" { 11u64 } else { 53u64 }),
    };
    let offer = call.composition_offer(&snapshot.state.parameters)?;
    send(
        &mut stdout,
        &json!({"kind":"offer", "offer":hex::encode(offer.public_bytes()?),
        "expectedState":hex::encode(expected_state(&initial, expected)?)}),
    )?;
    let draft = receive(&mut stdin)?;
    ensure!(draft["kind"] == "draft", "owner expected draft");
    let draft = CompositionDraft::from_public_bytes(&payload(&draft, "draft")?, &snapshot.state)?;
    ensure!(draft.ttl() == ttl, "owner TTL mismatch");
    let slot = if role == "vault" { 0 } else { 1 };
    let proof = draft
        .prove_call(
            slot,
            &call,
            &snapshot.state,
            &CompositionMaterial {
                bundle: &material.bundle,
                parameters: &material.parameters,
            },
            rand::rngs::OsRng,
        )
        .await?;
    send(
        &mut stdout,
        &json!({"kind":"proof", "proof":hex::encode(proof)}),
    )?;

    let replay_request = receive(&mut stdin)?;
    ensure!(
        replay_request["kind"] == "replay",
        "owner expected finalized replay"
    );
    let finalized_bytes = payload(&replay_request, "state")?;
    let finalized = decoded_state(&finalized_bytes)?;
    let current = node.finalized_contract_state(&hex::encode(contract.0.0))?;
    ensure!(
        current.bytes == finalized_bytes,
        "replay state differs from the current finalized contract state"
    );
    ensure!(
        finalized.operations == initial.operations,
        "replay state changed the installed operation"
    );
    let expected_finalized_data = if role == "registry" {
        registry_state(&material.plan, true)?
    } else {
        vault_state(&material.plan, &registry, true)?
    };
    ensure!(
        finalized.data == expected_finalized_data,
        "replay state is not this owner's expected finalized post-state"
    );
    // Replay the original public reads, before preparing a new private witness.
    // Hold the slot and cost model fixed so only the entering state changes.
    let frozen = draft
        .calls()
        .get(slot)
        .context("missing owner draft slot")?;
    let replay_frozen = |data: &ChargedState<Db>| {
        let mut context = QueryContext::new(data.clone(), contract);
        for part in frozen
            .guaranteed_transcript
            .iter()
            .chain(&frozen.fallible_transcript)
        {
            context = context
                .run_transcript(
                    part,
                    &snapshot.state.parameters.cost_model.runtime_cost_model,
                )?
                .context;
        }
        Ok::<_, TranscriptRejected<Db>>(context.state)
    };
    ensure!(
        matches!(replay_frozen(&initial.data), Ok(data) if data == finalized.data),
        "original draft did not reproduce the finalized transition"
    );
    ensure!(
        matches!(
            replay_frozen(&finalized.data),
            Err(TranscriptRejected::Execution(
                OnchainProgramError::ReadMismatch { .. }
            ))
        ),
        "original draft did not reject a stale public read"
    );
    let replay_snapshot = node.sync()?;
    let replay_result = prepare(
        &material.plan,
        &values,
        &finalized.data,
        &replay_snapshot.state.parameters,
        contract,
    );
    let replay_execution = replay_result?;
    let replay_error = check(&replay_execution, &material.circuit)
        .expect_err("same operation passed its native check against finalized post-state");
    ensure!(
        replay_error.to_string() == "native circuit assertion or preimage check failed",
        "{role} replay failed for an unexpected native-check reason: {replay_error:#}"
    );
    send(
        &mut stdout,
        &json!({
            "kind":"replay-result",
            "role":role,
            "nativeCheckRejected":true,
            "stateSha256":hex::encode(Sha256::digest(&finalized_bytes)),
        }),
    )?;
    Ok(())
}

async fn prove_deployment(
    node: &Node,
    deployment: &ContractDeploy<Db>,
    ttl: u64,
    dust: &noctium_runtime::funding::DustMaterial,
    parameters: &TrustedParameters,
) -> Result<noctium_runtime::proof::ProvedNativeIntent> {
    let snapshot = node.sync()?;
    let intent = NativeIntent::empty(&mut StdRng::from_entropy(), Timestamp::from_secs(ttl))
        .add_deploy(deployment.clone());
    let provider = zswap::prove::zkir_v4::ZkirV4ProvingProvider {
        rng: StdRng::from_entropy(),
        resolver: dust,
        params: parameters,
    };
    Ok(intent
        .prove(
            CONTRACT_SEGMENT,
            provider,
            &snapshot.state.parameters.cost_model.runtime_cost_model,
        )
        .await?
        .1)
}
async fn finalize<'a>(
    node: &Node,
    intent: impl Into<noctium_runtime::client::TransactionSource<'a>>,
    dust: &noctium_runtime::funding::DustMaterial,
    parameters: &TrustedParameters,
) -> Result<Finalized> {
    let policy = policy();
    let funding = DevelopmentFunding::new(
        node,
        dust,
        parameters,
        FeePolicy {
            max_dust: policy.max_dust,
            margin_blocks: 3,
            max_spends: 8,
        },
        StdRng::from_entropy(),
    );
    let signer = ExplicitSeal::new(
        |_: &UnsealedTransaction, candidate: &NetworkPolicy| candidate == &policy,
        StdRng::from_entropy(),
    );
    let bound = intent
        .into()
        .bind(policy.clone(), node, &funding, &signer)
        .await?;
    ensure!(
        node.submit(&bound)
            .await
            .map_err(|_| anyhow::anyhow!("localnet submit failed"))?
            != Submission::Rejected,
        "development submission rejected"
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
        ensure!(Instant::now() < deadline, "receipt did not finalize");
        std::thread::sleep(Duration::from_secs(1));
    }
}

struct Finalized {
    transaction: String,
    after_height: u64,
    receipt: FinalizedReceipt,
}
impl Finalized {
    fn public(&self) -> Json {
        json!({"transaction":self.transaction,"afterHeight":self.after_height,
            "receipt":self.receipt})
    }
}

fn audit_material(material: &Material, expected: &Json, role: &str) -> Result<()> {
    let identity = &expected["bundles"][role];
    ensure!(
        material.bundle.authenticated_manifest_sha256() == identity["manifestSha256"].as_str()
            && material.bundle.manifest().compiler.source_digest
                == identity["compilerDigest"]
                    .as_str()
                    .context("compiler digest")?
            && material.bundle.manifest().profile
                == expected["chain"]["profile"].as_str().context("profile")?,
        "bundle manifest, source, or profile mismatch"
    );
    ensure!(
        hex::encode(Sha256::digest(material.bundle.file(Role::Circuit)?))
            == identity["circuitSha256"]
                .as_str()
                .context("circuit digest")?
            && hex::encode(Sha256::digest(material.bundle.file(Role::Plan)?))
                == identity["impactSha256"].as_str().context("plan digest")?
            && material.parameters.sha256()
                == identity["srsSha256"].as_str().context("SRS digest")?,
        "relation or SRS identity mismatch"
    );
    let (_, verifier) = block_on(material.circuit.keygen(&material.parameters))?;
    let mut regenerated = Vec::new();
    tagged_serialize(&verifier, &mut regenerated)?;
    ensure!(
        regenerated == material.bundle.file(Role::VerifierKey)?
            && hex::encode(Sha256::digest(&regenerated))
                == identity["verifierKeySha256"]
                    .as_str()
                    .context("key digest")?,
        "regenerated verifier key mismatch"
    );
    Ok(())
}

fn audit_reference(
    node: &Node,
    public: &Json,
    expected: &Json,
    kind: &str,
) -> Result<FinalizedReceipt> {
    let stored: FinalizedReceipt = serde_json::from_value(public["receipt"].clone())?;
    let transaction = hex::decode(public["transaction"].as_str().context("transaction")?)?;
    let after_height = public["afterHeight"].as_u64().context("after height")?;
    ensure!(after_height < stored.height, "stale transaction height");
    let policy = policy();
    ensure!(
        serde_json::to_value(&stored.chain)? == expected["chain"]
            && stored.chain.genesis == policy.genesis,
        "independent chain identity mismatch"
    );
    let reference = if kind == "fundedCall" {
        let registry = stored
            .secondary_states
            .get(
                expected["registryAddress"]
                    .as_str()
                    .context("registry address")?,
            )
            .context("missing registry poststate")?;
        let vault_address =
            hex::decode(expected["vaultAddress"].as_str().context("vault address")?)?;
        let registry_address = hex::decode(
            expected["registryAddress"]
                .as_str()
                .context("registry address")?,
        )?;
        PublicTransactionReference::from_composed_calls(
            policy,
            &transaction,
            after_height,
            [
                (&vault_address, b"release", &stored.contract_state),
                (&registry_address, b"authorize", registry),
            ],
        )?
    } else {
        PublicTransactionReference::from_bytes(
            policy,
            &transaction,
            after_height,
            &stored.contract_state,
        )?
    };
    ensure!(
        reference.transaction_id() == stored.transaction_id
            && stored.contract_address
                == if kind == "registryDeployment" {
                    expected["registryAddress"]
                        .as_str()
                        .context("registry address")?
                } else {
                    expected["vaultAddress"].as_str().context("vault address")?
                },
        "public transaction identity mismatch"
    );
    reference.check_receipt(&stored)?;
    let live = node
        .observe_public_reference(&reference)?
        .context("receipt not finalized")?;
    // A later observation can have a newer head. Authenticate the recorded
    // head against canonical history if it differs from both known blocks.
    ensure!(
        stored.finalized_height <= live.finalized_height,
        "stored head exceeds live finality"
    );
    if stored.finalized_height == live.finalized_height {
        ensure!(
            stored.finalized_hash == live.finalized_hash,
            "finalized head mismatch"
        );
    } else if stored.finalized_height != stored.height {
        node.finalized_ledger_parameters_at(&stored.finalized_hash, stored.finalized_height)?;
    }
    let mut live_value = serde_json::to_value(&live)?;
    let mut stored_value = serde_json::to_value(&stored)?;
    // The finalized head advances while the public auditor runs. Inclusion,
    // event, transaction identity, and state stay fixed at the inclusion block.
    for value in [&mut live_value, &mut stored_value] {
        value
            .as_object_mut()
            .context("receipt object")?
            .remove("finalizedHash");
        value
            .as_object_mut()
            .context("receipt object")?
            .remove("finalizedHeight");
    }
    ensure!(
        live_value == stored_value,
        "stored receipt differs from canonical live receipt"
    );
    Ok(live)
}

fn audit_installed_operations(
    deployed: &ContractState<Db>,
    finalized: &ContractState<Db>,
    entrypoint: &str,
    verifier: VerifierKey,
) -> Result<()> {
    let expected = ContractState::<Db>::default().operations.insert(
        EntryPointBuf(entrypoint.as_bytes().to_vec()),
        ContractOperation::new(Some(verifier), None),
    );
    ensure!(
        deployed.operations == expected && finalized.operations == expected,
        "installed operation slot differs from regenerated verifier"
    );
    Ok(())
}

fn audit_deployment_data(
    role: &str,
    deployed: &ChargedState<Db>,
    expected: &ChargedState<Db>,
) -> Result<()> {
    ensure!(deployed == expected, "{role} deployment data mismatch");
    Ok(())
}

fn audit_public(
    node: &Node,
    registry: &Material,
    vault: &Material,
    public: &Json,
    expected: &Json,
) -> Result<()> {
    ensure!(public["schemaVersion"] == 1, "public bundle schema");
    let registry_deploy = audit_reference(
        node,
        &public["registryDeployment"],
        expected,
        "registryDeployment",
    )?;
    let vault_deploy = audit_reference(
        node,
        &public["vaultDeployment"],
        expected,
        "vaultDeployment",
    )?;
    let call = audit_reference(node, &public["fundedCall"], expected, "fundedCall")?;
    ensure!(
        registry_deploy.event == ContractEvent::Deploy
            && vault_deploy.event == ContractEvent::Deploy
            && call.event == ContractEvent::Call
            && call.block_hash
                == expected["inclusionHash"]
                    .as_str()
                    .context("inclusion hash")?
            && call.height
                == expected["inclusionHeight"]
                    .as_u64()
                    .context("inclusion height")?
            && call.transaction_id
                == expected["transactionId"]
                    .as_str()
                    .context("transaction ID")?
            && call.intent_id == expected["intentId"].as_str().context("intent ID")?,
        "deployment or call reference mismatch"
    );
    let registry_address = address(&registry_deploy.contract_address)?;
    for (role, material, deployed, finalized, entering, paid) in [
        (
            "registry",
            registry,
            &registry_deploy,
            call.secondary_states
                .get(&registry_deploy.contract_address)
                .context("registry call state")?,
            registry_state(&registry.plan, false)?,
            registry_state(&registry.plan, true)?,
        ),
        (
            "vault",
            vault,
            &vault_deploy,
            &call.contract_state,
            vault_state(&vault.plan, &registry_address, false)?,
            vault_state(&vault.plan, &registry_address, true)?,
        ),
    ] {
        audit_material(material, expected, role)?;
        let deployed_state = decoded_state(&deployed.contract_state)?;
        audit_deployment_data(role, &deployed_state.data, &entering)?;
        let final_state = decoded_state(finalized)?;
        ensure!(final_state.data == paid, "{role} finalized data mismatch");
        let mut key = material.bundle.file(Role::VerifierKey)?;
        let verifier: VerifierKey = tagged_deserialize(&mut key)?;
        ensure!(key.is_empty(), "verifier trailing bytes");
        audit_installed_operations(
            &deployed_state,
            &final_state,
            &material.plan.entrypoint,
            verifier,
        )?;
        let latest = node.finalized_contract_state(
            expected[format!("{role}Address")]
                .as_str()
                .context("address")?,
        )?;
        ensure!(
            latest.bytes == *finalized,
            "finalized poststate differs from receipt"
        );
        ensure!(
            hex::encode(Sha256::digest(finalized))
                == expected[format!("{role}StateSha256")]
                    .as_str()
                    .context("state digest")?,
            "poststate digest mismatch"
        );
    }
    Ok(())
}

// Run after audit_public has matched the exact transaction to the live receipt
// and both installed operations to independently regenerated keys.
fn verify_included_calls(
    transaction: &[u8],
    vault: &Material,
    registry: &Material,
    receipt: &FinalizedReceipt,
) -> Result<()> {
    let Transaction::Standard(stx) = tagged_deserialize::<SealedTransaction>(transaction)? else {
        anyhow::bail!("expected a standard funded transaction");
    };
    let intent = stx
        .intents
        .get(&CONTRACT_SEGMENT)
        .context("missing contract intent")?;
    let mut actions = intent.actions.iter_deref();
    let (Some(ContractAction::Call(parent)), Some(ContractAction::Call(child)), None) =
        (actions.next(), actions.next(), actions.next())
    else {
        anyhow::bail!("expected exactly two included calls");
    };
    ensure!(
        parent.calls(child),
        "included vault claim differs from registry call"
    );
    let binding = <transient_crypto::commitment::PureGeneratorPedersen as PedersenDowngradeable<
        Db,
    >>::downgrade(&intent.binding_commitment);
    let secondary = receipt
        .secondary_states
        .get(&hex::encode(child.address.0.0))
        .context("missing included registry")?;
    let vault_path = env::var_os("NOCTIUM_VAULT_FIELDS").context("missing vault fields path")?;
    let registry_path =
        env::var_os("NOCTIUM_REGISTRY_FIELDS").context("missing registry fields path")?;
    ensure!(
        vault_path != registry_path,
        "escrow field paths must be distinct"
    );
    let mut exports = Vec::with_capacity(2);
    for (call, material, state, width, path) in [
        (parent, vault, &receipt.contract_state, 87, vault_path),
        (child, registry, secondary, 40, registry_path),
    ] {
        ensure!(
            call.entry_point.0 == material.plan.entrypoint.as_bytes(),
            "wrong proof slot"
        );
        let installed = decoded_state(state)?;
        let operation = installed
            .operations
            .get(&call.entry_point)
            .context("missing installed operation")?;
        let verifier = operation.v4_vk().context("missing V4 verifier")?;
        let ProofVersioned::V4(proof) = &call.proof else {
            anyhow::bail!("expected an included V4 proof");
        };
        let mut fields = call.public_inputs(binding)?;
        ensure!(
            fields.len() == width,
            "unexpected included statement length"
        );
        ensure!(
            fields[1] == call.communication_commitment,
            "wrong communication header"
        );
        if width == 87 {
            ensure!(
                fields[29] == child.communication_commitment,
                "wrong included child digest"
            );
        }
        verifier.verify(&material.verifier_parameters, proof, fields.iter().copied())?;
        exports.push((
            path,
            escrow_fields::public_case(&**call, binding, &fields, tag_field())?,
        ));
        // The first two fields are the binding and communication headers.
        // Field two belongs to the first active operation.
        for (index, field) in [(0, "binding"), (2, "active operation")] {
            let original = fields[index];
            fields[index] = original + Fr::from(1u64);
            refused_in(
                field,
                verifier.verify(&material.verifier_parameters, proof, fields.iter().copied()),
                "Invalid outer proof",
            );
            fields[index] = original;
        }
    }
    for (path, case) in exports {
        serde_json::to_writer(fs::File::create_new(path)?, &case)?;
    }
    Ok(())
}

fn audit_call_order_controls(
    transaction: &[u8],
    after_height: u64,
    expected_calls: [(&[u8], &[u8], &[u8]); 2],
) -> Result<()> {
    let read = |bytes: &[u8], calls| {
        PublicTransactionReference::from_composed_calls(policy(), bytes, after_height, calls)
    };
    ensure!(
        read(transaction, [expected_calls[1], expected_calls[0]]).err()
            == Some(ClientError::Identity),
        "crossed operation slots did not fail identity validation"
    );

    let native: SealedTransaction = tagged_deserialize(transaction)?;
    let Transaction::Standard(stx) = &native else {
        anyhow::bail!("expected a standard funded transaction");
    };
    let contract_intent = stx
        .intents
        .get(&CONTRACT_SEGMENT)
        .context("missing contract intent")?;
    let actions = contract_intent
        .actions
        .iter_deref()
        .cloned()
        .collect::<Vec<_>>();
    let [parent, child] = actions.as_slice() else {
        anyhow::bail!("expected exactly two included actions");
    };
    for (actions, reason, case) in [
        (
            vec![child.clone(), parent.clone()],
            ClientError::Identity,
            "reversed native calls",
        ),
        (
            vec![parent.clone(), child.clone(), child.clone()],
            ClientError::InvalidTransaction,
            "extra native call",
        ),
    ] {
        let mut altered = native.clone();
        let Transaction::Standard(stx) = &mut altered else {
            anyhow::bail!("expected a standard funded transaction");
        };
        let mut intent = (*contract_intent).clone();
        intent.actions = actions.into();
        stx.intents = stx.intents.insert(CONTRACT_SEGMENT, intent);
        let mut bytes = Vec::new();
        tagged_serialize(&altered, &mut bytes)?;
        ensure!(
            read(&bytes, expected_calls).err() == Some(reason),
            "{case} did not fail native call validation"
        );
    }
    Ok(())
}

// Exercise the data check directly so receipt authentication cannot mask a
// wrong beneficiary or locked balance.
fn audit_deployment_data_controls(
    registry: &Plan,
    vault: &Plan,
    registry_address: &ContractAddress,
) -> Result<()> {
    let wrong_registry = create_state(
        registry,
        &BTreeMap::from([
            ("eligibleBeneficiary".into(), json!("8")),
            ("eligibilityTag".into(), json!(tag())),
            ("used".into(), json!(false)),
        ]),
    )?;
    let wrong_vault = create_state(
        vault,
        &BTreeMap::from([
            ("registry".into(), bytes(&registry_address.0.0)),
            ("locked".into(), json!("41")),
            ("credited".into(), json!("0")),
            ("payee".into(), json!("0")),
        ]),
    )?;
    for (role, wrong, entering) in [
        ("registry", wrong_registry, registry_state(registry, false)?),
        (
            "vault",
            wrong_vault,
            vault_state(vault, registry_address, false)?,
        ),
    ] {
        let rejected = audit_deployment_data(role, &wrong, &entering)
            .err()
            .context("altered deployment data accepted")?;
        ensure!(
            rejected.to_string() == format!("{role} deployment data mismatch"),
            "wrong deployment data rejection"
        );
    }
    Ok(())
}

#[test]
fn owner_snapshot_digest_rejects_a_different_full_state() -> Result<()> {
    use coin_structure::coin::{TokenType, UnshieldedTokenType};

    let fixture = |state: &ContractState<Db>| -> Result<_> {
        let mut bytes = Vec::new();
        tagged_serialize(state, &mut bytes)?;
        let snapshot = tagged_deserialize::<ContractState<Db>>(bytes.as_slice())?;
        Ok((snapshot, hex::encode(Sha256::digest(&bytes))))
    };
    let deployment = ContractState::<Db>::default();
    let (snapshot, deployment_sha256) = fixture(&deployment)?;
    check_owner_snapshot_digest(&snapshot, Some(&deployment_sha256))?;

    let mut other = deployment.clone();
    let token = TokenType::Unshielded(UnshieldedTokenType(HashOutput([1; 32])));
    other.balance = other.balance.insert(token, 1);
    let (other_snapshot, other_sha256) = fixture(&other)?;
    assert_eq!(snapshot.data, other_snapshot.data);
    assert_eq!(snapshot.operations, other_snapshot.operations);
    check_owner_snapshot_digest(&other_snapshot, Some(&other_sha256))?;
    let rejected =
        check_owner_snapshot_digest(&other_snapshot, Some(&deployment_sha256)).unwrap_err();
    assert_eq!(
        rejected.to_string(),
        "owner snapshot differs from finalized deployment"
    );
    Ok(())
}

#[test]
#[ignore = "requires public funded bundle and live disposable node"]
fn independently_audit_funded_public_run() -> Result<()> {
    let root = env::var("NOCTIUM_ELIGIBILITY_BUNDLES")?;
    let node = node()?;
    let registry = material(Path::new(&root), "registry")?;
    let vault = material(Path::new(&root), "vault")?;
    let public: Json =
        serde_json::from_slice(&fs::read(env::var("NOCTIUM_ELIGIBILITY_PUBLIC_PATH")?)?)?;
    let expected: Json =
        serde_json::from_slice(&fs::read(env::var("NOCTIUM_ELIGIBILITY_EXPECTED_PATH")?)?)?;
    audit_public(&node, &registry, &vault, &public, &expected)?;
    audit_deployment_data_controls(
        &registry.plan,
        &vault.plan,
        &address(
            expected["registryAddress"]
                .as_str()
                .context("registry address")?,
        )?,
    )?;
    let call: FinalizedReceipt = serde_json::from_value(public["fundedCall"]["receipt"].clone())?;
    let transaction = hex::decode(
        public["fundedCall"]["transaction"]
            .as_str()
            .context("transaction")?,
    )?;
    verify_included_calls(&transaction, &vault, &registry, &call)?;
    let registry_address = hex::decode(
        expected["registryAddress"]
            .as_str()
            .context("registry address")?,
    )?;
    let vault_address = hex::decode(expected["vaultAddress"].as_str().context("vault address")?)?;
    let registry_state = call
        .secondary_states
        .get(
            expected["registryAddress"]
                .as_str()
                .context("registry address")?,
        )
        .context("registry state")?;
    audit_call_order_controls(
        &transaction,
        public["fundedCall"]["afterHeight"]
            .as_u64()
            .context("after height")?,
        [
            (&vault_address, b"release", &call.contract_state),
            (&registry_address, b"authorize", registry_state),
        ],
    )?;
    // Keep both canonical callee states and the authorize slot. Substitute
    // only the verifier previously audited for the vault's installed operation.
    let registry_deployment: FinalizedReceipt =
        serde_json::from_value(public["registryDeployment"]["receipt"].clone())?;
    let mut vault_key = vault.bundle.file(Role::VerifierKey)?;
    let wrong_verifier: VerifierKey = tagged_deserialize(&mut vault_key)?;
    ensure!(vault_key.is_empty(), "vault verifier trailing bytes");
    refused(
        audit_installed_operations(
            &decoded_state(&registry_deployment.contract_state)?,
            &decoded_state(registry_state)?,
            &registry.plan.entrypoint,
            wrong_verifier,
        ),
        "installed operation slot differs from regenerated verifier",
    );
    let zeros = json!("00".repeat(32));
    for (field, altered, reason) in [
        ("genesis", &zeros, "independent chain identity mismatch"),
        (
            "profile",
            &json!("wrong-profile"),
            "independent chain identity mismatch",
        ),
        (
            "inclusionHash",
            &zeros,
            "deployment or call reference mismatch",
        ),
        ("registryStateSha256", &zeros, "poststate digest mismatch"),
    ] {
        let mut bad = expected.clone();
        if field == "genesis" || field == "profile" {
            bad["chain"][field] = altered.clone();
        } else {
            bad[field] = altered.clone();
        }
        refused_in(
            field,
            audit_public(&node, &registry, &vault, &public, &bad),
            reason,
        );
    }
    let mut bad_slot = public.clone();
    bad_slot["fundedCall"]["receipt"]["secondaryStates"] = json!({});
    refused(
        audit_public(&node, &registry, &vault, &bad_slot, &expected),
        "missing registry poststate",
    );
    let differs_from_the_chain = "stored receipt differs from canonical live receipt";
    let own_block_is_the_finalized_head = call.finalized_height == call.height;
    for (field, altered, reason) in [
        (
            "blockHash",
            zeros.clone(),
            if own_block_is_the_finalized_head {
                "noctium_client_Receipt"
            } else {
                differs_from_the_chain
            },
        ),
        (
            "extrinsicIndex",
            json!(call.extrinsic_index + 1),
            differs_from_the_chain,
        ),
    ] {
        let mut bad = public.clone();
        bad["fundedCall"]["receipt"][field] = altered;
        refused_in(
            field,
            audit_public(&node, &registry, &vault, &bad, &expected),
            reason,
        );
    }
    let mut bad_finality = public["fundedCall"].clone();
    bad_finality["receipt"]["finalizedHeight"] = json!(
        call.height
            .checked_sub(1)
            .context("missing inclusion height")?
    );
    let rejected = audit_reference(&node, &bad_finality, &expected, "fundedCall").err();
    ensure!(
        rejected
            .as_ref()
            .and_then(|error| error.downcast_ref::<noctium_runtime::client::Error>())
            == Some(&noctium_runtime::client::Error::StaleReceipt),
        "stored finality before inclusion did not fail the receipt height check"
    );
    for (field, reason) in [
        (
            "manifestSha256",
            "bundle manifest, source, or profile mismatch",
        ),
        ("verifierKeySha256", "regenerated verifier key mismatch"),
    ] {
        let mut bad = expected.clone();
        bad["bundles"]["registry"][field] = json!("00".repeat(32));
        refused_in(field, audit_material(&registry, &bad, "registry"), reason);
    }
    println!("NOCTIUM_ESCROW_PUBLIC_AUDIT=passed");
    Ok(())
}

#[test]
#[ignore = "requires pinned bundles, official parameters and a disposable localnet"]
fn eligibility_registry_and_vault_fund_one_intent() -> Result<()> {
    block_on(async {
        if let Ok(role) = env::var(ROLE) {
            return owner_worker(&role).await;
        }
        let root = env::var("NOCTIUM_ELIGIBILITY_BUNDLES")?;
        let root = Path::new(&root);
        let node = node()?;
        let registry = material(root, "registry")?;
        let vault = material(root, "vault")?;
        let cache = ProofCache::new(
            root.join("params"),
            "https://srs.midnight.network/".parse()?,
        )?;
        let dust = cache.dust().await.context("load pinned DUST keys")?;
        let dust_parameters = cache
            .parameters(dust.k())
            .await
            .context("load pinned DUST parameters")?;
        let mut seed = [0u8; 32];
        seed[31] = 1;
        node.attach_dust_seed(&seed)?;
        let ttl = node.sync()?.block.tblock.to_secs() + 1800;
        let registry_deploy = deployment(
            noctium_runtime::constructor::deployment_state(
                &registry.plan,
                &BTreeMap::from([
                    ("eligibleBeneficiary".into(), json!("7")),
                    ("eligibilityTag".into(), json!(tag())),
                ]),
            )?,
            "authorize",
            &registry.bundle,
        )?;
        let registry_address = registry_deploy.address();
        let vault_deploy = deployment(
            noctium_runtime::constructor::deployment_state(
                &vault.plan,
                &BTreeMap::from([
                    ("registry".into(), bytes(&registry_address.0.0)),
                    ("locked".into(), json!("42")),
                ]),
            )?,
            "release",
            &vault.bundle,
        )?;
        let vault_address = vault_deploy.address();
        let first = prove_deployment(&node, &registry_deploy, ttl, &dust, &dust_parameters)
            .await
            .context("prove registry deployment")?;
        let first_finalized = finalize(&node, &first, &dust, &dust_parameters)
            .await
            .context("finalize registry deployment")?;
        let registry_public = first_finalized.public();
        let first_receipt = &first_finalized.receipt;
        ensure!(
            first_receipt.contract_address == hex::encode(registry_address.0.0),
            "registry deployed at wrong address"
        );
        let second = prove_deployment(&node, &vault_deploy, ttl, &dust, &dust_parameters)
            .await
            .context("prove vault deployment")?;
        let second_finalized = finalize(&node, &second, &dust, &dust_parameters)
            .await
            .context("finalize vault deployment")?;
        let vault_public = second_finalized.public();
        let second_receipt = &second_finalized.receipt;
        ensure!(
            second_receipt.contract_address == hex::encode(vault_address.0.0),
            "vault deployed at wrong address"
        );
        ensure!(
            decoded_state(&first_receipt.contract_state)?.data
                == registry_state(&registry.plan, false)?,
            "registry initial state"
        );
        ensure!(
            decoded_state(&second_receipt.contract_state)?.data
                == vault_state(&vault.plan, &registry_address, false)?,
            "vault initial state"
        );
        ensure!(
            decoded_state(&first_receipt.contract_state)?.operations
                == registry_deploy.initial_state.operations,
            "registry installed operation or verifier differs from pinned bundle"
        );
        ensure!(
            decoded_state(&second_receipt.contract_state)?.operations
                == vault_deploy.initial_state.operations,
            "vault installed operation or verifier differs from pinned bundle"
        );
        let snapshot = node.sync()?;
        let ttl = snapshot.block.tblock.to_secs() + 1800;
        let mut registry_owner = Owner::spawn("registry")?;
        let mut vault_owner = Owner::spawn("vault")?;
        ensure!(
            registry_owner.child.id() != vault_owner.child.id(),
            "owner processes coincide"
        );
        for (owner, address, deployment) in [
            (&mut vault_owner, vault_address, second_receipt),
            (&mut registry_owner, registry_address, first_receipt),
        ] {
            owner.send(&json!({"kind":"start", "address":hex::encode(address.0.0),
                "deploymentStateSha256":hex::encode(Sha256::digest(&deployment.contract_state)),
                "registry":hex::encode(registry_address.0.0), "ttl":ttl}))?;
        }
        let vault_message = vault_owner.receive()?;
        let registry_message = registry_owner.receive()?;
        ensure!(
            vault_message["kind"] == "offer" && registry_message["kind"] == "offer",
            "missing owner offer"
        );
        let expected_vault = payload(&vault_message, "expectedState")?;
        let expected_registry = payload(&registry_message, "expectedState")?;
        let offers = [
            CompositionOffer::from_public_bytes(&payload(&vault_message, "offer")?)?,
            CompositionOffer::from_public_bytes(&payload(&registry_message, "offer")?)?,
        ];
        let coordinator = IndependentComposition::freeze(
            &offers,
            &snapshot.state,
            ttl,
            &mut StdRng::from_entropy(),
        )?;
        let draft =
            json!({"kind":"draft", "draft":hex::encode(coordinator.draft().public_bytes()?)});
        vault_owner.send(&draft)?;
        registry_owner.send(&draft)?;
        let vault_proof = payload(&vault_owner.receive()?, "proof")?;
        let registry_proof = payload(&registry_owner.receive()?, "proof")?;
        let materials = [
            CompositionMaterial {
                bundle: &vault.bundle,
                parameters: &vault.parameters,
            },
            CompositionMaterial {
                bundle: &registry.bundle,
                parameters: &registry.parameters,
            },
        ];
        ensure!(
            matches!(
                coordinator.attach(
                    &[registry_proof.clone(), vault_proof.clone()],
                    &snapshot.state,
                    &materials
                ),
                Err(CompositionError::InvalidProof)
            ),
            "crossed proof slots accepted"
        );
        let proofs = [vault_proof, registry_proof];
        let rebound = IndependentComposition::freeze(
            &offers,
            &snapshot.state,
            ttl,
            &mut StdRng::from_entropy(),
        )?;
        ensure!(
            coordinator.draft().binding_commitment() != rebound.draft().binding_commitment()
                && coordinator.draft().calls() == rebound.draft().calls(),
            "refrozen draft did not isolate the binding change"
        );
        ensure!(
            matches!(
                rebound.attach(&proofs, &snapshot.state, &materials),
                Err(CompositionError::InvalidProof)
            ),
            "correctly ordered proofs accepted on a different binding"
        );
        let proved = coordinator.attach(&proofs, &snapshot.state, &materials)?;
        let call_public = finalize(&node, &proved, &dust, &dust_parameters).await?;
        let receipt = &call_public.receipt;
        ensure!(
            receipt.chain.genesis == GENESIS
                && receipt.contract_address == hex::encode(vault_address.0.0),
            "wrong finalized chain or primary contract"
        );
        ensure!(
            receipt.event == ContractEvent::Call,
            "wrong finalized event"
        );
        ensure!(
            receipt.secondary_states.len() == 1,
            "secondary contract count"
        );
        ensure!(
            receipt.contract_state == expected_vault,
            "vault state differs from owner"
        );
        let registry_bytes = receipt
            .secondary_states
            .get(&hex::encode(registry_address.0.0))
            .context("missing finalized registry state")?;
        ensure!(
            *registry_bytes == expected_registry,
            "registry state differs from owner"
        );
        ensure!(
            decoded_state(&receipt.contract_state)?.data
                == vault_state(&vault.plan, &registry_address, true)?,
            "vault public state mismatch"
        );
        ensure!(
            decoded_state(registry_bytes)?.data == registry_state(&registry.plan, true)?,
            "registry public state mismatch"
        );
        vault_owner.send(&json!({
            "kind":"replay",
            "state":hex::encode(&receipt.contract_state),
        }))?;
        registry_owner.send(&json!({
            "kind":"replay",
            "state":hex::encode(registry_bytes),
        }))?;
        let vault_replay = vault_owner.receive()?;
        let registry_replay = registry_owner.receive()?;
        ensure!(
            vault_replay["kind"] == "replay-result"
                && vault_replay["role"] == "vault"
                && vault_replay["nativeCheckRejected"] == true
                && vault_replay["stateSha256"]
                    == hex::encode(Sha256::digest(&receipt.contract_state)),
            "vault owner did not reject replay of its finalized state"
        );
        ensure!(
            registry_replay["kind"] == "replay-result"
                && registry_replay["role"] == "registry"
                && registry_replay["nativeCheckRejected"] == true
                && registry_replay["stateSha256"] == hex::encode(Sha256::digest(registry_bytes)),
            "registry owner did not reject replay of its finalized state"
        );
        vault_owner.finish()?;
        registry_owner.finish()?;
        let finalized_vault = node.finalized_contract_state(&hex::encode(vault_address.0.0))?;
        let finalized_registry =
            node.finalized_contract_state(&hex::encode(registry_address.0.0))?;
        ensure!(
            finalized_vault.bytes == receipt.contract_state
                && finalized_registry.bytes == *registry_bytes,
            "a prepare-only replay changed finalized registry or vault state"
        );
        fs::write(
            env::var("NOCTIUM_ELIGIBILITY_PUBLIC_PATH")?,
            serde_json::to_vec_pretty(&json!({"schemaVersion":1,
                "registryDeployment":registry_public,"vaultDeployment":vault_public,
                "fundedCall":call_public.public()}))?,
        )?;
        let (runtime_code_hash, metadata_sha256) = node.runtime_fingerprint();
        println!(
            "NOCTIUM_ESCROW_FUNDED={}",
            json!({
                "chain": {
                    "networkId": receipt.chain.network_id,
                    "genesis": receipt.chain.genesis,
                    "profile": receipt.chain.profile,
                    "specVersion": receipt.chain.spec_version,
                    "transactionVersion": receipt.chain.transaction_version,
                },
                "event": format!("{:?}", receipt.event),
                "runtimeCodeHash": runtime_code_hash,
                "metadataSha256": metadata_sha256,
                "inclusionHash": receipt.block_hash, "inclusionHeight": receipt.height,
                "finalizedHash": receipt.finalized_hash, "finalizedHeight": receipt.finalized_height,
                "extrinsicHash": receipt.extrinsic_hash, "extrinsicIndex": receipt.extrinsic_index,
                "transactionId": receipt.transaction_id, "intentId": receipt.intent_id,
                "vaultAddress": receipt.contract_address,
                "vaultStateSha256": hex::encode(Sha256::digest(&receipt.contract_state)),
                "registryAddress": hex::encode(registry_address.0.0),
                "registryStateSha256": hex::encode(Sha256::digest(registry_bytes)),
                "postFinalReplay": {
                    "registryNativeCheckRejected": true,
                    "vaultNativeCheckRejected": true,
                    "registryStateUnchanged": finalized_registry.bytes == *registry_bytes,
                    "vaultStateUnchanged": finalized_vault.bytes == receipt.contract_state,
                },
            })
        );
        Ok(())
    })
}
