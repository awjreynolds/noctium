#![cfg(feature = "localnet")]
//! Public-only adversarial joins against a real deployment of the audited source and keys.
#[path = "../examples/claim_deployment/mod.rs"]
mod claim_deployment;
#[path = "common/refusal.rs"]
mod refusal;
use futures::executor::block_on;
use noctium_runtime::{
    Db,
    artifacts::{self, Role},
    client::{Error as ClientError, NetworkPolicy},
    deployment_audit::{self as audit, DeploymentRecord, Specification},
    localnet::{DEVELOPMENT_GENESIS, Node},
};
use onchain_runtime::state::{ContractOperation, ContractState, EntryPointBuf};
use serde_json::{Value as Json, json};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};
fn copy_tree(from: &Path, to: &Path) {
    fs::create_dir(to).unwrap();
    for item in fs::read_dir(from).unwrap() {
        let item = item.unwrap();
        let path = item.path();
        assert!(!path.is_symlink());
        if path.is_dir() {
            copy_tree(&path, &to.join(item.file_name()));
        } else {
            fs::copy(path, to.join(item.file_name())).unwrap();
        }
    }
}
fn changed_bundle(
    root: &Path,
    name: &str,
    role: Option<Role>,
    bytes: &[u8],
    other_compiler: bool,
) -> (PathBuf, String) {
    let target = root.join(name);
    copy_tree(&root.join("native-bundle"), &target);
    let mut manifest: artifacts::Manifest =
        serde_json::from_slice(&fs::read(target.join("manifest.json")).unwrap()).unwrap();
    if let Some(role) = role {
        let entry = manifest
            .entries
            .iter_mut()
            .find(|x| x.role == role)
            .unwrap();
        entry.size = bytes.len() as u64;
        entry.sha256 = artifacts::digest(bytes);
        fs::write(target.join(&entry.path), bytes).unwrap();
    }
    if other_compiler {
        manifest.compiler.source_digest = "0".repeat(64);
    }
    let bytes = artifacts::manifest_bytes(&manifest).unwrap();
    fs::write(target.join("manifest.json"), &bytes).unwrap();
    (target, artifacts::digest(&bytes))
}

#[test]
fn archived_public_receipt_rejects_finality_and_secondary_state_mutants() {
    use base_crypto::time::Timestamp;
    use ledger::structure::{ContractAction, ContractCall, Intent, ProofVersioned, Transaction};
    use noctium_runtime::{
        client::{
            ChainIdentity, ContractEvent, Error, FinalizedReceipt, NetworkPolicy,
            PublicTransactionReference,
        },
        funding::{CONTRACT_SEGMENT, one_intent},
        proof::ProvedNativeIntent,
    };
    use onchain_runtime::{ops::Op, state::EntryPointBuf, transcript::Transcript};
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use storage::arena::Sp;
    use transient_crypto::{curve::Fr, proofs::Proof};

    let policy = NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: "1".repeat(64),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: noctium_runtime::profile::NAME.into(),
        max_dust: 10u128.pow(18),
    };
    let mut rng = StdRng::from_seed([8; 32]);
    let transcript = || {
        Sp::new(Transcript {
            gas: Default::default(),
            effects: Default::default(),
            program: vec![Op::Ckpt].into(),
            version: None,
        })
    };
    let call = ContractCall {
        address: Default::default(),
        entry_point: EntryPointBuf(b"claim".to_vec()),
        guaranteed_transcript: Some(transcript()),
        fallible_transcript: Some(transcript()),
        communication_commitment: Fr::from(0u64),
        proof: ProofVersioned::V4(Proof::from_bytes(Vec::new())),
    };
    let intent: ProvedNativeIntent = Intent {
        actions: vec![ContractAction::Call(Sp::new(call))].into(),
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        dust_actions: None,
        binding_commitment: rng.r#gen(),
        ttl: Timestamp::from_secs(2_000_000_000),
    };
    let sealed = one_intent("undeployed", CONTRACT_SEGMENT, intent).seal(rng);
    let Transaction::Standard(stx) = &sealed else {
        panic!("expected standard transaction");
    };
    let intent_id = hex::encode(
        stx.intents
            .get(&CONTRACT_SEGMENT)
            .unwrap()
            .erase_proofs()
            .erase_signatures()
            .intent_hash(CONTRACT_SEGMENT)
            .0
            .0,
    );
    let mut transaction = Vec::new();
    serialize::tagged_serialize(&sealed, &mut transaction).unwrap();
    let reference =
        PublicTransactionReference::from_bytes(policy, &transaction, 20, &[1, 2, 3]).unwrap();
    let archived = FinalizedReceipt {
        chain: ChainIdentity {
            network_id: "undeployed".into(),
            genesis: "1".repeat(64),
            spec_version: 3_000_000,
            transaction_version: 4,
            profile: noctium_runtime::profile::NAME.into(),
        },
        block_hash: "2".repeat(64),
        height: 21,
        finalized_hash: "3".repeat(64),
        finalized_height: 22,
        extrinsic_hash: "4".repeat(64),
        extrinsic_index: 2,
        transaction_id: reference.transaction_id().into(),
        intent_id,
        contract_address: reference.contract_address().into(),
        event: ContractEvent::Call,
        contract_state: vec![1, 2, 3],
        secondary_states: Default::default(),
    };

    reference.check_receipt(&archived).unwrap();

    let mut wrong_finalized_height = archived.clone();
    wrong_finalized_height.finalized_height = wrong_finalized_height.height;
    assert_eq!(
        reference.check_receipt(&wrong_finalized_height),
        Err(Error::Receipt)
    );

    let mut wrong_finalized_hash = archived.clone();
    wrong_finalized_hash
        .finalized_hash
        .clone_from(&wrong_finalized_hash.block_hash);
    assert_eq!(
        reference.check_receipt(&wrong_finalized_hash),
        Err(Error::Receipt)
    );

    let mut unexpected_secondary_state = archived;
    unexpected_secondary_state
        .secondary_states
        .insert("f".repeat(64), vec![9]);
    assert_eq!(
        reference.check_receipt(&unexpected_secondary_state),
        Err(Error::Receipt)
    );
}

struct Audit {
    work: PathBuf,
    bundle: PathBuf,
    parameter_cache: String,
    endpoint: String,
    authority: Vec<u8>,
    toolchain: Vec<u8>,
    srs: Vec<u8>,
}

impl Audit {
    fn save(&self, name: &str, bytes: impl AsRef<[u8]>) -> PathBuf {
        let path = self.work.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, bytes).unwrap();
        path
    }

    fn parameters_file(&self) -> PathBuf {
        self.work.join("ledger.params")
    }

    fn chain_parameters(&self) -> Vec<u8> {
        fs::read(self.parameters_file()).unwrap()
    }

    fn run(&self, mode: &str, spec: &Specification, fields: Json) -> Json {
        let bytes = serde_json::to_vec(spec).unwrap();
        let mut request = json!({
            "mode": mode,
            "specification": self.save("specification.json", &bytes),
            "specificationSha256": audit::hash(&bytes),
            "authority": self.save("authority.json", &self.authority),
            "nativeToolchain": self.save("native-zkir.json", &self.toolchain),
            "srs": self.save("claim.srs", &self.srs),
            "nativeBundle": self.bundle,
            "ledgerParameters": self.parameters_file(),
        });
        request
            .as_object_mut()
            .unwrap()
            .extend(fields.as_object().unwrap().clone());
        let request = serde_json::from_value(request).unwrap();
        block_on(claim_deployment::run(request)).unwrap_or_else(|error| panic!("{mode}: {error:#}"))
    }
}

fn setting(name: &str) -> String {
    env::var(format!("NOCTIUM_DEPLOYMENT_{name}")).unwrap_or_else(|_| panic!("missing {name}"))
}

fn revisions(repository: &Path) -> [String; 2] {
    ["HEAD", "HEAD^{tree}"].map(|name| {
        let found = Command::new("git")
            .args(["rev-parse", name])
            .current_dir(repository)
            .output()
            .unwrap();
        assert!(found.status.success());
        String::from_utf8(found.stdout).unwrap().trim().to_owned()
    })
}

fn committed_compiler_digest(repository: &Path) -> String {
    let found = Command::new("python3")
        .args(["-I", "-B", "scripts/compiler_identity.py", "at", "HEAD"])
        .current_dir(repository)
        .output()
        .unwrap();
    assert!(
        found.status.success(),
        "{}",
        String::from_utf8_lossy(&found.stderr)
    );
    String::from_utf8(found.stdout).unwrap().trim().to_owned()
}

fn claim() -> (Json, Json) {
    use noctium_runtime::field_decimal;
    use transient_crypto::{curve::Fr, hash::transient_hash};
    let hash = |fields: [Fr; 3]| transient_hash(&fields);
    let [secret, campaign, first, second] = [42u64, 9, 17, 23].map(Fr::from);
    let [leaf_tag, node_tag, nullifier_tag] = [1u64, 2, 3].map(Fr::from);
    let leaf = hash([leaf_tag, secret, campaign]);
    let root = field_decimal(hash([node_tag, second, hash([node_tag, leaf, first])]));
    let state = json!({"acceptedRoot": root, "campaignId": "9", "spent": []});
    let inputs = json!({
        "root": root, "campaign": "9", "secret": "42", "sibling0": "17", "sibling1": "23",
        "suppliedNullifier": field_decimal(hash([nullifier_tag, secret, campaign])),
        "direction0": false, "direction1": true,
    });
    (state, inputs)
}

fn deployment_config(inputs: &Json) -> Json {
    let arguments = json!({"root": inputs["root"], "campaign": inputs["campaign"]});
    json!({"state": arguments, "inputs": inputs})
}

#[test]
fn claim_constructor_arguments_are_distinct_from_initialized_state() {
    let (state, inputs) = claim();
    let config = deployment_config(&inputs);
    assert_eq!(
        config["state"],
        json!({"root": state["acceptedRoot"], "campaign": state["campaignId"]})
    );
    assert_eq!(config["inputs"], inputs);
}

fn authority(compiled: &artifacts::VerifiedBundle, [commit, tree]: &[String; 2]) -> Vec<u8> {
    let digest = |role| audit::hash(compiled.file(role).unwrap());
    let source = compiled.source("examples/PrivateClaim.lean").unwrap();
    serde_json::to_vec(&json!({
        "schemaVersion": 1, "compiledContractVerified": false,
        "build": {
            "sourceCommit": commit, "sourceTree": tree,
            "sourcePolicy": audit::SOURCE_POLICY, "nativePolicy": audit::NATIVE_POLICY,
        },
        "record": {
            "source": {"files": {"examples/PrivateClaim.lean": audit::hash(source)}},
            "artifacts": {
                "PrivateClaim.claim.zkir": digest(Role::Circuit),
                "PrivateClaim.claim.impact.json": digest(Role::Plan),
                "target-profile.json": digest(Role::Profile),
                "noctium.json": digest(Role::Metadata),
            },
        },
    }))
    .unwrap()
}

fn connect(endpoint: &str, policy: &NetworkPolicy) -> Node {
    let timeout = Duration::from_secs(30);
    Node::connect(endpoint, policy.clone(), timeout, 64 * 1024 * 1024, 100_000).unwrap()
}

fn unmeasured(audited: &Audit, repository: &Path, state: &Json) -> Specification {
    let [source_commit, source_tree] = revisions(repository);
    let policy = NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: noctium_runtime::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    };
    let (runtime_code_hash, metadata_sha256) =
        connect(&audited.endpoint, &policy).runtime_fingerprint();
    Specification {
        schema_version: 1,
        guarantee_version: audit::GUARANTEE.into(),
        authority_sha256: audit::hash(&audited.authority),
        source_commit,
        source_tree,
        compiler_digest: committed_compiler_digest(repository),
        entrypoint: "claim".into(),
        initialization: serde_json::from_value(state.clone()).unwrap(),
        policy,
        ledger_parameters_sha256: "0".repeat(64),
        ledger_parameters_block_hash: "0".repeat(64),
        ledger_parameters_height: 0,
        ledger_price_policy: "adaptive-fee-prices-v1".into(),
        srs_sha256: audit::hash(&audited.srs),
        native_toolchain_sha256: audit::hash(&audited.toolchain),
        runtime_code_hash,
        metadata_sha256,
    }
}

fn text(value: &Json, name: &str) -> String {
    value[name]
        .as_str()
        .unwrap_or_else(|| panic!("missing {name}"))
        .into()
}

struct Deployed {
    spec: Specification,
    manifest: String,
    record: PathBuf,
    call: Json,
    verified: Json,
}

fn deploy(audited: &Audit, compiled: &artifacts::VerifiedBundle) -> Deployed {
    let repository = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let (state, inputs) = claim();
    let mut spec = unmeasured(audited, repository, &state);
    let measured = audited.run(
        "measure-parameters",
        &spec,
        json!({"endpoint": audited.endpoint}),
    );
    spec.ledger_parameters_sha256 = text(&measured, "ledgerParametersSha256");
    spec.ledger_parameters_block_hash = text(&measured, "finalizedHash");
    spec.ledger_parameters_height = measured["height"].as_u64().unwrap();
    for (role, name) in [
        (Role::Circuit, "PrivateClaim.claim.zkir"),
        (Role::Plan, "PrivateClaim.claim.impact.json"),
        (Role::Metadata, "noctium.json"),
        (Role::Profile, "target-profile.json"),
    ] {
        audited.save(&format!("artifacts/{name}"), compiled.file(role).unwrap());
    }
    let prepared = audited.run(
        "prepare",
        &spec,
        json!({
            "auditedArtifacts": audited.work.join("artifacts"), "auditedSource": repository,
            "abi": repository.join("runtime/include/noctium_native.h"),
        }),
    );
    let manifest = text(&prepared, "manifestSha256");
    let private = deployment_config(&inputs).to_string();
    let record = audited.work.join("deployment.json");
    let call = audited.run(
        "execute",
        &spec,
        json!({
            "manifestSha256": manifest, "endpoint": audited.endpoint, "record": record,
            "privateConfig": audited.save("private.json", private),
            "journalDirectory": audited.work.join("journal"),
            "parameterCache": audited.parameter_cache,
            "publicDevelopmentGenesis": true, "approve": true,
        }),
    );
    let verified = audited.run(
        "verify",
        &spec,
        json!({
            "manifestSha256": manifest, "endpoint": audited.endpoint, "record": record,
            "recordSha256": call["deploymentRecordSha256"], "expectedAddress": call["address"],
        }),
    );
    Deployed {
        spec,
        manifest,
        record,
        call,
        verified,
    }
}

fn refuse_changed_material(
    audited: &Audit,
    deployed: &Deployed,
    bundle: &artifacts::VerifiedBundle,
    other: &[u8],
    refusals: &mut refusal::Refusals,
) {
    let chain_parameters = audited.chain_parameters();
    let qualify = |spec: &Specification, bundle: &artifacts::VerifiedBundle| {
        block_on(audit::qualify(
            spec,
            &audited.authority,
            bundle,
            &audited.srs,
            &audited.toolchain,
            &chain_parameters,
        ))
        .map(drop)
    };
    let source = b"-- independent wrong source\n";
    for (case, role, bytes, revision, reason) in [
        (
            "the verifier key of another circuit",
            Some(Role::VerifierKey),
            other,
            false,
            "independent_native_keygen_mismatch",
        ),
        (
            "another compiler digest",
            None,
            &[][..],
            true,
            "bundle_compiler_digest_mismatch",
        ),
        (
            "another source file",
            Some(Role::Source),
            &source[..],
            false,
            "audited_source_bytes_mismatch",
        ),
    ] {
        let name = case.replace(' ', "-");
        let (path, pin) = changed_bundle(&audited.work, &name, role, bytes, revision);
        let changed = artifacts::verify(&path, Some(&pin)).unwrap();
        refusals.add(case, qualify(&deployed.spec, &changed), reason);
    }
    let zeros = || "0".repeat(64);
    type Change = (&'static str, fn(&mut Specification, String), &'static str);
    let changes: [Change; 5] = [
        (
            "other proof parameters",
            |spec, zeros| spec.srs_sha256 = zeros,
            "InvalidParameters",
        ),
        (
            "other ledger parameters",
            |spec, zeros| spec.ledger_parameters_sha256 = zeros,
            "ledger_parameter_pin_mismatch",
        ),
        (
            "another source authority",
            |spec, zeros| spec.authority_sha256 = zeros,
            "external_authority_mismatch",
        ),
        (
            "another entrypoint",
            |spec, _| spec.entrypoint = "other".into(),
            "wrong_deployment_target",
        ),
        (
            "another target",
            |spec, _| spec.policy.profile = "other".into(),
            "Policy",
        ),
    ];
    for (case, change, reason) in changes {
        let mut spec = deployed.spec.clone();
        change(&mut spec, zeros());
        refusals.add(case, qualify(&spec, bundle), reason);
    }
}

fn refuse_changed_state(
    spec: &Specification,
    material: &audit::QualifiedMaterial<'_>,
    other: &[u8],
    refusals: &mut refusal::Refusals,
) {
    let native: ContractState<Db> = audit::decode(&material.initial_bytes().unwrap()).unwrap();
    let entry = EntryPointBuf(b"claim".to_vec());
    let installed = native.operations.get(&entry).unwrap();
    assert!(installed.v4_vk().is_some() && installed.v2_vk().is_none());
    let mut unrelated = native.clone();
    let mut state = spec.initialization.clone();
    state.insert("acceptedRoot".into(), json!("0"));
    unrelated.data = noctium_runtime::create_state(&material.plan, &state).unwrap();
    refusals.add(
        "another initial state",
        material.check_initial(&audit::encode(&unrelated).unwrap()),
        "initial_contract_state_mismatch",
    );
    let mut upgraded = native.clone();
    let replacement = ContractOperation::new(Some(audit::decode(other).unwrap()), None);
    upgraded.operations = upgraded.operations.insert(entry, replacement);
    let mut restored = native;
    restored.maintenance_authority.counter += 1;
    for (case, state) in [
        ("another key at the same address", upgraded),
        ("the same key after a maintenance update", restored),
    ] {
        refusals.add(
            case,
            material.check_revision(&audit::encode(&state).unwrap()),
            "deployed_operation_revision_changed",
        );
    }
}

fn refuse_changed_record(
    deployed: &Deployed,
    material: &audit::QualifiedMaterial<'_>,
    node: &Node,
    refusals: &mut refusal::Refusals,
) {
    let spec = &deployed.spec;
    let spec_bytes = serde_json::to_vec(spec).unwrap();
    let mut record: DeploymentRecord =
        serde_json::from_slice(&fs::read(&deployed.record).unwrap()).unwrap();
    let observe = |record: &DeploymentRecord, address: &str| {
        audit::observe_record(spec, &spec_bytes, material, record, address, node)
    };
    refusals.add(
        "another contract address",
        observe(&record, &"0".repeat(64)),
        "expected_address_mismatch",
    );
    let unchanged = record.deployment.receipt.contract_state.clone();
    let called = std::mem::replace(&mut record.call.receipt.contract_state, unchanged);
    refusals.add(
        "the state from before the call",
        observe(&record, &record.address),
        "call_state_mismatch",
    );
    record.call.receipt.contract_state = called;
    let quote = &mut record.deployment.funding_quote;
    let quoted = hex::decode(&quote.ledger_parameters_hex).unwrap();
    let mut parameters: ledger::structure::LedgerParameters = audit::decode(&quoted).unwrap();
    parameters.fee_prices.overall_price =
        parameters.fee_prices.overall_price + base_crypto::cost_model::FixedPoint::ONE;
    let forged = audit::encode(&parameters).unwrap();
    quote.ledger_parameters_hex = hex::encode(&forged);
    quote.ledger_parameters_sha256 = audit::hash(&forged);
    refusals.add(
        "a forged price quote with its own digest",
        observe(&record, &record.address),
        "funding_quote_history_mismatch",
    );
}

#[test]
fn an_uncertain_outcome_names_a_journal_that_could_not_record_it() {
    let message = |deadline| format!("{:#}", claim_deployment::uncertain_outcome(deadline));
    assert_eq!(
        message(Err(ClientError::Deadline)),
        "durable_attempt_outcome_uncertain"
    );
    assert_eq!(
        message(Err(ClientError::Persistence)),
        "deadline_not_recorded: noctium_client_Persistence: durable_attempt_outcome_uncertain"
    );
}

#[test]
#[ignore = "deploys and claims on a funded local node"]
fn actual_public_identity_join_rejects_refreshed_manifests_and_revision_mutants() {
    let work = PathBuf::from(setting("WORK"));
    fs::create_dir_all(&work).unwrap();
    let work = work.canonicalize().unwrap();
    let compiled = artifacts::verify(
        Path::new(&setting("COMPILED")),
        Some(&setting("COMPILED_SHA256")),
    )
    .unwrap();
    let k = noctium_runtime::load_circuit(compiled.file(Role::Circuit).unwrap())
        .map(|circuit| transient_crypto::proofs::Zkir::k(circuit.as_ir()))
        .unwrap();
    let parameter_cache = setting("PARAMETER_CACHE");
    let repository = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let audited = Audit {
        bundle: work.join("native-bundle"),
        endpoint: setting("NODE"),
        authority: authority(&compiled, &revisions(repository)),
        toolchain: compiled.file(Role::Toolchain).unwrap().to_vec(),
        srs: fs::read(Path::new(&parameter_cache).join(format!("bls_midnight_2p{k}"))).unwrap(),
        parameter_cache,
        work,
    };
    let deployed = deploy(&audited, &compiled);
    let bundle = artifacts::verify(&audited.bundle, Some(&deployed.manifest)).unwrap();
    let other = artifacts::verify(Path::new(&setting("OTHER")), Some(&setting("OTHER_SHA256")))
        .unwrap()
        .file(Role::VerifierKey)
        .unwrap()
        .to_vec();
    let material = block_on(audit::qualify(
        &deployed.spec,
        &audited.authority,
        &bundle,
        &audited.srs,
        &audited.toolchain,
        &audited.chain_parameters(),
    ))
    .unwrap();
    let node = connect(&audited.endpoint, &deployed.spec.policy);
    let snapshot = node.sync().unwrap();
    let mut refusals = refusal::Refusals::default();
    let mut elsewhere = deployed.spec.clone();
    elsewhere.policy.genesis = "0".repeat(64);
    refusals.add(
        "another network",
        material
            .check_live(&elsewhere, &snapshot, node.runtime_fingerprint())
            .map(drop),
        "Network",
    );
    refuse_changed_material(&audited, &deployed, &bundle, &other, &mut refusals);
    refuse_changed_state(&deployed.spec, &material, &other, &mut refusals);
    refuse_changed_record(&deployed, &material, &node, &mut refusals);
    println!(
        "{}",
        json!({
            "address": deployed.call["address"],
            "audit": deployed.verified,
            "specificationJson": serde_json::to_string(&deployed.spec).unwrap(),
            "materialSha256": deployed.manifest,
            "refused": refusals.reasons(),
        })
    );
}
