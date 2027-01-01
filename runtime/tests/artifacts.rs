#[path = "common/exact.rs"]
mod exact;
use futures::executor::block_on;
use midnight_proofs::utils::SerdeFormat;
use noctium_runtime::{
    artifacts::{self, ContractBundleSet, Manifest, Recipe, Role, Selection},
    load_circuit, profile,
    proof::{self, PreparedProof, TrustedParameters, WitnessContractTarget, WitnessTarget},
    witness_execution::Error,
};
use onchain_runtime::state::{ContractOperation, ContractState};
use rand::{
    Rng, SeedableRng,
    rngs::{OsRng, StdRng},
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};
use transient_crypto::proofs::{ParamsProverProvider, VerifierKey};

#[path = "common/bundles.rs"]
mod bundles;
use bundles::{
    Fixture, NATIVE_HEADER, assemble, parameters::TestParameters, rewrite_manifest,
    verifier_with_conditions,
};

#[test]
#[ignore = "requires the public proof parameters bls_midnight_2p9 in MIDNIGHT_PP"]
fn bundle_cli_reports_verified_manifest_digest_with_and_without_pin() {
    let fixture = Fixture::new();
    let recipe = fixture.recipe();
    let recipe_json = json!({
        "schemaVersion": recipe.schema_version,
        "compilerDigest": recipe.compiler_digest,
        "files": recipe.files.iter().map(|selection| json!({
            "role": selection.role,
            "name": selection.name,
            "input": selection.input,
        })).collect::<Vec<_>>(),
    });
    let recipe_path = fixture.path("recipe.json");
    fs::write(&recipe_path, serde_json::to_vec(&recipe_json).unwrap()).unwrap();
    let bundle_path = fixture.path("cli-bundle");
    let cli = env!("CARGO_BIN_EXE_noctium-bundle");
    let assembled = Command::new(cli)
        .arg("assemble")
        .arg(&recipe_path)
        .arg(&bundle_path)
        .output()
        .unwrap();
    assert!(
        assembled.status.success(),
        "{}",
        String::from_utf8_lossy(&assembled.stderr)
    );
    let assembled: Value = serde_json::from_slice(&assembled.stdout).unwrap();
    assert_eq!(assembled["status"], "assembled");
    let circuit = load_circuit(fs::read(fixture.path("entry.zkir")).unwrap().as_slice()).unwrap();
    assert_eq!(assembled["rows"], circuit.model().rows());
    let key_size =
        |report: &Value| ["entry", "k", "proverKeyBytes"].map(|name| report[name].clone());
    let expected = fixture_key_size();
    assert_eq!(key_size(&assembled), expected);

    let manifest_data = fs::read(bundle_path.join("manifest.json")).unwrap();
    let manifest: Manifest = serde_json::from_slice(&manifest_data).unwrap();
    assert_eq!(artifacts::manifest_bytes(&manifest).unwrap(), manifest_data);
    let independent_digest = hex::encode(Sha256::digest(&manifest_data));
    assert_eq!(assembled["manifestSha256"], independent_digest);

    for pin in [None, Some(independent_digest.as_str())] {
        let mut command = Command::new(cli);
        command.arg("verify").arg(&bundle_path);
        if let Some(pin) = pin {
            command.arg(pin);
        }
        let verified = command.output().unwrap();
        assert!(
            verified.status.success(),
            "{}",
            String::from_utf8_lossy(&verified.stderr)
        );
        let verified: Value = serde_json::from_slice(&verified.stdout).unwrap();
        assert_eq!(verified["status"], "verified");
        assert_eq!(verified["manifestSha256"], independent_digest);
        assert_eq!(verified["entries"], manifest.entries.len());
        assert_eq!(key_size(&verified), expected);
        assert_eq!(verified["externalManifestDigestChecked"], pin.is_some());
        assert_eq!(verified["semanticCorrespondenceProved"], false);
    }

    let wrong = Command::new(cli)
        .arg("verify")
        .arg(&bundle_path)
        .arg("0".repeat(64))
        .output()
        .unwrap();
    assert!(!wrong.status.success());
    assert!(wrong.stdout.is_empty());
    let error: Value = serde_json::from_slice(&wrong.stderr).unwrap();
    assert_eq!(error["error"]["code"], "manifest_digest_mismatch");
}

const CONTROL_TEXT_BYTES: usize = 8 * 1024 * 1024;

fn fixture_key_size() -> [Value; 3] {
    let fixture = Fixture::new();
    fixture.assemble("sized");
    let size = fixture.verified("sized").key_size().unwrap();
    [
        json!("Contract.call"),
        json!(9),
        json!(size.prover_key_bytes),
    ]
}

fn witness_recipe(fixture: &Fixture) -> Recipe {
    write_witness_metadata(fixture);
    witness_selections(fixture)
}

fn write_witness_metadata(fixture: &Fixture) {
    let relation: serde_json::Value =
        serde_json::from_slice(&fs::read(fixture.path("entry.zkir")).unwrap()).unwrap();
    let binding = json!({
        "schemaVersion":1,"kind":"typed-witness-bindings","circuitName":"relation","sourceExport":"main",
        "target":{"kind":"entrypoint","contractName":"Contract","entrypoint":"call",
            "nativeCircuitFile":"Contract.call.zkir","targetProfile":profile::NAME},
        "types":[],"signatures":[],"inputBindings":[],"circuitInputs":[],"circuitOutputs":[],"calls":[],
        "nativeRelation":relation
    });
    write_witness_pair(fixture, &binding);
    let mut metadata: serde_json::Value =
        serde_json::from_slice(&fs::read(fixture.path("noctium.json")).unwrap()).unwrap();
    metadata["hostWitnessPlans"] = json!([{"circuit":"relation","bindingFile":"Contract.call.witness.json",
        "controlFile":"Contract.call.witness.control.json","target":"entrypoint","contract":"Contract",
        "entrypoint":"call","nativeWitnessQualified":false}]);
    metadata["artifacts"] = fixture.inventory(&["call"]);
    metadata["artifacts"].as_array_mut().unwrap().extend([
        json!({"file":"Contract.call.witness.json","role":"witness"}),
        json!({"file":"Contract.call.witness.control.json","role":"witness"}),
    ]);
    fs::write(fixture.path("noctium.json"), metadata.to_string()).unwrap();
}

fn witness_selections(fixture: &Fixture) -> Recipe {
    let mut recipe = fixture.recipe();
    recipe.files.push(fixture.selection(
        Role::WitnessBinding,
        "Contract.call.witness.json",
        "call.witness.json",
    ));
    recipe.files.push(fixture.selection(
        Role::WitnessControl,
        "Contract.call.witness.control.json",
        "call.witness.control.json",
    ));
    recipe
}

fn selected_rust_recipe(fixture: &Fixture, include_rust: bool) -> Recipe {
    let contract = "NoctiumExamples.PrivateStateCounter";
    let entrypoint = "advance";
    let prefix = format!("{contract}.{entrypoint}");
    let mut recipe = fixture.recipe();
    for selection in &mut recipe.files {
        match selection.role {
            Role::Circuit => {
                selection.name = format!("{prefix}.zkir");
                selection.input = fixture.path("entry.zkir");
            }
            Role::Plan => {
                selection.name = format!("{prefix}.impact.json");
                selection.input = fixture.path("entry.impact.json");
            }
            _ => {}
        }
    }
    recipe.files.push(fixture.selection(
        Role::WitnessBinding,
        &format!("{prefix}.witness.json"),
        "call.witness.json",
    ));
    recipe.files.push(fixture.selection(
        Role::WitnessControl,
        &format!("{prefix}.witness.control.json"),
        "call.witness.control.json",
    ));
    if include_rust {
        recipe.files.push(fixture.selection(
            Role::RustBinding,
            &format!("{prefix}.rs"),
            &format!("{prefix}.rs"),
        ));
    }
    recipe
}

fn rust_binding_recipe(fixture: &Fixture) -> Recipe {
    const CIRCUIT: &[u8] = include_bytes!(
        "fixtures/private-authoring/321/NoctiumExamples.PrivateStateCounter.advance.zkir"
    );
    const PLAN: &[u8] = include_bytes!(
        "fixtures/private-authoring/321/NoctiumExamples.PrivateStateCounter.advance.impact.json"
    );
    const CONTROL: &[u8] = include_bytes!(
        "fixtures/private-authoring/321/NoctiumExamples.PrivateStateCounter.advance.witness.control.json"
    );
    const RUST: &[u8] = include_bytes!(
        "fixtures/private-authoring/321/bindings/rust/NoctiumExamples.PrivateStateCounter.advance.rs"
    );
    let control: Value = serde_json::from_slice(CONTROL).unwrap();
    let mut plan: Value = serde_json::from_slice(PLAN).unwrap();
    plan["circuit"].as_object_mut().unwrap().remove("file");
    let mut plan_bytes = serde_json::to_vec(&plan).unwrap();
    plan_bytes.push(b'\n');
    fs::write(fixture.path("entry.zkir"), CIRCUIT).unwrap();
    fs::write(fixture.path("entry.impact.json"), &plan_bytes).unwrap();
    fs::write(
        fixture.path("call.witness.json"),
        control["binding"].as_str().unwrap().as_bytes(),
    )
    .unwrap();
    fs::write(fixture.path("call.witness.control.json"), CONTROL).unwrap();
    fs::write(
        fixture.path("NoctiumExamples.PrivateStateCounter.advance.rs"),
        RUST,
    )
    .unwrap();

    let contract = "NoctiumExamples.PrivateStateCounter";
    let entrypoint = "advance";
    let prefix = format!("{contract}.{entrypoint}");
    let mut metadata_entrypoint = json!({
        "name": entrypoint,
        "circuit": plan["circuit"]["name"],
        "nativeCircuitFile": plan["nativeCircuitFile"],
        "nativePlanFile": format!("{prefix}.impact.json"),
        "nativeCircuitQualified": false,
        "nativePlanSha256": artifacts::digest(&plan_bytes),
        "nativeCircuitSha256": artifacts::digest(CIRCUIT)
    });
    for field in ["callInputs", "returns", "returnViews"] {
        if let Some(value) = plan.get(field) {
            metadata_entrypoint[field] = value.clone();
        }
    }
    let mut metadata_contract = json!({
        "name": contract,
        "state": plan["state"],
        "entrypoints": [metadata_entrypoint]
    });
    if let Some(constructor) = plan.get("constructor") {
        metadata_contract["constructor"] = constructor.clone();
    }
    let metadata = json!({
        "schemaVersion": 4,
        "stateLayout": noctium_runtime::state_layout::supported_json(),
        "roles": ["ledger", "witness", "rustBinding"],
        "target": noctium_runtime::profile::NAME,
        "targetProfile": noctium_runtime::profile::target_json(),
        "qualification": "unqualified-relation-and-state-description",
        "deployable": false,
        "contracts": [metadata_contract],
        "circuits": [],
        "hostWitnessPlans": [{
            "circuit": plan["circuit"]["name"],
            "bindingFile": format!("{prefix}.witness.json"),
            "controlFile": format!("{prefix}.witness.control.json"),
            "target": "entrypoint",
            "contract": contract,
            "entrypoint": entrypoint,
            "nativeWitnessQualified": false
        }],
        "artifacts": [
            {"file":format!("{prefix}.zkir"),"role":"ledger"},
            {"file":format!("{prefix}.impact.json"),"role":"ledger"},
            {"file":format!("{prefix}.witness.json"),"role":"witness"},
            {"file":format!("{prefix}.witness.control.json"),"role":"witness"},
            {"file":format!("bindings/rust/{prefix}.rs"),"role":"rustBinding","sha256":artifacts::digest(RUST)}
        ]
    });
    fs::write(fixture.path("noctium.json"), metadata.to_string()).unwrap();
    selected_rust_recipe(fixture, true)
}

fn write_witness_pair(fixture: &Fixture, binding: &serde_json::Value) {
    let text = serde_json::to_string(binding).unwrap();
    fs::write(fixture.path("call.witness.json"), &text).unwrap();
    fs::write(
        fixture.path("call.witness.control.json"),
        json!({
            "schemaVersion":2,"kind":"host-control","mode":"native","binding":text,"name":"main",
            "types":[],"witnesses":[],"inputs":[],"functions":[{"id":"f","name":"main",
                "parameters":[],"resultType":"Unit","body":[{"tag":"return","value":null}]}],
            "entry":"f","limits":{"maxSteps":1000}
        })
        .to_string(),
    )
    .unwrap();
}

#[test]
fn retained_typed_witness_pair_is_selected_and_checked() {
    let fixture = Fixture::new();
    let recipe = witness_recipe(&fixture);
    let manifest = assemble(recipe, &fixture.path("typed")).unwrap();
    let manifest_bytes = fs::read(fixture.path("typed/manifest.json")).unwrap();
    use sha2::{Digest, Sha256};
    let digest = hex::encode(Sha256::digest(&manifest_bytes));
    let bundle = artifacts::verify(&fixture.path("typed"), Some(&digest)).unwrap();
    assert_eq!(
        bundle.file(Role::WitnessBinding).unwrap(),
        fs::read(fixture.path("call.witness.json")).unwrap()
    );
    assert_eq!(
        bundle.file(Role::WitnessControl).unwrap(),
        fs::read(fixture.path("call.witness.control.json")).unwrap()
    );
    assert_eq!(manifest.entries.last().unwrap().role, Role::WitnessControl);
}

#[test]
fn selected_compiler_inventory_binds_ledger_and_witness_files() {
    let fixture = Fixture::new();
    write_witness_metadata(&fixture);
    let assemble = |name: &str| assemble(witness_selections(&fixture), &fixture.path(name));
    let metadata_path = fixture.path("noctium.json");
    let plan_path = fixture.path("entry.impact.json");
    let mut metadata: Value = serde_json::from_slice(&fs::read(&metadata_path).unwrap()).unwrap();
    let mut plan: Value = serde_json::from_slice(&fs::read(&plan_path).unwrap()).unwrap();
    plan["circuit"].as_object_mut().unwrap().remove("file");
    let plan_text = format!("{plan}\n");
    fs::write(&plan_path, &plan_text).unwrap();
    metadata["roles"] = json!(["ledger", "witness"]);
    metadata["artifacts"]
        .as_array_mut()
        .unwrap()
        .retain(|row| row["role"] != "standalone");
    metadata["circuits"] = json!([]);
    metadata["contracts"][0]["entrypoints"][0]["nativePlanSha256"] =
        json!(artifacts::digest(plan_text.as_bytes()));
    fs::write(&metadata_path, metadata.to_string()).unwrap();
    assemble("selected").unwrap();

    fs::write(&plan_path, format!("{plan_text}\n")).unwrap();
    assert_eq!(failure(assemble("wrong-plan")), "plan_mismatch");
    fs::write(&plan_path, plan_text).unwrap();

    // Without the standalone role the plan alone holds the circuit schema.
    let mut repeated = metadata.clone();
    repeated["circuits"] = json!([plan["circuit"]]);
    fs::write(&metadata_path, repeated.to_string()).unwrap();
    assert_eq!(failure(assemble("repeated-schema")), "plan_mismatch");

    metadata["roles"] = json!(["ledger", "standalone", "witness"]);
    metadata["artifacts"][0]["role"] = json!("standalone");
    fs::write(metadata_path, metadata.to_string()).unwrap();
    let error = assemble("wrong-role").unwrap_err();
    assert_eq!(
        error.message,
        "selected artifact differs from the compiler inventory"
    );
}

#[test]
fn rust_binding_payload_matches_exact_inventory_bytes_and_selected_control() {
    let fixture = Fixture::new();
    let recipe = rust_binding_recipe(&fixture);
    let assembled = assemble(recipe, &fixture.path("rust-binding"));
    let manifest = assembled.unwrap();
    let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
    let bundle = artifacts::verify(&fixture.path("rust-binding"), Some(&pin)).unwrap();
    assert_eq!(
        bundle.file(Role::RustBinding).unwrap(),
        include_bytes!(
            "fixtures/private-authoring/321/bindings/rust/NoctiumExamples.PrivateStateCounter.advance.rs"
        )
    );

    fs::write(
        fixture.path("NoctiumExamples.PrivateStateCounter.advance.rs"),
        b"pub fn stale_witness() {}\n",
    )
    .unwrap();
    let stale_recipe = selected_rust_recipe(&fixture, true);
    assert_eq!(
        failure(assemble(stale_recipe, &fixture.path("stale-rust-binding"))),
        "plan_mismatch"
    );

    // The inventory names a digest for every module, also when the bundle leaves the module out.
    let unused = Fixture::new();
    let recipe = || selected_rust_recipe(&unused, false);
    rust_binding_recipe(&unused);
    assemble(recipe(), &unused.path("no-rust-module")).unwrap();
    let metadata_path = unused.path("noctium.json");
    let mut metadata: Value = serde_json::from_slice(&fs::read(&metadata_path).unwrap()).unwrap();
    metadata["artifacts"][4]
        .as_object_mut()
        .unwrap()
        .remove("sha256");
    fs::write(metadata_path, metadata.to_string()).unwrap();
    assert_eq!(
        failure(assemble(recipe(), &unused.path("no-digest"))),
        "unsupported_schema"
    );
}

#[test]
fn missing_unreferenced_or_mismatched_witness_pair_rejects() {
    let fixture = Fixture::new();
    let mut recipe = witness_recipe(&fixture);
    recipe
        .files
        .retain(|selection| selection.role != Role::WitnessBinding);
    assert_eq!(
        failure(assemble(recipe, &fixture.path("missing"))),
        "missing_role"
    );

    let recipe = witness_recipe(&fixture);
    let mut metadata: serde_json::Value =
        serde_json::from_slice(&fs::read(fixture.path("noctium.json")).unwrap()).unwrap();
    metadata.as_object_mut().unwrap().remove("hostWitnessPlans");
    fs::write(fixture.path("noctium.json"), metadata.to_string()).unwrap();
    assert_eq!(
        failure(assemble(recipe, &fixture.path("unreferenced"))),
        "plan_mismatch"
    );

    for (index, mutation) in ["relation", "input", "target", "unknown"]
        .into_iter()
        .enumerate()
    {
        let recipe = witness_recipe(&fixture);
        let mut binding: serde_json::Value =
            serde_json::from_slice(&fs::read(fixture.path("call.witness.json")).unwrap()).unwrap();
        match mutation {
            "relation" => binding["nativeRelation"]["do_communications_commitment"] = json!(false),
            "input" => {
                binding["circuitInputs"] =
                    json!([{"name":"forged","type":"Native","visibility":"private"}])
            }
            "target" => binding["target"]["entrypoint"] = json!("different"),
            _ => binding["unknown"] = json!(true),
        }
        write_witness_pair(&fixture, &binding);
        assert_eq!(
            failure(assemble(recipe, &fixture.path(&format!("mutated-{index}")))),
            "plan_mismatch"
        );
    }
}

#[test]
fn typed_witness_role_bounds_apply_before_json_parse() {
    let fixture = Fixture::new();
    let recipe = witness_recipe(&fixture);
    fs::write(fixture.path("call.witness.json"), vec![b' '; 524_289]).unwrap();
    assert_eq!(
        failure(assemble(recipe, &fixture.path("oversize-binding"))),
        "limit_exceeded"
    );
    let recipe = witness_recipe(&fixture);
    fs::write(
        fixture.path("call.witness.control.json"),
        vec![b' '; CONTROL_TEXT_BYTES + 1],
    )
    .unwrap();
    assert_eq!(
        failure(assemble(recipe, &fixture.path("oversize-control"))),
        "limit_exceeded"
    );
}

#[test]
fn a_control_text_of_8_mib_is_bundled() {
    let fixture = Fixture::new();
    let recipe = witness_recipe(&fixture);
    let file = fixture.path("call.witness.control.json");
    let mut text = fs::read(&file).unwrap();
    text.resize(CONTROL_TEXT_BYTES, b' ');
    fs::write(&file, &text).unwrap();
    assemble(recipe, &fixture.path("long-control")).unwrap();
    let bundle = artifacts::verify(&fixture.path("long-control"), None).unwrap();
    assert_eq!(bundle.file(Role::WitnessControl).unwrap(), text);
}
fn failure<T>(result: artifacts::Result<T>) -> String {
    match result {
        Ok(_) => panic!("expected rejection"),
        Err(error) => error.code.into(),
    }
}
#[test]
fn assembly_is_canonical_order_independent_and_retains_verified_bytes() {
    let fixture = Fixture::new();
    let first = fixture.assemble("first");
    let mut recipe = fixture.recipe();
    recipe.files.reverse();
    let second = assemble(recipe, &fixture.path("second")).unwrap();
    assert_eq!(first, second);
    assert_eq!(
        fs::read(fixture.path("first/manifest.json")).unwrap(),
        fs::read(fixture.path("second/manifest.json")).unwrap()
    );
    let bytes = artifacts::manifest_bytes(&first).unwrap();
    assert!(
        !String::from_utf8(bytes.clone())
            .unwrap()
            .contains("/private/")
    );
    let bundle =
        artifacts::verify(&fixture.path("first"), Some(&artifacts::digest(&bytes))).unwrap();
    assert!(
        !String::from_utf8(bundle.file(Role::Toolchain).unwrap().to_vec())
            .unwrap()
            .contains("/private/local")
    );
    fs::write(
        fixture.path("first/source/examples/Contract.lean"),
        "changed later",
    )
    .unwrap();
    assert_eq!(
        bundle.source("examples/Contract.lean").unwrap(),
        b"import Noctium\n"
    );
    assert_eq!(
        failure(assemble(fixture.recipe(), &fixture.path("first"))),
        "destination_exists"
    );
}

#[test]
fn memory_bundle_checks_manifest_before_reading_payloads() {
    let fixture = Fixture::new();
    let manifest = fixture.assemble("bundle");
    let bytes = artifacts::manifest_bytes(&manifest).unwrap();
    let pin = artifacts::digest(&bytes);
    let count = manifest.entries.len();
    for (expected, actual_count, code) in [
        ("0".repeat(64), count, "manifest_digest_mismatch"),
        (pin.clone(), count - 1, "unexpected_file"),
    ] {
        assert_eq!(
            failure(artifacts::verify_memory(
                &bytes,
                &expected,
                actual_count,
                |_, _| { panic!("untrusted payload read") },
            )),
            code
        );
    }
    let bundle = artifacts::verify_memory(&bytes, &pin, count, |index, size| {
        let file = fs::read(fixture.path("bundle").join(&manifest.entries[index].path)).unwrap();
        assert_eq!(file.len(), size);
        Some(file)
    })
    .unwrap();
    assert_eq!(bundle.authenticated_manifest_sha256(), Some(pin.as_str()));
    assert_eq!(bundle.manifest(), &manifest);
}

#[test]
fn every_payload_role_rejects_same_length_tampering() {
    let fixture = Fixture::new();
    let manifest = fixture.assemble("bundle");
    for entry in &manifest.entries {
        let path = fixture.path("bundle").join(&entry.path);
        let original = fs::read(&path).unwrap();
        let mut changed = original.clone();
        changed[0] ^= 1;
        fs::write(&path, changed).unwrap();
        assert_eq!(
            failure(artifacts::verify(&fixture.path("bundle"), None)),
            "digest_mismatch",
            "{:?}",
            entry.role
        );
        fs::write(path, original).unwrap();
    }
}

#[test]
fn unsupported_profiles_releases_and_plan_associations_reject() {
    let fixture = Fixture::new();
    let original = fs::read(fixture.path("target.json")).unwrap();
    let mut profile: serde_json::Value = serde_json::from_slice(&original).unwrap();
    profile["zkir"] = json!("other");
    fs::write(fixture.path("target.json"), profile.to_string()).unwrap();
    assert_eq!(
        failure(assemble(fixture.recipe(), &fixture.path("bad-profile"))),
        "profile_mismatch"
    );
    assert!(!fixture.path("bad-profile").exists());
    fs::write(fixture.path("target.json"), original).unwrap();
    let mut plan: serde_json::Value =
        serde_json::from_slice(&fs::read(fixture.path("entry.impact.json")).unwrap()).unwrap();
    plan["nativeCircuitFile"] = json!("Other.call.zkir");
    fs::write(fixture.path("entry.impact.json"), plan.to_string()).unwrap();
    assert_eq!(
        failure(assemble(fixture.recipe(), &fixture.path("bad-plan"))),
        "plan_mismatch"
    );
}

#[test]
fn private_material_traversal_duplicate_roles_and_missing_roles_reject() {
    let fixture = Fixture::new();
    let mut recipe = fixture.recipe();
    recipe.files[0].name = "../outside.lean".into();
    assert_eq!(
        failure(assemble(recipe, &fixture.path("escape"))),
        "unsafe_path"
    );
    let mut recipe = fixture.recipe();
    recipe.files[0].name = "/absolute.lean".into();
    assert_eq!(
        failure(assemble(recipe, &fixture.path("absolute"))),
        "unsafe_path"
    );
    let mut recipe = fixture.recipe();
    recipe.files[0].name = "directory\\outside.lean".into();
    assert_eq!(
        failure(assemble(recipe, &fixture.path("backslash"))),
        "unsafe_path"
    );
    for name in [
        "runtime-config.json",
        "claim-witness.json",
        "private-state.json",
        "checker-preimage.json",
    ] {
        fs::write(fixture.path(name), "private").unwrap();
        let mut recipe = fixture.recipe();
        recipe.files[0].input = fixture.path(name);
        assert_eq!(
            failure(assemble(recipe, &fixture.path("private"))),
            "private_artifact"
        );
    }
    fs::write(fixture.path("inputs.json"), "private").unwrap();
    let mut recipe = fixture.recipe();
    recipe.files[0].input = fixture.path("inputs.json");
    assert_eq!(
        failure(assemble(recipe, &fixture.path("mislabeled-json"))),
        "invalid_role"
    );
    let mut recipe = fixture.recipe();
    recipe
        .files
        .push(fixture.selection(Role::Circuit, "Other.call.zkir", "entry.zkir"));
    assert_eq!(
        failure(assemble(recipe, &fixture.path("duplicate"))),
        "duplicate_role"
    );
    let mut recipe = fixture.recipe();
    recipe.files.pop();
    assert_eq!(
        failure(assemble(recipe, &fixture.path("missing"))),
        "missing_role"
    );
    let mut recipe = fixture.recipe();
    recipe.files.push(fixture.selection(
        Role::Source,
        "examples/Contract.lean/Child.lean",
        "Contract.lean",
    ));
    assert_eq!(
        failure(assemble(recipe, &fixture.path("prefix-conflict"))),
        "duplicate_path"
    );
    let mut recipe = fixture.recipe();
    recipe
        .files
        .push(fixture.selection(Role::Source, "examples/contract.lean", "Contract.lean"));
    assert_eq!(
        failure(assemble(recipe, &fixture.path("case-conflict"))),
        "duplicate_path"
    );
}

#[test]
fn shared_directory_prefixes_require_consistent_casing_before_writing() {
    let fixture = Fixture::new();
    for (first, second, destination) in [
        ("Foo/A.lean", "foo/B.lean", "root-case-alias"),
        ("Foo/Bar/A.lean", "Foo/bar/B.lean", "nested-case-alias"),
        ("Source/A.lean", "source/B.lean", "source-case-alias"),
    ] {
        let mut recipe = fixture.recipe();
        recipe.files[0].name = first.into();
        recipe
            .files
            .push(fixture.selection(Role::Source, second, "Contract.lean"));
        assert_eq!(
            failure(assemble(recipe, &fixture.path(destination))),
            "duplicate_path"
        );
        assert!(
            !fixture.path(destination).exists(),
            "conflict must reject before creating output"
        );
    }
    let mut recipe = fixture.recipe();
    recipe.files[0].name = "Foo/A.lean".into();
    recipe
        .files
        .push(fixture.selection(Role::Source, "Foo/B.lean", "Contract.lean"));
    assemble(recipe, &fixture.path("consistent-prefix")).unwrap();
    assert!(artifacts::verify(&fixture.path("consistent-prefix"), None).is_ok());
}

#[test]
fn unicode_logical_names_reject_before_filesystem_normalization() {
    let fixture = Fixture::new();
    let mut recipe = fixture.recipe();
    recipe.files[0].name = "é/A.lean".into();
    recipe
        .files
        .push(fixture.selection(Role::Source, "e\u{301}/B.lean", "Contract.lean"));
    assert_eq!(
        failure(assemble(recipe, &fixture.path("normalization-alias"))),
        "unsupported_name"
    );
    assert!(!fixture.path("normalization-alias").exists());

    // The portable logical label does not restrict physical input names or source contents.
    fs::write(fixture.path("é.lean"), "def café := 1\n").unwrap();
    let mut recipe = fixture.recipe();
    recipe.files[0].input = fixture.path("é.lean");
    assemble(recipe, &fixture.path("unicode-input")).unwrap();
    let bundle = artifacts::verify(&fixture.path("unicode-input"), None).unwrap();
    assert_eq!(
        bundle.source("examples/Contract.lean").unwrap(),
        "def café := 1\n".as_bytes()
    );
}

#[test]
fn private_values_in_unknown_plan_fields_and_wrong_native_source_pin_reject() {
    let fixture = Fixture::new();
    let original = fs::read(fixture.path("entry.impact.json")).unwrap();
    let mut plan: serde_json::Value = serde_json::from_slice(&original).unwrap();
    plan["witnessValues"] = json!({"secret":"42"});
    fs::write(fixture.path("entry.impact.json"), plan.to_string()).unwrap();
    assert_eq!(
        failure(assemble(fixture.recipe(), &fixture.path("private-plan"))),
        "unsupported_schema"
    );
    fs::write(fixture.path("entry.impact.json"), original).unwrap();
    let mut provenance: serde_json::Value =
        serde_json::from_slice(&fs::read(fixture.path("tool.json")).unwrap()).unwrap();
    provenance["revision"] = json!("0".repeat(40));
    fs::write(fixture.path("tool.json"), provenance.to_string()).unwrap();
    assert_eq!(
        failure(assemble(fixture.recipe(), &fixture.path("wrong-tool"))),
        "profile_mismatch"
    );
}

#[test]
fn a_bundle_refuses_keys_made_from_another_circuit() {
    let fixture = Fixture::new();
    fixture.assemble("weaker");
    let mut circuit = fixture.json("entry.zkir");
    circuit["instructions"] = json!([{"op": "assert", "cond": "0x01"}]);
    fs::write(fixture.path("entry.zkir"), circuit.to_string()).unwrap();
    fixture.record("call", "entry.impact.json", "entry.zkir");
    let own = fixture.assemble("bundle");
    let bundle = fixture.path("bundle");
    let pinned = |manifest: &Manifest| {
        rewrite_manifest(&bundle, manifest);
        let pin = artifacts::digest(&artifacts::manifest_bytes(manifest).unwrap());
        artifacts::verify(&bundle, Some(&pin)).unwrap()
    };
    for (role, reason) in [
        (
            Role::VerifierKey,
            "verifier key was not made from this circuit",
        ),
        (Role::ProverKey, "prover key was not made from this circuit"),
    ] {
        let mut manifest = own.clone();
        let entry = manifest
            .entries
            .iter_mut()
            .find(|entry| entry.role == role)
            .unwrap();
        let path = bundle.join(&entry.path);
        let kept = fs::read(&path).unwrap();
        let foreign = fs::read(fixture.path("weaker").join(&entry.path)).unwrap();
        assert_ne!(kept, foreign);
        entry.sha256 = artifacts::digest(&foreign);
        entry.size = foreign.len() as u64;
        fs::write(&path, foreign).unwrap();
        let verified = pinned(&manifest);
        for _ in 0..2 {
            let error = verified.check_keys(&TestParameters).unwrap_err();
            assert_eq!(
                (error.code, error.message.as_str()),
                ("key_mismatch", reason)
            );
        }
        fs::write(&path, kept).unwrap();
    }
    pinned(&own).check_keys(&TestParameters).unwrap();
}

fn k9_parameters() -> TrustedParameters {
    let mut bytes = Vec::new();
    let parameters = block_on(TestParameters.get_params(9)).unwrap();
    parameters
        .0
        .write(&mut bytes, SerdeFormat::RawBytes)
        .unwrap();
    TrustedParameters::from_bytes(&bytes, 9, &artifacts::digest(&bytes)).unwrap()
}

#[test]
fn a_deployed_key_in_an_older_slot_refuses_the_bundle() {
    let fixture = Fixture::new();
    let parameters = k9_parameters();
    let full = fixture.assemble("full");
    let directory = fixture.path("without-prover-key");
    artifacts::assemble_without_prover_key(fixture.recipe(), &parameters, &directory).unwrap();
    let pin = artifacts::digest(&artifacts::manifest_bytes(&full).unwrap());
    let key = fs::read(fixture.path("full/keys/entrypoint.verifier")).unwrap();
    let key: VerifierKey = serialize::tagged_deserialize(key.as_slice()).unwrap();
    let deployed = |operation| {
        let mut state = ContractState::<noctium_runtime::Db>::default();
        state.operations = state.operations.insert(b"call"[..].into(), operation);
        artifacts::verify_and_regenerate(&directory, &pin, &state, &parameters)
    };
    let current = ContractOperation::new(Some(key.clone()), None);
    let regenerated = deployed(current.clone()).unwrap();
    assert_eq!(
        regenerated.file(Role::ProverKey).unwrap(),
        fs::read(fixture.path("full/keys/entrypoint.prover")).unwrap()
    );
    let mut beside = current;
    beside.v3 = Some(StdRng::seed_from_u64(1).r#gen()); // old ledger form, refused
    assert_eq!(failure(deployed(beside.clone())), "regeneration_failed");
    let mut alone = beside;
    alone.v4 = None;
    assert_eq!(failure(deployed(alone)), "regeneration_failed");
}

#[test]
fn a_replaced_apply_verifier_refuses_the_bundle_of_the_deployed_contract() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("apply", 2)]);
    let parameters = k9_parameters();
    let directory = fixture.path("without-prover-key");
    let recipe = fixture.operation_recipe("apply", &"c".repeat(64));
    artifacts::assemble_without_prover_key(recipe, &parameters, &directory).unwrap();
    let pin = artifacts::digest(&fs::read(directory.join("manifest.json")).unwrap());
    let deployed = |conditions| {
        let verifier = verifier_with_conditions(conditions);
        let verifier = serialize::tagged_deserialize(verifier.as_slice()).unwrap();
        let mut state = ContractState::<noctium_runtime::Db>::default();
        let operation = ContractOperation::new(Some(verifier), None);
        state.operations = state.operations.insert(b"apply"[..].into(), operation);
        artifacts::verify_and_regenerate(&directory, &pin, &state, &parameters)
    };
    deployed(2).unwrap();
    let refused = deployed(1).err().unwrap();
    assert_eq!(
        (refused.code, refused.message.as_str()),
        (
            "regeneration_failed",
            "the deployed contract does not hold the verifier key of this bundle"
        )
    );
}

#[test]
fn a_prover_key_is_not_made_again_for_the_key_of_another_circuit() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2)]);
    let parameters = k9_parameters();
    let directory = fixture.path("without-prover-key");
    let recipe = fixture.operation_recipe("call", &"c".repeat(64));
    artifacts::assemble_without_prover_key(recipe, &parameters, &directory).unwrap();
    for (bundled, deployed, reason) in [
        (2, 2, None),
        (1, 1, Some("key_mismatch")),
        (2, 1, Some("regeneration_failed")),
    ] {
        fixture.use_verifier_of("without-prover-key", bundled);
        let pin = artifacts::digest(&fs::read(directory.join("manifest.json")).unwrap());
        let verifier = verifier_with_conditions(deployed);
        let verifier = serialize::tagged_deserialize(verifier.as_slice()).unwrap();
        let mut state = ContractState::<noctium_runtime::Db>::default();
        let operation = ContractOperation::new(Some(verifier), None);
        state.operations = state.operations.insert(b"call"[..].into(), operation);
        let bundle = artifacts::verify_and_regenerate(&directory, &pin, &state, &parameters);
        assert_eq!(bundle.err().map(|error| error.code), reason);
    }
}

#[test]
fn a_witness_target_refuses_the_key_of_another_circuit() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2)]);
    let parameters = k9_parameters();
    for (conditions, error) in [
        (2, proof::Error::InvalidArtifacts),
        (1, proof::Error::KeyMismatch),
    ] {
        fixture.use_verifier_of("call", conditions);
        let target = WitnessTarget::from_state_config(
            &fixture.verified("call"),
            br#"{"state":{}}"#,
            &parameters,
            2_000_000_000,
            &mut OsRng,
        );
        assert_eq!(target.err(), Some(error));
    }
}

#[test]
fn a_target_releases_no_deployment_before_its_keys_are_checked() {
    let fixture = Fixture::new();
    let weaker = fixture.assemble("weaker");
    let mut circuit = fixture.json("entry.zkir");
    circuit["instructions"] = json!([{"op": "assert", "cond": "0x01"}]);
    fs::write(fixture.path("entry.zkir"), circuit.to_string()).unwrap();
    fixture.record("call", "entry.impact.json", "entry.zkir");
    let own = fixture.assemble("bundle");
    let bundle = fixture.path("bundle");
    let mut foreign = own.clone();
    let entry = |manifest: &Manifest| {
        let found = manifest
            .entries
            .iter()
            .position(|entry| entry.role == Role::VerifierKey);
        found.unwrap()
    };
    foreign.entries[entry(&own)] = weaker.entries[entry(&weaker)].clone();
    let key = Path::new("keys/entrypoint.verifier");
    let own_key = fs::read(bundle.join(key)).unwrap();
    let weaker_key = fs::read(fixture.path("weaker").join(key)).unwrap();

    for (manifest, key_bytes, released) in [(&own, own_key, true), (&foreign, weaker_key, false)] {
        fs::write(bundle.join(key), key_bytes).unwrap();
        rewrite_manifest(&bundle, manifest);
        let pin = artifacts::digest(&artifacts::manifest_bytes(manifest).unwrap());
        let verified = artifacts::verify(&bundle, Some(&pin)).unwrap();
        let call = PreparedProof::from_config(
            &verified,
            br#"{"inputs":{},"state":{}}"#,
            &ledger::structure::INITIAL_PARAMETERS,
            2_000_000_000,
            &mut OsRng,
        );
        assert_eq!(call.err(), Some(proof::Error::KeysNotChecked));
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![verified]).unwrap(),
            br#"{"state":{}}"#,
            2_000_000_000,
            &mut OsRng,
        )
        .unwrap();
        let deploy = || {
            target
                .start_deployment_client("call", b"", b"")
                .err()
                .unwrap()
        };
        assert_eq!(deploy(), Error::Proof(proof::Error::KeysNotChecked));
        let checked = target
            .check_keys(&TestParameters)
            .map_err(|error| error.code);
        if released {
            assert_eq!(checked, Ok(()));
            assert_eq!(deploy(), Error::InvalidClientDescriptor);
        } else {
            assert_eq!(checked, Err("key_mismatch"));
            assert_eq!(deploy(), Error::Proof(proof::Error::KeysNotChecked));
        }
    }
}

#[test]
fn a_recipe_cannot_select_a_key() {
    let fixture = Fixture::new();
    for (role, name) in [
        (Role::ProverKey, "entrypoint.prover"),
        (Role::VerifierKey, "entrypoint.verifier"),
    ] {
        fs::write(fixture.path(name), b"a key from elsewhere").unwrap();
        let mut recipe = fixture.recipe();
        recipe.files.push(fixture.selection(role, name, name));
        assert_eq!(
            failure(assemble(recipe, &fixture.path("bundle"))),
            "selected_key"
        );
        assert!(!fixture.path("bundle").exists());
    }
}

/// A bundle with the right plan and a weaker circuit used to verify. With the keys of that circuit,
/// a new deployment then proved a false claim, whatever the plan said.
#[test]
fn a_bundle_holds_only_the_plan_and_circuit_in_the_compiler_record() {
    let fixture = Fixture::new();
    let recorded = fixture.json("entry.zkir");
    let with = |steps: Value| {
        let mut circuit = recorded.clone();
        circuit["instructions"] = steps;
        circuit
    };
    let step = json!({"op": "assert", "cond": "0x01"});
    let own = with(json!([step]));
    fs::write(fixture.path("entry.zkir"), own.to_string()).unwrap();
    fixture.record("call", "entry.impact.json", "entry.zkir");
    fixture.assemble("bundle");
    let manifest: Manifest = serde_json::from_value(fixture.json("bundle/manifest.json")).unwrap();
    let refused = |name: &str, role: Role, value: &Value, reason: &str| {
        let input = format!(
            "other.{}",
            if role == Role::Circuit {
                "zkir"
            } else {
                "json"
            }
        );
        fs::write(fixture.path(&input), value.to_string()).unwrap();
        let mut recipe = fixture.recipe();
        let selection = recipe
            .files
            .iter_mut()
            .find(|file| file.role == role)
            .unwrap();
        selection.input = fixture.path(&input);
        let error = assemble(recipe, &fixture.path(name)).unwrap_err();
        assert_eq!(
            (error.code, error.message.as_str()),
            ("plan_mismatch", reason),
            "{name}"
        );

        // A producer who skips the assembler can still write a manifest that agrees with its files.
        let mut manifest = manifest.clone();
        let entry = manifest
            .entries
            .iter_mut()
            .find(|entry| entry.role == role)
            .unwrap();
        let path = fixture.path("bundle").join(&entry.path);
        let kept = fs::read(&path).unwrap();
        let bytes = value.to_string().into_bytes();
        entry.sha256 = artifacts::digest(&bytes);
        entry.size = bytes.len() as u64;
        fs::write(&path, bytes).unwrap();
        rewrite_manifest(&fixture.path("bundle"), &manifest);
        let error = artifacts::verify(&fixture.path("bundle"), None)
            .err()
            .expect(name);
        assert_eq!(
            (error.code, error.message.as_str()),
            ("plan_mismatch", reason),
            "{name}"
        );
        fs::write(&path, kept).unwrap();
    };
    let circuit = "circuit differs from the compiler record";
    refused("weaker-circuit", Role::Circuit, &recorded, circuit);
    refused(
        "other-build",
        Role::Circuit,
        &with(json!([step, step])),
        circuit,
    );
    let other = json!([{"op": "assert", "cond": "0x02"}]);
    refused("other-entrypoint", Role::Circuit, &with(other), circuit);
    let mut plan = fixture.json("entry.impact.json");
    plan["operations"] = json!([{"op": "dup"}]);
    refused(
        "other-plan",
        Role::Plan,
        &plan,
        "plan differs from the compiler record",
    );
    for name in ["nativePlanSha256", "nativeCircuitSha256"] {
        let mut metadata = fixture.json("noctium.json");
        let entry = &mut metadata["contracts"][0]["entrypoints"][0];
        entry.as_object_mut().unwrap().remove(name);
        let reason = format!("compiler metadata lacks {name}");
        refused(name, Role::Metadata, &metadata, &reason);
    }
    rewrite_manifest(&fixture.path("bundle"), &manifest);
    artifacts::verify(&fixture.path("bundle"), None).unwrap();
}

#[test]
fn a_bundle_needs_metadata_of_the_current_format_and_state_layout() {
    let fixture = Fixture::new();
    fixture.assemble("bundle");
    let original = fixture.json("noctium.json");
    let layout = &original["stateLayout"];
    let next = json!({"name": layout["name"], "version": layout["version"].as_u64().unwrap() + 1});
    let named = json!({"name": "other", "version": layout["version"]});
    for (field, value, code) in [
        ("schemaVersion", json!(3), "profile_mismatch"),
        ("stateLayout", Value::Null, "plan_mismatch"),
        ("stateLayout", next, "plan_mismatch"),
        ("stateLayout", named, "plan_mismatch"),
        ("artifacts", Value::Null, "unsupported_schema"),
        ("roles", Value::Null, "unsupported_schema"),
        ("roles", json!(["ledger"]), "unsupported_schema"),
        ("circuits", json!([]), "plan_mismatch"),
    ] {
        let mut metadata = original.clone();
        metadata[field] = value.clone();
        fs::write(fixture.path("noctium.json"), metadata.to_string()).unwrap();
        assert_eq!(
            failure(assemble(fixture.recipe(), &fixture.path("refused"))),
            code,
            "{field}: {value}"
        );
    }
}

#[test]
fn a_git_commit_is_refused_as_the_compiler_digest() {
    let fixture = Fixture::new();
    let mut manifest = fixture.assemble("bundle");
    for refused in [
        "c".repeat(40),
        "C".repeat(64),
        "c".repeat(63),
        "g".repeat(64),
    ] {
        let mut recipe = fixture.recipe();
        recipe.compiler_digest = refused.clone();
        let error = assemble(recipe, &fixture.path("refused")).unwrap_err();
        assert_eq!(
            (error.code, error.message.as_str()),
            (
                "invalid_provenance",
                "compiler digest must be a lowercase SHA-256 digest"
            )
        );
        manifest.compiler.source_digest = refused;
        rewrite_manifest(&fixture.path("bundle"), &manifest);
        assert_eq!(
            failure(artifacts::verify(&fixture.path("bundle"), None)),
            "invalid_provenance"
        );
    }
}

#[test]
fn a_manifest_with_the_commit_field_of_version_one_is_refused() {
    let fixture = Fixture::new();
    let mut manifest = serde_json::to_value(fixture.assemble("bundle")).unwrap();
    let compiler = manifest["compiler"].as_object_mut().unwrap();
    compiler.remove("sourceDigest").unwrap();
    compiler.insert("sourceRevision".into(), json!("c".repeat(40)));
    manifest["schemaVersion"] = json!(1);
    fs::write(fixture.path("bundle/manifest.json"), manifest.to_string()).unwrap();
    assert_eq!(
        failure(artifacts::verify(&fixture.path("bundle"), None)),
        "invalid_manifest"
    );
}

#[test]
fn manifest_versions_unknown_fields_and_noncanonical_encoding_reject() {
    let fixture = Fixture::new();
    let mut manifest = fixture.assemble("bundle");
    for version in [1, 3] {
        manifest.schema_version = version;
        rewrite_manifest(&fixture.path("bundle"), &manifest);
        assert_eq!(
            failure(artifacts::verify(&fixture.path("bundle"), None)),
            "unsupported_version"
        );
        let mut recipe = fixture.recipe();
        recipe.schema_version = version;
        assert_eq!(
            failure(assemble(recipe, &fixture.path("other-recipe-version"))),
            "unsupported_version"
        );
    }
    manifest.schema_version = artifacts::SCHEMA_VERSION;
    manifest.entries[0].path = "../Contract.lean".into();
    rewrite_manifest(&fixture.path("bundle"), &manifest);
    assert_eq!(
        failure(artifacts::verify(&fixture.path("bundle"), None)),
        "unsafe_path"
    );
    let manifest = fixture.assemble("original");
    let mut value = serde_json::to_value(&manifest).unwrap();
    value["unknown"] = json!(true);
    fs::write(fixture.path("original/manifest.json"), value.to_string()).unwrap();
    assert_eq!(
        failure(artifacts::verify(&fixture.path("original"), None)),
        "invalid_manifest"
    );
    fs::write(
        fixture.path("original/manifest.json"),
        serde_json::to_vec_pretty(&manifest).unwrap(),
    )
    .unwrap();
    assert_eq!(
        failure(artifacts::verify(&fixture.path("original"), None)),
        "noncanonical_manifest"
    );
}

#[test]
fn unsigned_manifest_replacement_needs_external_digest_to_authenticate() {
    let fixture = Fixture::new();
    let mut manifest = fixture.assemble("bundle");
    let expected = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
    let source = manifest
        .entries
        .iter_mut()
        .find(|entry| entry.role == Role::Source)
        .unwrap();
    let new = b"altered source\n";
    fs::write(fixture.path("bundle").join(&source.path), new).unwrap();
    source.size = new.len() as u64;
    source.sha256 = artifacts::digest(new);
    rewrite_manifest(&fixture.path("bundle"), &manifest);
    assert!(artifacts::verify(&fixture.path("bundle"), None).is_ok());
    assert_eq!(
        failure(artifacts::verify(&fixture.path("bundle"), Some(&expected))),
        "manifest_digest_mismatch"
    );
}

#[test]
fn unlisted_and_missing_files_reject() {
    let fixture = Fixture::new();
    fixture.assemble("bundle");
    fs::write(fixture.path("bundle/witness.json"), "secret").unwrap();
    assert_eq!(
        failure(artifacts::verify(&fixture.path("bundle"), None)),
        "unexpected_file"
    );
    fs::remove_file(fixture.path("bundle/witness.json")).unwrap();
    fs::remove_file(fixture.path("bundle/keys/entrypoint.verifier")).unwrap();
    assert_eq!(
        failure(artifacts::verify(&fixture.path("bundle"), None)),
        "io_error"
    );
}

#[cfg(unix)]
#[test]
fn symlinks_in_sources_payloads_or_bundle_roots_reject() {
    use std::os::unix::fs::symlink;
    let fixture = Fixture::new();
    symlink(fixture.path("Contract.lean"), fixture.path("link.lean")).unwrap();
    let mut recipe = fixture.recipe();
    recipe.files[0].input = fixture.path("link.lean");
    assert_eq!(
        failure(assemble(recipe, &fixture.path("source-link"))),
        "unsafe_path"
    );
    fixture.assemble("bundle");
    symlink(fixture.path("bundle"), fixture.path("bundle-link")).unwrap();
    assert_eq!(
        failure(artifacts::verify(&fixture.path("bundle-link"), None)),
        "unsafe_path"
    );
    fs::remove_file(fixture.path("bundle/source/examples/Contract.lean")).unwrap();
    symlink(
        fixture.path("Contract.lean"),
        fixture.path("bundle/source/examples/Contract.lean"),
    )
    .unwrap();
    assert_eq!(
        failure(artifacts::verify(&fixture.path("bundle"), None)),
        "unsafe_path"
    );
}

#[test]
fn the_abi_role_only_accepts_the_native_header_name() {
    let fixture = Fixture::new();
    let mut recipe = fixture.recipe();
    let abi = recipe
        .files
        .iter_mut()
        .find(|file| file.role == Role::Abi)
        .unwrap();
    assert_eq!(abi.name, "noctium_native.h");
    abi.name = "abi.schema.json".into();
    assert_eq!(
        assemble(recipe, &fixture.path("schema"))
            .unwrap_err()
            .to_string(),
        "invalid_role: file name does not match its public artifact role"
    );
}

#[test]
fn a_native_header_needs_the_abi_version_of_the_library() {
    let fixture = Fixture::new();
    let version = "#define NOCTIUM_NATIVE_ABI_VERSION 1u\n";
    let refused = "invalid_abi: native ABI header has no NOCTIUM_NATIVE_ABI_VERSION 1";
    let stale = NATIVE_HEADER.replace("noctium_native_prepare_call(", "noctium_native_old_call(");
    assert_ne!(stale, NATIVE_HEADER);
    fs::write(fixture.path("noctium_native.h"), stale).unwrap();
    assert_eq!(
        assemble(fixture.recipe(), &fixture.path("stale"))
            .unwrap_err()
            .to_string(),
        "invalid_abi: native ABI header differs from this runtime"
    );
    let headers = [
        (
            "own",
            include_str!("../include/noctium_native.h").to_owned(),
        ),
        ("good", NATIVE_HEADER.to_owned()),
        ("missing", NATIVE_HEADER.replace(version, "")),
        ("later", NATIVE_HEADER.replace("1u", "2u")),
        ("longer", NATIVE_HEADER.replace("1u", "1u0")),
    ];
    for (name, header) in headers {
        fs::write(fixture.path("noctium_native.h"), &header).unwrap();
        let assembled = assemble(fixture.recipe(), &fixture.path(name));
        if matches!(name, "own" | "good") {
            assembled.unwrap();
            artifacts::verify(&fixture.path(name), None).unwrap();
        } else {
            assert_ne!(header, NATIVE_HEADER, "{name}");
            assert_eq!(assembled.unwrap_err().to_string(), refused, "{name}");
        }
    }

    let bundle = fixture.path("good");
    let mut manifest: Manifest =
        serde_json::from_slice(&fs::read(bundle.join("manifest.json")).unwrap()).unwrap();
    let unversioned = NATIVE_HEADER.replace(version, "");
    let mut entries = manifest.entries.iter_mut();
    let entry = entries.find(|entry| entry.role == Role::Abi).unwrap();
    entry.sha256 = artifacts::digest(unversioned.as_bytes());
    entry.size = unversioned.len() as u64;
    fs::write(bundle.join(&entry.path), unversioned).unwrap();
    rewrite_manifest(&bundle, &manifest);
    let error = artifacts::verify(&bundle, None).map(|_| ()).unwrap_err();
    assert_eq!(error.to_string(), refused);
}

#[test]
fn manifest_consumer_rejects_other_linked_native_profile() {
    let fixture = Fixture::new();
    let mut manifest = fixture.assemble("selected");
    assert_eq!(manifest.zkir_revision, profile::REVISION);
    assert_eq!(manifest.profile, profile::NAME);
    manifest.profile = "midnight-ledger-9".into();
    manifest.zkir_revision = "446c7fecc6bd41dab99ebe89ab404e9d077d11a9".into();
    rewrite_manifest(&fixture.path("selected"), &manifest);
    assert_eq!(
        failure(artifacts::verify(&fixture.path("selected"), None)),
        "profile_mismatch"
    );
}
#[test]
fn tool_release_label_and_source_revision_cannot_be_mixed() {
    let fixture = Fixture::new();
    let original = fs::read(fixture.path("tool.json")).unwrap();
    for (field, value) in [
        ("releaseLabel", json!("4.0.0-rc.1")),
        ("expectedCliVersion", json!("4.0.0-rc.1")),
        (
            "revision",
            json!("446c7fecc6bd41dab99ebe89ab404e9d077d11a9"),
        ),
    ] {
        let mut provenance: serde_json::Value = serde_json::from_slice(&original).unwrap();
        provenance[field] = value;
        fs::write(fixture.path("tool.json"), provenance.to_string()).unwrap();
        assert_eq!(
            failure(assemble(fixture.recipe(), &fixture.path("mixed-tool"))),
            "profile_mismatch"
        );
        assert!(!fixture.path("mixed-tool").exists());
    }
}

#[test]
fn present_nonstring_plan_target_never_falls_back_to_legacy_profile() {
    let fixture = Fixture::new();
    let original = fs::read(fixture.path("entry.impact.json")).unwrap();
    for target in [
        json!(4),
        json!({"profile":"midnight-ledger-10-zkir-4.0.0-rc.2"}),
        serde_json::Value::Null,
    ] {
        let mut plan: serde_json::Value = serde_json::from_slice(&original).unwrap();
        plan.as_object_mut().unwrap().remove("targetProfile");
        plan["target"] = target;
        fs::write(fixture.path("entry.impact.json"), plan.to_string()).unwrap();
        assert_eq!(
            failure(assemble(fixture.recipe(), &fixture.path("bad-target-type"))),
            "profile_mismatch"
        );
        assert!(!fixture.path("bad-target-type").exists());
    }
}

#[test]
fn a_manifest_is_checked_before_its_files_are_read() {
    let fixture = Fixture::new();
    let manifest = fixture.assemble("bounded");
    let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
    let root = fixture.path("bounded");
    assert!(artifacts::verify(&root, Some(&pin)).is_ok());
    for entry in &manifest.entries {
        fs::remove_file(root.join(&entry.path)).unwrap();
    }
    let other = "0".repeat(64);
    for (pin, code) in [(&other, "manifest_digest_mismatch"), (&pin, "io_error")] {
        assert_eq!(failure(artifacts::verify(&root, Some(pin))), code);
    }
}

#[test]
fn a_prover_key_file_is_limited_by_its_format_and_not_by_the_bundle() {
    let fixture = Fixture::new();
    let manifest = fixture.assemble("bounded");
    let declared = |sizes: &[(Role, u64)]| {
        let mut manifest = manifest.clone();
        for (role, size) in sizes {
            let mut entries = manifest.entries.iter_mut();
            entries.find(|entry| entry.role == *role).unwrap().size = *size;
        }
        rewrite_manifest(&fixture.path("bounded"), &manifest);
        failure(artifacts::verify(&fixture.path("bounded"), None))
    };
    let (file, total) = (artifacts::MAX_FILE_BYTES, artifacts::MAX_TOTAL_BYTES);
    let read_and_compared = "digest_mismatch";
    assert_eq!(declared(&[(Role::ProverKey, total + 1)]), read_and_compared);
    assert_eq!(declared(&[(Role::Circuit, file)]), read_and_compared);
    assert_eq!(declared(&[(Role::Circuit, file + 1)]), "invalid_manifest");
    assert_eq!(declared(&[(Role::ProverKey, 1 << 33)]), "invalid_manifest");
    let four_full_files = [Role::Source, Role::Circuit, Role::Plan, Role::Metadata];
    let four_full_files = four_full_files.map(|role| (role, file));
    assert_eq!(declared(&four_full_files), "limit_exceeded");
}

#[test]
fn contract_bundle_set_joins_alias_operations_with_stable_identity() {
    let fixture = Fixture::new();
    let operations = ["claim", "claimAlias"];
    let state = json!([]);
    let claim = fixture.verified_operation(
        "claim-bundle",
        operations[0],
        &operations,
        &"c".repeat(64),
        &state,
    );
    let alias = fixture.verified_operation(
        "alias-bundle",
        operations[1],
        &operations,
        &"c".repeat(64),
        &state,
    );
    assert_eq!(
        claim.file(Role::Circuit).unwrap(),
        alias.file(Role::Circuit).unwrap()
    );
    assert_eq!(
        claim.file(Role::VerifierKey).unwrap(),
        alias.file(Role::VerifierKey).unwrap()
    );
    let set = ContractBundleSet::new(vec![claim, alias]).unwrap();
    assert_eq!(set.contract_name(), "Contract");
    assert_eq!(set.len(), 2);
    assert!(set.operation("claim").is_some());
    assert_eq!(
        set.iter().map(|(name, _)| name).collect::<Vec<_>>(),
        ["claim", "claimAlias"]
    );
    let identity = set.identity().to_owned();

    let claim = fixture.verified_operation(
        "claim-bundle-reversed",
        operations[0],
        &operations,
        &"c".repeat(64),
        &state,
    );
    let alias = fixture.verified_operation(
        "alias-bundle-reversed",
        operations[1],
        &operations,
        &"c".repeat(64),
        &state,
    );
    assert_eq!(
        ContractBundleSet::new(vec![alias, claim])
            .unwrap()
            .identity(),
        identity
    );
}

#[test]
fn contract_bundle_set_requires_each_exported_operation_once() {
    let fixture = Fixture::new();
    let operations = ["claim", "claimAlias"];
    let state = json!([]);
    let claim = fixture.verified_operation(
        "missing-operation",
        operations[0],
        &operations,
        &"c".repeat(64),
        &state,
    );
    assert_eq!(
        failure(ContractBundleSet::new(vec![claim])),
        "missing_operation"
    );

    let only = ["claim"];
    let first = fixture.verified_operation(
        "duplicate-operation-a",
        only[0],
        &only,
        &"c".repeat(64),
        &state,
    );
    let second = fixture.verified_operation(
        "duplicate-operation-b",
        only[0],
        &only,
        &"c".repeat(64),
        &state,
    );
    assert_eq!(
        failure(ContractBundleSet::new(vec![first, second])),
        "duplicate_operation"
    );

    let duplicated_exports = ["claim", "claimAlias", "claimAlias"];
    let bundle = fixture.verified_operation(
        "duplicate-export-name",
        "claim",
        &duplicated_exports,
        &"c".repeat(64),
        &state,
    );
    assert_eq!(
        failure(ContractBundleSet::new(vec![bundle])),
        "duplicate_operation"
    );
}

#[test]
fn contract_bundle_set_requires_shared_authority_metadata_and_source() {
    let state = json!([]);
    let operations = ["claim", "claimAlias"];

    let fixture = Fixture::new();
    let first = fixture.verified_operation(
        "authority-a",
        operations[0],
        &operations,
        &"c".repeat(64),
        &state,
    );
    let second = fixture.verified_operation(
        "authority-b",
        operations[1],
        &operations,
        &"d".repeat(64),
        &state,
    );
    assert_eq!(
        failure(ContractBundleSet::new(vec![first, second])),
        "authority_mismatch"
    );

    let fixture = Fixture::new();
    let first = fixture.verified_operation(
        "source-name-a",
        operations[0],
        &operations,
        &"c".repeat(64),
        &state,
    );
    fixture.configure_operations(&operations, &state);
    let mut recipe = fixture.operation_recipe(operations[1], &"c".repeat(64));
    recipe
        .files
        .iter_mut()
        .find(|selection| selection.role == Role::Source)
        .unwrap()
        .name = "examples/ContractAlias.lean".into();
    let manifest = assemble(recipe, &fixture.path("source-name-b")).unwrap();
    let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
    let second = artifacts::verify(&fixture.path("source-name-b"), Some(&pin)).unwrap();
    assert_eq!(
        failure(ContractBundleSet::new(vec![first, second])),
        "authority_mismatch"
    );

    let fixture = Fixture::new();
    let first = fixture.verified_operation(
        "source-a",
        operations[0],
        &operations,
        &"c".repeat(64),
        &state,
    );
    fs::write(
        fixture.path("Contract.lean"),
        b"import Noctium\n-- changed source\n",
    )
    .unwrap();
    let second = fixture.verified_operation(
        "source-b",
        operations[1],
        &operations,
        &"c".repeat(64),
        &state,
    );
    assert_eq!(
        failure(ContractBundleSet::new(vec![first, second])),
        "authority_mismatch"
    );

    let fixture = Fixture::new();
    let first = fixture.verified_operation(
        "schema-a",
        operations[0],
        &operations,
        &"c".repeat(64),
        &state,
    );
    let changed_state = json!([{"name":"counter","type":"UInt"}]);
    let second = fixture.verified_operation(
        "schema-b",
        operations[1],
        &operations,
        &"c".repeat(64),
        &changed_state,
    );
    assert_eq!(
        failure(ContractBundleSet::new(vec![first, second])),
        "plan_mismatch"
    );
}

#[test]
fn contract_bundle_set_rejects_unpinned_zero_authority_and_profile_mismatch() {
    let fixture = Fixture::new();
    let operation = ["claim"];
    let state = json!([]);
    fixture.configure_operations(&operation, &state);
    let manifest = assemble(
        fixture.operation_recipe(operation[0], &"c".repeat(64)),
        &fixture.path("unsigned-set-bundle"),
    )
    .unwrap();
    let unpinned = artifacts::verify(&fixture.path("unsigned-set-bundle"), None).unwrap();
    assert_eq!(
        failure(ContractBundleSet::new(vec![unpinned])),
        "missing_authority"
    );
    let zero_authority = fixture.verified_operation(
        "zero-authority",
        operation[0],
        &operation,
        &"0".repeat(64),
        &state,
    );
    assert_eq!(
        failure(ContractBundleSet::new(vec![zero_authority])),
        "invalid_provenance"
    );

    let mut wrong_profile = manifest;
    wrong_profile.profile = "other".into();
    rewrite_manifest(&fixture.path("unsigned-set-bundle"), &wrong_profile);
    assert_eq!(
        failure(artifacts::verify(
            &fixture.path("unsigned-set-bundle"),
            None
        )),
        "profile_mismatch"
    );
}

#[test]
fn selected_entrypoint_association_mismatch_rejects_before_set_creation() {
    let fixture = Fixture::new();
    let operations = ["claim", "claimAlias"];
    fixture.configure_operations(&operations, &json!([]));
    let mut metadata: Value =
        serde_json::from_slice(&fs::read(fixture.path("noctium.json")).unwrap()).unwrap();
    metadata["contracts"][0]["entrypoints"][0]["nativeCircuitFile"] =
        json!("Contract.claimAlias.zkir");
    fs::write(fixture.path("noctium.json"), metadata.to_string()).unwrap();
    assert_eq!(
        failure(assemble(
            fixture.operation_recipe("claim", &"c".repeat(64)),
            &fixture.path("swapped-operation")
        )),
        "plan_mismatch"
    );
}

#[test]
fn two_exported_interfaces_bind_source_profile_and_selected_payloads() {
    const SOURCE: &[u8] = include_bytes!("../../tests/ArtifactManifestInterface.lean");
    const COMPACT_INFO: &[u8] = include_bytes!(
        "../../tests/fixtures/artifact-manifest-interface/compact-contract-info.json"
    );
    const METADATA: &[u8] =
        include_bytes!("../../tests/fixtures/artifact-manifest-interface/noctium.json");
    let fixture = Fixture::new();
    fs::write(fixture.path("Contract.lean"), SOURCE).unwrap();
    fs::write(fixture.path("noctium.json"), METADATA).unwrap();

    let compact: Value = serde_json::from_slice(COMPACT_INFO).unwrap();
    assert_eq!(compact["compiler-version"], "0.38.0");
    assert_eq!(
        compact["compiler-commit"],
        "d542da7d7b9ea109ecf73f44eca43e7bdeedcc56"
    );
    let metadata: Value = serde_json::from_slice(METADATA).unwrap();
    let exports = metadata["contracts"][0]["entrypoints"].as_array().unwrap();
    let compact_exports = compact["circuits"].as_array().unwrap();
    assert_eq!(exports.len(), 2);
    assert_eq!(compact_exports.len(), 2);

    let cases = [
        ("readAmount", "request", "UIntRange<256>", "Uint", 255_u64),
        ("readFlag", "flag", "Bool", "Boolean", 0_u64),
    ];
    let fixture_directory =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/fixtures/artifact-manifest-interface");
    for name in ["readAmount", "readFlag"] {
        for extension in ["zkir", "impact.json"] {
            let file = format!("ArtifactManifestInterface.{name}.{extension}");
            fs::copy(fixture_directory.join(&file), fixture.path(&file)).unwrap();
        }
    }
    let mut bundles = Vec::new();
    for (name, argument, native_type, compact_type, compact_maximum) in cases {
        let circuit_file = format!("ArtifactManifestInterface.{name}.zkir");
        let plan_file = format!("ArtifactManifestInterface.{name}.impact.json");

        let entry = exports.iter().find(|entry| entry["name"] == name).unwrap();
        let reference = compact_exports
            .iter()
            .find(|entry| entry["name"] == name)
            .unwrap();
        let plan: Value =
            serde_json::from_slice(&fs::read(fixture.path(&plan_file)).unwrap()).unwrap();
        assert_eq!(entry["nativeCircuitFile"], circuit_file);
        assert_eq!(entry["nativePlanFile"], plan_file);
        assert_eq!(plan["circuit"]["inputs"].as_array().unwrap().len(), 1);
        assert_eq!(reference["arguments"].as_array().unwrap().len(), 1);
        assert_eq!(plan["circuit"]["inputs"][0]["name"], argument);
        assert_eq!(reference["arguments"][0]["name"], argument);
        assert_eq!(plan["circuit"]["inputs"][0]["type"], native_type);
        assert_eq!(entry["returns"].as_array().unwrap().len(), 1);
        assert_eq!(entry["returns"][0]["type"], native_type);
        assert_eq!(reference["arguments"][0]["type"]["type-name"], compact_type);
        assert_eq!(reference["result-type"]["type-name"], compact_type);
        if compact_type == "Uint" {
            assert_eq!(reference["arguments"][0]["type"]["maxval"], compact_maximum);
            assert_eq!(reference["result-type"]["maxval"], compact_maximum);
        }

        let recipe = || {
            let mut recipe = fixture.operation_recipe(name, &"c".repeat(64));
            for selection in &mut recipe.files {
                match selection.role {
                    Role::Source => selection.name = "tests/ArtifactManifestInterface.lean".into(),
                    Role::Circuit => {
                        selection.name = circuit_file.clone();
                        selection.input = fixture.path(&circuit_file);
                    }
                    Role::Plan => {
                        selection.name = plan_file.clone();
                        selection.input = fixture.path(&plan_file);
                    }
                    _ => {}
                }
            }
            recipe
        };
        let directory = fixture.path(&format!("{name}-bundle"));
        let manifest = assemble(recipe(), &directory).unwrap();
        assert_eq!(manifest.profile, noctium_runtime::profile::NAME);
        let source = manifest
            .entries
            .iter()
            .find(|entry| entry.role == Role::Source)
            .unwrap();
        assert_eq!(source.sha256, artifacts::digest(SOURCE));
        let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
        let verified = artifacts::verify(&directory, Some(&pin)).unwrap();
        assert_eq!(
            verified
                .source("tests/ArtifactManifestInterface.lean")
                .unwrap(),
            SOURCE
        );
        assert_eq!(verified.file(Role::Metadata).unwrap(), METADATA);
        assert_eq!(
            verified.file(Role::Circuit).unwrap(),
            fs::read(fixture.path(&circuit_file)).unwrap()
        );
        assert_eq!(
            verified.file(Role::Plan).unwrap(),
            fs::read(fixture.path(&plan_file)).unwrap()
        );
        assert_eq!(
            verified.file(Role::Profile).unwrap(),
            fs::read(fixture.path("target.json")).unwrap()
        );
        bundles.push(verified);

        let mut missing = recipe();
        missing
            .files
            .retain(|selection| selection.role != Role::Plan);
        let missing_output = fixture.path(&format!("{name}-missing"));
        assert_eq!(failure(assemble(missing, &missing_output)), "missing_role");
        assert!(!missing_output.exists());

        let sibling = if name == "readAmount" {
            "readFlag"
        } else {
            "readAmount"
        };
        let mut substituted = recipe();
        substituted
            .files
            .iter_mut()
            .find(|selection| selection.role == Role::Plan)
            .unwrap()
            .input = fixture.path(&format!("ArtifactManifestInterface.{sibling}.impact.json"));
        let substituted_output = fixture.path(&format!("{name}-substituted"));
        assert_eq!(
            failure(assemble(substituted, &substituted_output)),
            "plan_mismatch"
        );
        assert!(!substituted_output.exists());

        let mut wrong_profile = recipe();
        let wrong_profile_path = fixture.path("wrong-target.json");
        let mut wrong_target = noctium_runtime::profile::target_json();
        wrong_target["name"] = json!("other");
        fs::write(&wrong_profile_path, wrong_target.to_string()).unwrap();
        wrong_profile
            .files
            .iter_mut()
            .find(|selection| selection.role == Role::Profile)
            .unwrap()
            .input = wrong_profile_path;
        let wrong_profile_output = fixture.path(&format!("{name}-wrong-profile"));
        assert_eq!(
            failure(assemble(wrong_profile, &wrong_profile_output)),
            "profile_mismatch"
        );
        assert!(!wrong_profile_output.exists());
    }
    let set = ContractBundleSet::new(bundles).unwrap();
    assert_eq!(set.len(), 2);
    assert!(set.operation("readAmount").is_some());
    assert!(set.operation("readFlag").is_some());
}

#[test]
#[ignore = "requires ConstructorBytePattern artifacts and the output of constructor-byte-bundle.mjs"]
fn byte_constructor_metadata_binds_inspect_bundle() {
    use noctium_runtime::{Plan, check, construct_state, load_circuit, prepare};
    use std::collections::BTreeMap;

    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_CONSTRUCTOR_BYTE_BUNDLE_DIR")
            .expect("NOCTIUM_CONSTRUCTOR_BYTE_BUNDLE_DIR"),
    );
    let native = directory.join("native");
    let compact = std::env::var_os("NOCTIUM_CONSTRUCTOR_BYTE_BUNDLE_COMPACT")
        .expect("NOCTIUM_CONSTRUCTOR_BYTE_BUNDLE_COMPACT");
    let oracle: Value = serde_json::from_slice(&fs::read(compact).unwrap()).unwrap();
    assert_eq!(oracle["constructorType"], "Uint8Array");
    assert_eq!(oracle["constructorBytes"], json!([1, 128, 255]));
    assert_eq!(oracle["orderedState"], json!({"first":"1", "last":"255"}));
    assert_eq!(oracle["inspect"], json!(["1", "255"]));
    assert_eq!(oracle["wrongWidthRejected"], true);
    assert_eq!(
        oracle["compactSourceSha256"],
        artifacts::digest(include_bytes!(
            "../../tests/compact/ConstructorBytePattern.compact"
        ))
    );

    let source = include_bytes!("../../tests/ConstructorBytePattern.lean");
    let metadata_bytes = fs::read(native.join("noctium.json")).unwrap();
    let stem = "ConstructorBytePattern.inspect";
    let plan_name = format!("{stem}.impact.json");
    let circuit_name = format!("{stem}.zkir");
    let plan_bytes = fs::read(native.join(&plan_name)).unwrap();
    let circuit_bytes = fs::read(native.join(&circuit_name)).unwrap();
    let metadata: Value = serde_json::from_slice(&metadata_bytes).unwrap();
    let plan_json: Value = serde_json::from_slice(&plan_bytes).unwrap();
    let constructor = &plan_json["constructor"];
    assert_eq!(metadata["contracts"][0]["constructor"], *constructor);
    assert_eq!(
        constructor["parameters"],
        json!([{"name":"source", "type":"Bytes<3>"}])
    );
    let initializers = constructor["initializers"].as_array().unwrap();
    assert_eq!(initializers.len(), 2);
    for (position, name, index) in [(0, "first", 0), (1, "last", 2)] {
        assert_eq!(initializers[position]["state"], name);
        assert_eq!(initializers[position]["type"], "UIntRange<256>");
        assert_eq!(
            initializers[position]["value"]["expression"]["tag"],
            "byteAt"
        );
        assert_eq!(
            initializers[position]["value"]["expression"]["index"],
            index
        );
    }
    let entry = &metadata["contracts"][0]["entrypoints"][0];
    assert_eq!(entry["name"], "inspect");
    assert_eq!(entry["nativePlanFile"], plan_name);
    assert_eq!(entry["nativeCircuitFile"], circuit_name);
    assert_eq!(entry["nativePlanSha256"], artifacts::digest(&plan_bytes));
    assert_eq!(entry["returns"].as_array().unwrap().len(), 2);
    assert_eq!(entry["returns"][0]["type"], "UIntRange<256>");
    assert_eq!(entry["returns"][1]["type"], "UIntRange<256>");

    let plan: Plan = serde_json::from_slice(&plan_bytes).unwrap();
    let circuit = load_circuit(circuit_bytes.as_slice()).unwrap();
    let arguments = BTreeMap::from([(
        "source".into(),
        json!({"kind":"bytes", "values":[1,128,255]}),
    )]);
    let initial = construct_state(&plan, &arguments).unwrap();
    let execution = prepare(
        &plan,
        &BTreeMap::new(),
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .unwrap();
    assert_eq!(
        check(&execution, &circuit).unwrap(),
        execution.activity_schedule
    );
    assert_eq!(execution.after.state, initial);
    assert_eq!(execution.returns_json()["firstResult"], "1");
    assert_eq!(execution.returns_json()["lastResult"], "255");
    let mut wrong_width = arguments.clone();
    wrong_width.insert("source".into(), json!({"kind":"bytes", "values":[1,128]}));
    exact::refused(
        construct_state(&plan, &wrong_width),
        "byte input length mismatch",
    );

    let fixture = Fixture::new();
    let profile_bytes =
        include_bytes!("../../profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json");
    let expected_profile: Value = serde_json::from_slice(profile_bytes).unwrap();
    let generated_profile: Value =
        serde_json::from_slice(&fs::read(fixture.path("target.json")).unwrap()).unwrap();
    assert_eq!(generated_profile, expected_profile);
    fs::write(fixture.path("Contract.lean"), source).unwrap();
    fs::write(fixture.path("noctium.json"), &metadata_bytes).unwrap();
    fs::write(fixture.path(&plan_name), &plan_bytes).unwrap();
    fs::write(fixture.path(&circuit_name), &circuit_bytes).unwrap();
    let recipe = || {
        let mut recipe = fixture.operation_recipe("inspect", &"c".repeat(64));
        for selection in &mut recipe.files {
            match selection.role {
                Role::Source => selection.name = "tests/ConstructorBytePattern.lean".into(),
                Role::Circuit => {
                    selection.name = circuit_name.clone();
                    selection.input = fixture.path(&circuit_name);
                }
                Role::Plan => {
                    selection.name = plan_name.clone();
                    selection.input = fixture.path(&plan_name);
                }
                _ => {}
            }
        }
        recipe
    };
    let manifest = assemble(recipe(), &fixture.path("byte-bundle")).unwrap();
    assert_eq!(manifest.profile, noctium_runtime::profile::NAME);
    let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
    let verified = artifacts::verify(&fixture.path("byte-bundle"), Some(&pin)).unwrap();
    assert_eq!(
        verified
            .source("tests/ConstructorBytePattern.lean")
            .unwrap(),
        source
    );
    assert_eq!(verified.file(Role::Metadata).unwrap(), metadata_bytes);
    assert_eq!(verified.file(Role::Plan).unwrap(), plan_bytes);
    assert_eq!(verified.file(Role::Circuit).unwrap(), circuit_bytes);
    assert_eq!(
        verified.file(Role::Profile).unwrap(),
        fs::read(fixture.path("target.json")).unwrap()
    );

    let original = String::from_utf8(plan_bytes).unwrap();
    let changed = original.replacen("\"state\":\"first\"", "\"state\":\"last\"", 1);
    assert_ne!(changed, original);
    let changed_json: Value = serde_json::from_str(&changed).unwrap();
    assert_eq!(
        changed_json["constructor"]["initializers"][0]["state"],
        "last"
    );
    fs::write(fixture.path(&plan_name), &changed).unwrap();
    let rejected = fixture.path("changed-constructor");
    assert_eq!(failure(assemble(recipe(), &rejected)), "plan_mismatch");
    assert!(!rejected.exists());
    fs::write(
        fixture.path("byte-bundle/plan/entrypoint.impact.json"),
        changed,
    )
    .unwrap();
    assert_eq!(
        failure(artifacts::verify(&fixture.path("byte-bundle"), Some(&pin))),
        "digest_mismatch"
    );
}

#[test]
#[ignore = "requires NamedCompositeConstructor artifacts and the output of named-composite-constructor.mjs"]
fn named_constructor_projections_bind_inspect_bundle() {
    use noctium_runtime::{Plan, check, construct_state, load_circuit, prepare};
    use std::collections::BTreeMap;

    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_NAMED_COMPOSITE_CONSTRUCTOR_DIR")
            .expect("NOCTIUM_NAMED_COMPOSITE_CONSTRUCTOR_DIR"),
    );
    let native = directory.join("native");
    let compact = std::env::var_os("NOCTIUM_NAMED_COMPOSITE_CONSTRUCTOR_COMPACT")
        .expect("NOCTIUM_NAMED_COMPOSITE_CONSTRUCTOR_COMPACT");
    let oracle: Value = serde_json::from_slice(&fs::read(compact).unwrap()).unwrap();
    assert_eq!(oracle["inspect"], json!(["17", true, "23"]));
    assert_eq!(oracle["rejectedInputs"], 7);
    let source = include_bytes!("../../tests/NamedCompositeConstructor.lean");
    let metadata_bytes = fs::read(native.join("noctium.json")).unwrap();
    let stem = "NamedCompositeConstructor.inspect";
    let plan_name = format!("{stem}.impact.json");
    let circuit_name = format!("{stem}.zkir");
    let plan_bytes = fs::read(native.join(&plan_name)).unwrap();
    let circuit_bytes = fs::read(native.join(&circuit_name)).unwrap();
    assert_eq!(
        oracle["compactSourceSha256"],
        artifacts::digest(include_bytes!(
            "../../tests/compact/NamedCompositeConstructor.compact"
        ))
    );
    let profile_bytes =
        include_bytes!("../../profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json");

    let metadata: Value = serde_json::from_slice(&metadata_bytes).unwrap();
    let plan_json: Value = serde_json::from_slice(&plan_bytes).unwrap();
    let constructor = &plan_json["constructor"];
    assert_eq!(metadata["contracts"][0]["constructor"], *constructor);
    assert_eq!(constructor["parameters"].as_array().unwrap().len(), 1);
    let parameter = &constructor["parameters"][0];
    assert_eq!(parameter["name"], "seed");
    assert_eq!(parameter["type"], "Composite");
    assert_eq!(
        parameter["schema"]["layout"]["id"],
        "NamedCompositeConstructor.Payload"
    );
    assert_eq!(
        parameter["projections"],
        json!([
            {"name":"seededAmount", "type":"UIntRange<256>", "index":0},
            {"name":"seededEnabled", "type":"Bool", "index":1},
            {"name":"seededCount", "type":"UIntRange<65536>", "index":3}
        ])
    );
    let layout = &parameter["schema"]["layout"];
    assert_eq!(layout["fields"][0]["name"], "position");
    assert_eq!(layout["fields"][0]["layout"]["fields"][0]["name"], "amount");
    assert_eq!(
        layout["fields"][0]["layout"]["fields"][1]["name"],
        "enabled"
    );
    assert_eq!(layout["fields"][1]["name"], "extras");
    assert_eq!(
        layout["fields"][1]["layout"]["items"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    assert_eq!(
        metadata["contracts"][0]["entrypoints"][0]["nativePlanSha256"],
        artifacts::digest(&plan_bytes)
    );
    assert_eq!(
        metadata["contracts"][0]["entrypoints"][0]["nativePlanFile"],
        plan_name
    );
    assert_eq!(
        metadata["contracts"][0]["entrypoints"][0]["nativeCircuitFile"],
        circuit_name
    );

    let fixture = Fixture::new();
    assert_eq!(
        serde_json::from_slice::<Value>(&fs::read(fixture.path("target.json")).unwrap()).unwrap(),
        serde_json::from_slice::<Value>(profile_bytes).unwrap()
    );
    fs::write(fixture.path("Contract.lean"), source).unwrap();
    fs::write(fixture.path("noctium.json"), &metadata_bytes).unwrap();
    fs::write(fixture.path(&plan_name), &plan_bytes).unwrap();
    fs::write(fixture.path(&circuit_name), &circuit_bytes).unwrap();
    let recipe = || {
        let mut recipe = fixture.operation_recipe("inspect", &"c".repeat(64));
        for selection in &mut recipe.files {
            match selection.role {
                Role::Source => selection.name = "tests/NamedCompositeConstructor.lean".into(),
                Role::Circuit => {
                    selection.name = circuit_name.clone();
                    selection.input = fixture.path(&circuit_name);
                }
                Role::Plan => {
                    selection.name = plan_name.clone();
                    selection.input = fixture.path(&plan_name);
                }
                _ => {}
            }
        }
        recipe
    };
    let manifest = assemble(recipe(), &fixture.path("named-bundle")).unwrap();
    let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
    let verified = artifacts::verify(&fixture.path("named-bundle"), Some(&pin)).unwrap();
    assert_eq!(
        verified
            .source("tests/NamedCompositeConstructor.lean")
            .unwrap(),
        source
    );
    assert_eq!(verified.file(Role::Metadata).unwrap(), metadata_bytes);
    assert_eq!(verified.file(Role::Plan).unwrap(), plan_bytes);
    assert_eq!(verified.file(Role::Circuit).unwrap(), circuit_bytes);
    assert_eq!(
        verified.file(Role::Profile).unwrap(),
        fs::read(fixture.path("target.json")).unwrap()
    );

    let plan: Plan = serde_json::from_slice(verified.file(Role::Plan).unwrap()).unwrap();
    let circuit = load_circuit(verified.file(Role::Circuit).unwrap()).unwrap();
    let arguments = BTreeMap::from([(
        "seed".into(),
        json!({
            "kind":"struct", "id":"NamedCompositeConstructor.Payload", "fields":[
                {"name":"position", "value":{"kind":"struct", "id":"NamedCompositeConstructor.Position", "fields":[
                    {"name":"amount", "value":{"kind":"uint", "maximum":"255", "value":"17"}},
                    {"name":"enabled", "value":{"kind":"bool", "value":true}},
                    {"name":"ignored", "value":{"kind":"uint", "maximum":"255", "value":"240"}}
                ]}},
                {"name":"extras", "value":{"kind":"tuple", "items":[
                    {"kind":"uint", "maximum":"65535", "value":"23"},
                    {"kind":"uint", "maximum":"255", "value":"241"}
                ]}}
            ]
        }),
    )]);
    let initial = construct_state(&plan, &arguments).unwrap();
    let execution = prepare(
        &plan,
        &BTreeMap::new(),
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .unwrap();
    assert_eq!(
        check(&execution, &circuit).unwrap(),
        execution.activity_schedule
    );
    assert_eq!(execution.after.state, initial);
    assert_eq!(execution.returns_json()["amountResult"], "17");
    assert_eq!(execution.returns_json()["enabledResult"], true);
    assert_eq!(execution.returns_json()["countResult"], "23");
    let mut malformed_unused = arguments.clone();
    malformed_unused
        .get_mut("seed")
        .unwrap()
        .pointer_mut("/fields/0/value/fields/2/value/value")
        .unwrap()
        .clone_from(&json!("240.0"));
    exact::refused(
        construct_state(&plan, &malformed_unused),
        "expected canonical aggregate scalar decimal",
    );

    let mut changed_plan = plan_json.clone();
    changed_plan["constructor"]["parameters"][0]["projections"][2]["index"] = json!(4);
    fs::write(
        fixture.path(&plan_name),
        serde_json::to_vec(&changed_plan).unwrap(),
    )
    .unwrap();
    let rejected = fixture.path("changed-projection");
    assert_eq!(failure(assemble(recipe(), &rejected)), "plan_mismatch");
    assert!(!rejected.exists());
    fs::write(
        fixture.path("named-bundle/plan/entrypoint.impact.json"),
        serde_json::to_vec(&changed_plan).unwrap(),
    )
    .unwrap();
    assert_eq!(
        failure(artifacts::verify(&fixture.path("named-bundle"), Some(&pin))),
        "digest_mismatch"
    );
}

fn nested_either_leaves(layout: &Value, prefix: &str) -> Vec<(String, String)> {
    match layout["kind"].as_str().expect("layout kind") {
        "struct" => layout["fields"]
            .as_array()
            .expect("ordered struct fields")
            .iter()
            .flat_map(|field| {
                let name = field["name"].as_str().expect("field name");
                let path = if prefix.is_empty() {
                    name.to_owned()
                } else {
                    format!("{prefix}.{name}")
                };
                nested_either_leaves(&field["layout"], &path)
            })
            .collect(),
        "scalar" => {
            let leaf = &layout["leaf"];
            let ty = match leaf["kind"].as_str().expect("scalar kind") {
                "bool" => "Bool".into(),
                "uint" => {
                    let maximum: u64 = leaf["maximum"].as_str().unwrap().parse().unwrap();
                    format!("UIntRange<{}>", maximum + 1)
                }
                other => panic!("unexpected scalar {other}"),
            };
            vec![(prefix.into(), ty)]
        }
        other => panic!("unexpected layout {other}"),
    }
}

#[test]
#[ignore = "requires CompositeEitherInput artifacts and the output of nested-either-bundle.mjs"]
fn nested_either_interface_matches_authenticated_bundle() {
    use noctium_runtime::{
        control::{InvocationTarget, Session},
        host::{self, Capability, Context, Limits},
    };
    use std::collections::BTreeMap;

    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_COMPOSITE_EITHER_INPUT_DIR")
            .expect("NOCTIUM_COMPOSITE_EITHER_INPUT_DIR"),
    );
    let compact =
        std::env::var_os("NOCTIUM_NESTED_EITHER_COMPACT").expect("NOCTIUM_NESTED_EITHER_COMPACT");
    let oracle: Value = serde_json::from_slice(&fs::read(compact).unwrap()).unwrap();
    assert_eq!(
        oracle["sourceSha256"],
        artifacts::digest(include_bytes!(
            "../../tests/compact/CompositeEitherInput.compact"
        ))
    );

    let fixture = Fixture::new();
    let source_name = "tests/CompositeEitherInput.lean";
    let source = include_bytes!("../../tests/CompositeEitherInput.lean");
    let profile = include_bytes!("../../profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json");
    fs::write(fixture.path("Contract.lean"), source).unwrap();
    fs::write(fixture.path("target.json"), profile).unwrap();
    let entrypoint = "echoNested";
    let compiler_artifacts = [
        (Role::Metadata, "noctium.json"),
        (Role::Plan, "CompositeEitherInput.echoNested.impact.json"),
        (Role::Circuit, "CompositeEitherInput.echoNested.zkir"),
        (
            Role::WitnessBinding,
            "CompositeEitherInput.echoNested.witness.json",
        ),
        (
            Role::WitnessControl,
            "CompositeEitherInput.echoNested.witness.control.json",
        ),
    ];
    let recipe = || {
        let mut recipe = fixture.recipe();
        recipe.compiler_digest = "c".repeat(64);
        recipe.files.retain_mut(|selection| match selection.role {
            Role::Source => {
                selection.name = source_name.into();
                true
            }
            Role::Circuit | Role::Plan | Role::Metadata => false,
            _ => true,
        });

        recipe
            .files
            .extend(compiler_artifacts.iter().map(|&(role, name)| Selection {
                role,
                name: name.into(),
                input: directory.join(name),
            }));

        recipe
    };
    let bundle_path = fixture.path("nested-either-bundle");
    let manifest = assemble(recipe(), &bundle_path).unwrap();
    let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
    let verified = artifacts::verify(&bundle_path, Some(&pin)).unwrap();
    assert_eq!(verified.authenticated_manifest_sha256(), Some(pin.as_str()));
    assert_eq!(verified.manifest().compiler.source_digest, "c".repeat(64));
    assert_eq!(verified.manifest().profile, profile::NAME);
    assert_eq!(verified.source(source_name).unwrap(), source);
    assert_eq!(verified.file(Role::Profile).unwrap(), profile);
    for (role, name) in compiler_artifacts {
        assert_eq!(
            verified.file(role).unwrap(),
            fs::read(directory.join(name)).unwrap()
        );
    }

    let metadata: Value = serde_json::from_slice(verified.file(Role::Metadata).unwrap()).unwrap();
    let control: Value =
        serde_json::from_slice(verified.file(Role::WitnessControl).unwrap()).unwrap();
    let binding_bytes = verified.file(Role::WitnessBinding).unwrap();
    let binding: Value = serde_json::from_slice(binding_bytes).unwrap();
    assert_eq!(oracle["entrypoint"], entrypoint);
    assert_eq!(binding["target"]["entrypoint"], entrypoint);
    let entry = metadata["contracts"][0]["entrypoints"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["name"] == entrypoint)
        .unwrap();

    let [input] = control["inputs"].as_array().unwrap().as_slice() else {
        panic!("expected one typed control input");
    };
    let type_id = input["type"]
        .as_str()
        .unwrap()
        .strip_prefix("Aggregate:")
        .unwrap();
    assert_eq!(input["visibility"], "public");
    let input_schema = &control["types"]
        .as_array()
        .unwrap()
        .iter()
        .find(|ty| ty["id"] == type_id)
        .unwrap()["schema"];
    assert_eq!(control["types"], binding["types"]);
    let [result_view] = entry["returnViews"].as_array().unwrap().as_slice() else {
        panic!("expected one typed result");
    };
    assert_eq!(result_view["name"], "echoed");
    assert_eq!(result_view["schema"], *input_schema);
    let input_leaves = nested_either_leaves(&input_schema["layout"], "");
    let result_leaves = nested_either_leaves(&result_view["schema"]["layout"], "");
    let actual = json!({"argument":{"name":input["name"], "leaves":input_leaves},
                        "result":{"leaves":result_leaves}});
    let matches_interface = |expected: &Value| {
        actual["argument"] == expected["argument"] && actual["result"] == expected["result"]
    };
    assert!(
        matches_interface(&oracle),
        "unexpected native interface: {actual}"
    );

    let mut swapped = oracle.clone();
    let leaves = swapped["argument"]["leaves"].as_array_mut().unwrap();
    assert_eq!(leaves[0][1], "Bool");
    assert_eq!(leaves[1][1], "Bool");
    leaves.swap(0, 1);
    assert!(!matches_interface(&swapped));

    let input_names: Vec<_> = input_leaves
        .iter()
        .map(|(path, _)| format!("value.{path}"))
        .collect();
    assert_eq!(
        binding["inputBindings"],
        json!([{
            "name":"value", "type":input["type"], "inputs":input_names
        }])
    );
    let result_names: Vec<_> = result_leaves
        .iter()
        .map(|(path, _)| format!("result.{path}"))
        .collect();
    let outputs = binding["circuitOutputs"].as_array().unwrap();
    assert_eq!(
        outputs
            .iter()
            .map(|output| output["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        result_names
    );
    let returns = entry["returns"].as_array().unwrap();
    assert_eq!(
        returns
            .iter()
            .map(|ret| ret["name"].clone())
            .collect::<Vec<_>>(),
        *result_view["fields"].as_array().unwrap()
    );
    assert_eq!(
        returns
            .iter()
            .map(|ret| ret["expression"]["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        result_names
    );

    let mut swapped_metadata = metadata.clone();
    let swapped_returns = swapped_metadata["contracts"][0]["entrypoints"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|entry| entry["name"] == entrypoint)
        .unwrap()["returns"]
        .as_array_mut()
        .unwrap();
    swapped_returns[0]["expression"]["name"] = json!(result_names[1]);
    swapped_returns[1]["expression"]["name"] = json!(result_names[0]);
    let mut swapped_recipe = recipe();
    let selection = swapped_recipe
        .files
        .iter_mut()
        .find(|item| item.role == Role::Metadata)
        .unwrap();
    selection.input = fixture.path("swapped-noctium.json");
    fs::write(&selection.input, swapped_metadata.to_string()).unwrap();
    let rejected = fixture.path("swapped-either-bools");
    assert_eq!(
        failure(assemble(swapped_recipe, &rejected)),
        "plan_mismatch"
    );
    assert!(!rejected.exists());

    for (role, filename) in [
        (
            Role::WitnessBinding,
            "CompositeEitherInput.echo.witness.json",
        ),
        (
            Role::WitnessControl,
            "CompositeEitherInput.echo.witness.control.json",
        ),
    ] {
        let original = verified.file(role).unwrap();
        let sibling = fs::read(directory.join(filename)).unwrap();
        assert!(sibling.len() > original.len());
        let path = &manifest
            .entries
            .iter()
            .find(|entry| entry.role == role)
            .unwrap()
            .path;
        fs::write(bundle_path.join(path), sibling).unwrap();
        assert_eq!(
            failure(artifacts::verify(&bundle_path, Some(&pin))),
            "limit_exceeded"
        );
        fs::write(bundle_path.join(path), original).unwrap();
    }

    let schema = &input_schema["layout"];
    let value = json!({"kind":"struct", "id":schema["id"], "fields":[
        {"name":"is_left","value":{"kind":"bool","value":true}},
        {"name":"left","value":{"kind":"bool","value":false}},
        {"name":"right","value":{"kind":"struct","id":schema["fields"][2]["layout"]["id"],"fields":[
            {"name":"is_some","value":{"kind":"bool","value":true}},
            {"name":"value","value":{"kind":"uint","maximum":"255","value":"255"}}
        ]}}
    ]});
    let mut session = Session::from_json_with_invocation_target(
        control,
        BTreeMap::from([("value".into(), value)]),
        Context {
            protocol_version: 1,
            namespace: "noctium".into(),
            base_revision: "r0".into(),
            attempt_id: "b".repeat(64),
            capabilities: vec![Capability {
                id: "commit".into(),
                namespace: "noctium".into(),
                key_prefix: "noctium/".into(),
                operations: vec![host::CAS.into()],
            }],
            operations: vec![],
            providers: vec![],
            commit_capability: "commit".into(),
            limits: Limits::default(),
        },
        Some(&artifacts::digest(binding_bytes)),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: entrypoint.into(),
        }),
    )
    .unwrap();
    assert_eq!(session.advance().unwrap()["status"], "completed");
}

#[test]
#[ignore = "requires fresh OpaqueGenericCircuit artifacts and Compact oracle"]
fn opaque_generic_selected_exports_bind_separate_bundles() {
    use coin_structure::contract::ContractAddress;
    use noctium_runtime::{
        Plan, Value as RuntimeValue, check, create_state, load_circuit, prepare,
    };
    use std::collections::BTreeMap;

    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_OPAQUE_GENERIC_CIRCUIT_DIR")
            .expect("NOCTIUM_OPAQUE_GENERIC_CIRCUIT_DIR"),
    );
    let oracle_bytes = fs::read(
        std::env::var_os("NOCTIUM_OPAQUE_GENERIC_COMPACT_ORACLE")
            .expect("NOCTIUM_OPAQUE_GENERIC_COMPACT_ORACLE"),
    )
    .unwrap();
    let oracle: Value = serde_json::from_slice(&oracle_bytes).unwrap();
    let source = include_bytes!("../../tests/modules/OpaqueGenericCircuit.lean");
    assert_eq!(oracle["string"], json!([65, 0, 66]));
    assert_eq!(oracle["bytes"], json!([0, 255, 0, 1]));
    assert_eq!(oracle["signatures"].as_array().unwrap().len(), 2);

    let fixture = Fixture::new();
    let metadata_bytes = fs::read(directory.join("noctium.json")).unwrap();
    let metadata: Value = serde_json::from_slice(&metadata_bytes).unwrap();
    let exports = metadata["contracts"][0]["entrypoints"].as_array().unwrap();
    assert_eq!(exports.len(), 2);
    fs::write(fixture.path("Contract.lean"), source).unwrap();
    fs::write(fixture.path("noctium.json"), &metadata_bytes).unwrap();

    let cases = [
        (
            "echoString",
            "string_identity",
            "OpaqueString",
            "string",
            "echoBytes",
        ),
        (
            "echoBytes",
            "bytes_identity",
            "OpaqueBytes",
            "Uint8Array",
            "echoString",
        ),
    ];
    for entrypoint in ["echoString", "echoBytes"] {
        let stem = format!("OpaqueGenericCircuit.{entrypoint}");
        for extension in ["impact.json", "zkir"] {
            let name = format!("{stem}.{extension}");
            fs::copy(directory.join(&name), fixture.path(&name)).unwrap();
        }
    }
    for (entrypoint, compact_name, native_type, compact_type, sibling) in cases {
        let stem = format!("OpaqueGenericCircuit.{entrypoint}");
        let plan_file = format!("{stem}.impact.json");
        let circuit_file = format!("{stem}.zkir");
        let plan_bytes = fs::read(directory.join(&plan_file)).unwrap();
        let circuit_bytes = fs::read(directory.join(&circuit_file)).unwrap();
        let export = exports
            .iter()
            .find(|item| item["name"] == entrypoint)
            .unwrap();
        let compact = oracle["signatures"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| item["name"] == compact_name)
            .unwrap();
        let plan_json: Value = serde_json::from_slice(&plan_bytes).unwrap();
        assert_eq!(export["nativePlanFile"], plan_file);
        assert_eq!(export["nativeCircuitFile"], circuit_file);
        assert_eq!(export["nativePlanSha256"], artifacts::digest(&plan_bytes));
        assert_eq!(plan_json["entrypoint"], entrypoint);
        assert_eq!(plan_json["circuit"]["inputs"].as_array().unwrap().len(), 1);
        assert_eq!(plan_json["circuit"]["outputs"].as_array().unwrap().len(), 1);
        assert_eq!(plan_json["returns"].as_array().unwrap().len(), 1);
        assert_eq!(export["returns"].as_array().unwrap().len(), 1);
        assert_eq!(
            plan_json["circuit"]["inputs"][0]["name"],
            compact["arguments"][0]["name"]
        );
        assert_eq!(plan_json["circuit"]["inputs"][0]["name"], "value");
        assert_eq!(plan_json["circuit"]["inputs"][0]["type"], native_type);
        assert_eq!(plan_json["circuit"]["outputs"][0]["type"], native_type);
        assert_eq!(plan_json["returns"][0]["type"], native_type);
        assert_eq!(export["returns"][0]["type"], native_type);
        assert_eq!(compact["arguments"].as_array().unwrap().len(), 1);
        assert_eq!(compact["arguments"][0]["typeName"], "Opaque");
        assert_eq!(compact["arguments"][0]["tsType"], compact_type);
        assert_eq!(compact["resultType"]["typeName"], "Opaque");
        assert_eq!(compact["resultType"]["tsType"], compact_type);

        let recipe = || {
            let mut recipe = fixture.operation_recipe(entrypoint, &"c".repeat(64));
            for selection in &mut recipe.files {
                match selection.role {
                    Role::Source => {
                        selection.name = "tests/modules/OpaqueGenericCircuit.lean".into()
                    }
                    Role::Plan => {
                        selection.name = plan_file.clone();
                        selection.input = fixture.path(&plan_file);
                    }
                    Role::Circuit => {
                        selection.name = circuit_file.clone();
                        selection.input = fixture.path(&circuit_file);
                    }
                    _ => {}
                }
            }
            recipe
        };
        let bundle_path = fixture.path(&format!("{entrypoint}-bundle"));
        let manifest = assemble(recipe(), &bundle_path).unwrap();
        let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
        println!("{entrypoint} manifest SHA-256: {pin}");
        let verified = artifacts::verify(&bundle_path, Some(&pin)).unwrap();
        assert_eq!(
            verified
                .source("tests/modules/OpaqueGenericCircuit.lean")
                .unwrap(),
            source
        );
        assert_eq!(verified.file(Role::Plan).unwrap(), plan_bytes);
        assert_eq!(verified.file(Role::Circuit).unwrap(), circuit_bytes);
        assert_eq!(verified.file(Role::Metadata).unwrap(), metadata_bytes);
        let plan: Plan = serde_json::from_slice(verified.file(Role::Plan).unwrap()).unwrap();
        let circuit = load_circuit(verified.file(Role::Circuit).unwrap()).unwrap();
        let expected = if entrypoint == "echoString" {
            RuntimeValue::OpaqueString("A\0B".into())
        } else {
            RuntimeValue::OpaqueBytes(vec![0, 255, 0, 1])
        };
        let input = BTreeMap::from([("value".into(), expected.public_json())]);
        let initial = create_state(&plan, &BTreeMap::new()).unwrap();
        let execution = prepare(
            &plan,
            &input,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
        .unwrap();
        assert_eq!(
            check(&execution, &circuit).unwrap(),
            execution.activity_schedule
        );
        assert_eq!(execution.returns()[0].0, entrypoint);
        assert_eq!(execution.returns()[0].1, expected);
        assert_eq!(execution.returns_json()[entrypoint], expected.public_json());

        let mut swapped = recipe();
        swapped
            .files
            .iter_mut()
            .find(|item| item.role == Role::Plan)
            .unwrap()
            .input = fixture.path(&format!("OpaqueGenericCircuit.{sibling}.impact.json"));
        let rejected = fixture.path(&format!("{entrypoint}-swapped-plan"));
        assert_eq!(failure(assemble(swapped, &rejected)), "plan_mismatch");
        assert!(!rejected.exists());

        let mut tampered = metadata.clone();
        let entry = tampered["contracts"][0]["entrypoints"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|item| item["name"] == entrypoint)
            .unwrap();
        entry["returns"][0]["type"] = json!(if native_type == "OpaqueString" {
            "OpaqueBytes"
        } else {
            "OpaqueString"
        });
        fs::write(
            bundle_path.join("schema/noctium.json"),
            serde_json::to_vec(&tampered).unwrap(),
        )
        .unwrap();
        assert_eq!(
            failure(artifacts::verify(&bundle_path, Some(&pin))),
            "digest_mismatch"
        );
    }
}

#[test]
#[ignore = "requires fresh ReadableUnitBindings artifacts and Compact contract-info"]
fn unit_maybe_export_metadata_authenticates_distinct_tag_sources() {
    let compact_info = PathBuf::from(std::env::var("NOCTIUM_UNIT_MAYBE_COMPACT_INFO").unwrap());
    let compact: Value = serde_json::from_slice(&fs::read(compact_info).unwrap()).unwrap();
    assert_eq!(compact["compiler-version"], "0.38.0");
    assert_eq!(
        compact["compiler-commit"],
        "d542da7d7b9ea109ecf73f44eca43e7bdeedcc56"
    );
    assert_eq!(compact["runtime-version"], "0.23.0");
    let export = compact["circuits"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["name"] == "update")
        .unwrap();
    let result = &export["result-type"];
    assert_eq!(result["type-name"], "Tuple");
    let logical = result["types"].as_array().unwrap();
    assert_eq!(logical.len(), 3);
    assert_eq!(logical[0]["type-name"], "Field");
    for maybe in &logical[1..] {
        assert_eq!(maybe["type-name"], "Struct");
        assert_eq!(maybe["name"], "Maybe");
        assert_eq!(maybe["elements"][0]["name"], "is_some");
        assert_eq!(maybe["elements"][0]["type"]["type-name"], "Boolean");
        assert_eq!(maybe["elements"][1]["name"], "value");
        assert_eq!(
            maybe["elements"][1]["type"],
            json!({"type-name":"Tuple", "types":[]})
        );
    }

    native_unit_maybe_export_metadata_binds_both_tags();
}

#[test]
#[ignore = "requires fresh ReadableUnitBindings artifacts"]
fn native_unit_maybe_export_metadata_binds_both_tags() {
    let directory = PathBuf::from(std::env::var("NOCTIUM_UNIT_BINDINGS_DIR").unwrap());
    let metadata_bytes = fs::read(directory.join("noctium.json")).unwrap();
    let metadata: Value = serde_json::from_slice(&metadata_bytes).unwrap();
    let entry = metadata["contracts"][0]["entrypoints"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["name"] == "update")
        .unwrap();
    let views = entry["returnViews"].as_array().unwrap();
    assert_eq!(views.len(), 2);
    let returns = entry["returns"].as_array().unwrap();
    assert_eq!(returns.len(), 3);
    assert_eq!(returns[0]["expression"]["name"], "result.result");
    let tag_sources = ["result.presentUnit.is_some", "result.absentUnit.is_some"];
    for (index, name) in ["presentUnit", "absentUnit"].into_iter().enumerate() {
        let view = views.iter().find(|view| view["name"] == name).unwrap();
        assert_eq!(view["schema"]["counts"]["leaves"], 1);
        assert_eq!(
            view["schema"]["layout"]["fields"][0]["layout"]["leaf"]["kind"],
            "bool"
        );
        assert_eq!(
            view["schema"]["layout"]["fields"][1]["layout"]["kind"],
            "unit"
        );
        assert_eq!(view["fields"][0], returns[index + 1]["name"]);
        assert_eq!(returns[index + 1]["expression"]["name"], tag_sources[index]);
    }
    assert_ne!(views[0]["fields"][0], views[1]["fields"][0]);

    let plan: Value = serde_json::from_slice(
        &fs::read(directory.join("ReadableUnitBindings.update.impact.json")).unwrap(),
    )
    .unwrap();
    let physical = plan["circuit"]["outputs"].as_array().unwrap();
    assert_eq!(physical.len(), 3, "Unit payloads have no physical leaves");
    assert_eq!(
        physical
            .iter()
            .map(|output| output["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["result.result", tag_sources[0], tag_sources[1]]
    );
    assert!(physical.iter().all(|output| output["type"] == "Native"));
    let binding: Value = serde_json::from_slice(
        &fs::read(directory.join("ReadableUnitBindings.update.witness.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(binding["circuitOutputs"].as_array().unwrap().len(), 3);

    let fixture = Fixture::new();
    fs::write(
        fixture.path("Contract.lean"),
        include_bytes!("../../tests/ReadableUnitBindings.lean"),
    )
    .unwrap();
    fs::write(
        fixture.path("target.json"),
        include_bytes!("../../profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"),
    )
    .unwrap();
    fs::write(fixture.path("noctium.json"), &metadata_bytes).unwrap();
    let recipe = || {
        let mut recipe = fixture.recipe();
        recipe.files.retain_mut(|selection| match selection.role {
            Role::Source => {
                selection.name = "tests/ReadableUnitBindings.lean".into();
                true
            }
            Role::Circuit | Role::Plan => false,
            _ => true,
        });
        for (role, name) in [
            (Role::Circuit, "ReadableUnitBindings.update.zkir"),
            (Role::Plan, "ReadableUnitBindings.update.impact.json"),
            (
                Role::WitnessBinding,
                "ReadableUnitBindings.update.witness.json",
            ),
            (
                Role::WitnessControl,
                "ReadableUnitBindings.update.witness.control.json",
            ),
        ] {
            recipe.files.push(Selection {
                role,
                name: name.into(),
                input: directory.join(name),
            });
        }
        recipe
    };
    let bundle = fixture.path("unit-maybe-bundle");
    let manifest = assemble(recipe(), &bundle).unwrap();
    let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
    let verified = artifacts::verify(&bundle, Some(&pin)).unwrap();
    assert_eq!(verified.file(Role::Metadata).unwrap(), metadata_bytes);

    let mut swapped = metadata;
    let returns = swapped["contracts"][0]["entrypoints"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|entry| entry["name"] == "update")
        .unwrap()["returns"]
        .as_array_mut()
        .unwrap();
    returns[1]["expression"]["name"] = json!(tag_sources[1]);
    fs::write(fixture.path("noctium.json"), swapped.to_string()).unwrap();
    let rejected = fixture.path("swapped-unit-tag");
    assert_eq!(failure(assemble(recipe(), &rejected)), "plan_mismatch");
    assert!(!rejected.exists());
    println!("ReadableUnitBindings.update manifest SHA-256: {pin}");
}
