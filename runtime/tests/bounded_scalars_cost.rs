#[path = "common/input.rs"]
mod input;
#[path = "common/refusal.rs"]
mod refusal;
use input::input_path;
use refusal::refused;
// Local measurement only. The parent creates keys once; every proving trial
// loads the same key in a fresh process. This test is ignored by normal CI.
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Execution, Plan, artifacts::digest, check, create_state, prepare, proof::TrustedParameters,
    zkir::IrSource,
};
use onchain_runtime::state::{ChargedState, StateValue};
use rand::rngs::OsRng;
use serde_json::json;
use serialize::{tagged_deserialize, tagged_serialize};
use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    time::{Instant, SystemTime, UNIX_EPOCH},
};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, ProverKey, VerifierKey, Zkir},
};

const SOURCE: &[u8] = include_bytes!("../../examples/BoundedScalars.lean");
const PROFILE: &[u8] =
    include_bytes!("../../profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json");
const SOURCE_SHA: &str = "e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e";
const PROFILE_SHA: &str = "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871";
const MANIFEST_SHA: [&str; 2] = [
    "3f33edf973b476d9cca7a8913b9aa41da24e7d9b8a085e501aca426471dde208",
    "3f33edf973b476d9cca7a8913b9aa41da24e7d9b8a085e501aca426471dde208",
];
const IMPACT_SHA: &str = "e1d29e220ab016de0df7366381ae4c634a4fdad193e34a1387ff8d3d328d1f2c";
const SRS_SHA: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
const ZKIR_SHA: [&str; 2] = [
    "42295d09dfeaf9420f607ea848875522a867dd6f34ce5e7c97c35b393b3c1364",
    "7dc1f3afba1e67d76f8fbfa0229b599f1a654a0974e7a0b91e2c19f0b34a66f6",
];
const VK_SHA: [&str; 2] = [
    "d8f9d926a3fd6b9edf6dcf59978727b9ea2b39d494f59e060840ce3fd9af4326",
    "971d1d159a44a4e5b7a634ca1ba56e98906d18e9e819463b6ac1eccd1aedafda",
];
const NAMES: [&str; 2] = ["baseline", "optimized"];

fn pinned_file(path: &Path, sha: &str) -> Vec<u8> {
    let bytes = fs::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    assert_eq!(digest(&bytes), sha, "changed {}", path.display());
    bytes
}

fn artifacts(dir: &Path, index: usize) -> (Plan, IrSource) {
    pinned_file(&dir.join("noctium.json"), MANIFEST_SHA[index]);
    let impact = pinned_file(&dir.join("BoundedScalars.apply.impact.json"), IMPACT_SHA);
    let zkir = pinned_file(&dir.join("BoundedScalars.apply.zkir"), ZKIR_SHA[index]);
    let plan: Plan = serde_json::from_slice(&impact).unwrap();
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref()
    ));
    let circuit = IrSource::load(zkir.as_slice()).unwrap();
    assert_eq!(circuit.k(), 9);
    (plan, circuit)
}

fn prepared(plan: &Plan, state: &ChargedState<Db>, expected: u32) -> Execution {
    prepare(
        plan,
        &BTreeMap::from([
            ("expected".into(), json!(expected.to_string())),
            ("left".into(), json!("255")),
            ("right".into(), json!("255")),
        ]),
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap()
}

fn statement(execution: &Execution) -> Vec<Fr> {
    assert!(execution.activity_schedule.iter().all(Option::is_none));
    let (commitment, _) = execution.preimage.communications_commitment.unwrap();
    [execution.preimage.binding_input, commitment]
        .into_iter()
        .chain(execution.preimage.public_transcript_inputs.iter().copied())
        .collect()
}

fn execution(plan: &Plan, circuit: &IrSource) -> (Execution, Vec<Fr>) {
    let initial = create_state(plan, &BTreeMap::from([("total".into(), json!("0"))])).unwrap();
    let accepted = prepared(plan, &initial, 510);
    assert_eq!(
        check(&accepted, circuit).unwrap(),
        accepted.activity_schedule
    );
    let StateValue::Array(cells) = accepted.after.state.get_ref() else {
        panic!("expected state array")
    };
    let StateValue::Cell(value) = cells.get(0).unwrap() else {
        panic!("expected total cell")
    };
    assert_eq!(**value, AlignedValue::from(510u16));
    assert!(accepted.returns().is_empty());
    assert_eq!(
        accepted.preimage.private_transcript,
        [255u64, 255].map(Fr::from)
    );
    assert_eq!(
        accepted.preimage.public_transcript_outputs,
        [510u64, 0].map(Fr::from)
    );
    let rejected = prepared(plan, &initial, 509);
    refused(rejected.preimage.check(circuit), "Failed direct assertion");
    let stale = prepared(plan, &accepted.after.state, 510);
    refused(stale.preimage.check(circuit), "Failed direct assertion");
    let accepted_statement = statement(&accepted);
    let rejected_statement = statement(&rejected);
    assert_eq!(accepted_statement[..2], rejected_statement[..2]);
    assert_eq!(accepted_statement[6], Fr::from(510u64));
    assert_eq!(rejected_statement[6], Fr::from(509u64));
    (accepted, accepted_statement)
}

fn serialized<T: serialize::Serializable + serialize::Tagged>(value: &T) -> Vec<u8> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes).unwrap();
    bytes
}

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).expect("remove owned measurement keys");
    }
}

fn measured_child(index: usize, scratch: &Path, warmup: bool, pair: usize) -> serde_json::Value {
    let executable = env::current_exe().unwrap();
    // /usr/bin/time -l calls a restricted sysctl on managed macOS hosts.
    // Python's getrusage reports the direct child's maximum RSS without it.
    let mut command = Command::new("python3");
    let output = command
        .args([
            "-c",
            "import resource, subprocess, sys\np = subprocess.run(sys.argv[1:])\nprint('PEAK_RSS', resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, file=sys.stderr)\nsys.exit(p.returncode)",
        ])
        .arg(executable)
        .args([
            "--ignored",
            "--exact",
            "prove_worker",
            "--nocapture",
            "--test-threads=1",
        ])
        .env("NOCTIUM_BOUNDED_SCALARS_COST_WORKER", NAMES[index])
        .env("NOCTIUM_BOUNDED_SCALARS_COST_KEYS", scratch)
        .output()
        .expect("run fresh proving worker under /usr/bin/time");
    assert!(
        output.status.success(),
        "{} worker failed: {} {}",
        NAMES[index],
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    let result = stdout
        .lines()
        .find_map(|line| line.split_once("COST_RESULT ").map(|(_, result)| result))
        .unwrap_or_else(|| panic!("missing worker result: {stdout}"));
    let mut result: serde_json::Value = serde_json::from_str(result).unwrap();
    let peak = stderr
        .lines()
        .find_map(|line| line.trim().strip_prefix("PEAK_RSS "))
        .and_then(|number| number.parse::<u64>().ok())
        .unwrap_or_else(|| panic!("missing child RSS: {stderr}"));
    result["peakRss"] = json!(peak);
    result["peakRssUnit"] = json!(if cfg!(target_os = "macos") {
        "bytes"
    } else {
        "KiB"
    });
    result["pair"] = json!(pair);
    result["warmup"] = json!(warmup);
    result
}

#[test]
#[ignore = "local measured proving-cost run needs pinned artifacts and official K9 SRS"]
fn measure_cost() {
    assert_eq!(digest(SOURCE), SOURCE_SHA);
    assert_eq!(digest(PROFILE), PROFILE_SHA);
    let srs = pinned_file(
        &input_path(
            "NOCTIUM_BOUNDED_SCALARS_PROOF_SRS",
            "the K9 parameter file bls_midnight_2p9",
        ),
        SRS_SHA,
    );
    let parameters = TrustedParameters::from_bytes(&srs, 9, SRS_SHA).unwrap();
    let root = input_path(
        "NOCTIUM_BOUNDED_SCALARS_COST_DIR",
        "a directory with the outputs bs-baseline and bs-optimized",
    );
    let mut statements = Vec::new();
    let parent = PathBuf::from("build/experiments");
    fs::create_dir_all(&parent).unwrap();
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let scratch = Scratch(parent.join(format!(
        "bounded-scalars-measured-{}-{nonce}",
        std::process::id()
    )));
    fs::create_dir(&scratch.0).unwrap();
    for (index, name) in NAMES.iter().enumerate() {
        let (plan, circuit) = artifacts(&root.join(format!("bs-{name}")), index);
        let (accepted, public) = execution(&plan, &circuit);
        let (pk, vk) = block_on(circuit.keygen(&parameters)).unwrap();
        let vk_bytes = serialized(&vk);
        assert_eq!(digest(&vk_bytes), VK_SHA[index]);
        fs::write(scratch.0.join(format!("{name}.pk")), serialized(&pk)).unwrap();
        fs::write(scratch.0.join(format!("{name}.vk")), vk_bytes).unwrap();
        let mut statement_bytes = Vec::new();
        for field in &public {
            statement_bytes.extend(serialized(field));
        }
        statements.push(digest(&statement_bytes));
        assert_eq!(
            accepted.preimage.public_transcript_inputs.len(),
            public.len() - 2
        );
    }
    assert_eq!(
        statements[0], statements[1],
        "ordered public statement differs"
    );
    let mut trials = Vec::new();
    // The first pair warms both relations. Subsequent pairs alternate AB/BA.
    for pair in 0..=20 {
        let order = if pair % 2 == 0 { [0, 1] } else { [1, 0] };
        for index in order {
            trials.push(measured_child(index, &scratch.0, pair == 0, pair));
        }
    }
    println!(
        "COST_SUMMARY {}",
        json!({
            "operation": "BoundedScalars.apply",
            "sourceSha256": SOURCE_SHA, "profileSha256": PROFILE_SHA,
            "manifestSha256": MANIFEST_SHA, "impactSha256": IMPACT_SHA,
            "zkirSha256": ZKIR_SHA, "verifierKeySha256": VK_SHA,
            "srsSha256": SRS_SHA, "statementSha256": statements[0],
            "measurement": "Instant around native prove call only; key generation outside timing",
            "rssScope": "peak child process includes circuit, SRS, key, preparation, proof, verification and runtime",
            "trials": trials,
        })
    );
}

#[test]
#[ignore = "spawned only by measure_cost"]
fn prove_worker() {
    let name = env::var("NOCTIUM_BOUNDED_SCALARS_COST_WORKER")
        .expect("NOCTIUM_BOUNDED_SCALARS_COST_WORKER: only measure_cost starts this test");
    let index = NAMES
        .iter()
        .position(|candidate| *candidate == name)
        .unwrap();
    assert_eq!(digest(SOURCE), SOURCE_SHA);
    assert_eq!(digest(PROFILE), PROFILE_SHA);
    let root = input_path(
        "NOCTIUM_BOUNDED_SCALARS_COST_DIR",
        "a directory with the outputs bs-baseline and bs-optimized",
    );
    let keys = input_path(
        "NOCTIUM_BOUNDED_SCALARS_COST_KEYS",
        "the key directory that measure_cost writes",
    );
    let (plan, circuit) = artifacts(&root.join(format!("bs-{name}")), index);
    let (accepted, public) = execution(&plan, &circuit);
    let srs = pinned_file(
        &input_path(
            "NOCTIUM_BOUNDED_SCALARS_PROOF_SRS",
            "the K9 parameter file bls_midnight_2p9",
        ),
        SRS_SHA,
    );
    let parameters = TrustedParameters::from_bytes(&srs, 9, SRS_SHA).unwrap();
    let verifier_parameters = ParamsVerifier::read(srs.as_slice()).unwrap();
    let pk: ProverKey<IrSource> = tagged_deserialize(
        fs::read(keys.join(format!("{name}.pk")))
            .unwrap()
            .as_slice(),
    )
    .unwrap();
    let vk_bytes = pinned_file(&keys.join(format!("{name}.vk")), VK_SHA[index]);
    let vk: VerifierKey = tagged_deserialize(vk_bytes.as_slice()).unwrap();
    let start = Instant::now();
    let (proof, proved_statement, activity) =
        block_on(circuit.prove(OsRng, &parameters, pk, &accepted.preimage)).unwrap();
    let elapsed = start.elapsed();
    assert_eq!(activity, accepted.activity_schedule);
    assert_eq!(proved_statement, public);
    vk.verify(&verifier_parameters, &proof, public.iter().copied())
        .unwrap();
    let mut wrong = public.clone();
    wrong[6] = Fr::from(509u64);
    refused(
        vk.verify(&verifier_parameters, &proof, wrong.into_iter()),
        "Invalid outer proof",
    );
    println!(
        "COST_RESULT {}",
        json!({
            "relation": name, "proveNanoseconds": elapsed.as_nanos(), "verified": true
        })
    );
}
