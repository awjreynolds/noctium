//! Real-key qualification, opt in with the three NOCTIUM_TEST_* fixture paths/digest.
use noctium_runtime::{
    artifacts::{self, Role},
    assembly, circuit_keys,
};
use rand::{Rng, rngs::OsRng};
use serde_json::Value as Json;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

struct Directory(PathBuf);
impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn copy(source: &Path, destination: &Path) {
    fs::create_dir(destination).unwrap();
    for item in fs::read_dir(source).unwrap() {
        let item = item.unwrap();
        let kind = item.file_type().unwrap();
        assert!(!kind.is_symlink());
        if kind.is_dir() {
            copy(&item.path(), &destination.join(item.file_name()));
        } else {
            fs::copy(item.path(), destination.join(item.file_name())).unwrap();
        }
    }
}
fn cli(
    bundle: &Path,
    digest: &str,
    config: &Path,
    chain_parameters: &Path,
    output: &Path,
) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_noctium-assemble"))
        .arg("--bundle")
        .arg(bundle)
        .args(["--manifest-sha256", digest, "--config"])
        .arg(config)
        .arg("--chain-params")
        .arg(chain_parameters)
        .args(["--ttl-unix", "2000000000"])
        .arg(output)
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .env(
            "MIDNIGHT_PP",
            std::env::var_os("MIDNIGHT_PP").expect("MIDNIGHT_PP"),
        )
        .output()
        .unwrap()
}

fn check_deployment(directory: &Path) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_noctium-runtime"))
        .arg(directory)
        .arg("--check-deployment")
        .output()
        .unwrap()
}

fn every_submitted_file_is_checked(directory: &Path, other: &Path) {
    let accepted = check_deployment(directory);
    let errors = String::from_utf8_lossy(&accepted.stderr);
    assert!(accepted.status.success(), "{errors}");
    let summary: Json = serde_json::from_slice(&accepted.stdout).unwrap();
    assert_eq!(summary["deploymentFilesChecked"], true);
    let last_byte_changed = |name: &str| {
        let mut bytes = fs::read(directory.join(name)).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        bytes
    };
    let of_other = |name: &str| fs::read(other.join(name)).unwrap();
    for (name, replacement, reason) in [
        (
            "keys/claim.verifier",
            last_byte_changed("keys/claim.verifier"),
            "verifier key was not made from this circuit",
        ),
        (
            "keys/claim.prover",
            last_byte_changed("keys/claim.prover"),
            "prover key was not made from this circuit",
        ),
        (
            "zkir/claim.bzkir",
            last_byte_changed("zkir/claim.bzkir"),
            "binary circuit differs from the checked circuit",
        ),
        (
            "deploy-intent.bin",
            of_other("deploy-intent.bin"),
            "deployment intent",
        ),
        (
            "call-intent.bin",
            of_other("call-intent.bin"),
            "call intent",
        ),
    ] {
        let path = directory.join(name);
        let original = fs::read(&path).unwrap();
        assert_ne!(original, replacement, "{name}");
        fs::write(&path, replacement).unwrap();
        let refused = check_deployment(directory);
        let errors = String::from_utf8_lossy(&refused.stderr);
        assert!(!refused.status.success(), "{name}");
        assert!(refused.stdout.is_empty(), "{name}");
        assert!(errors.contains(reason), "{name}: {errors}");
        fs::write(&path, original).unwrap();
    }
}

#[test]
#[ignore = "requires pinned real-key bundle and separate private qualification config"]
fn verified_assembly_authenticates_before_private_access_and_keeps_verified_bytes() {
    let source =
        PathBuf::from(std::env::var_os("NOCTIUM_TEST_BUNDLE").expect("NOCTIUM_TEST_BUNDLE"));
    let digest =
        std::env::var("NOCTIUM_TEST_MANIFEST_SHA256").expect("NOCTIUM_TEST_MANIFEST_SHA256");
    let config_path = PathBuf::from(
        std::env::var_os("NOCTIUM_TEST_PRIVATE_CONFIG").expect("NOCTIUM_TEST_PRIVATE_CONFIG"),
    );
    let mut root = Directory(std::env::temp_dir().join(format!(
        "noctium-verified-assembly-{}",
        OsRng.r#gen::<u64>()
    )));
    fs::create_dir(&root.0).unwrap();
    root.0 = fs::canonicalize(&root.0).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&root.0, fs::Permissions::from_mode(0o700)).unwrap();
    }
    let bundle_path = root.0.join("bundle");
    copy(&source, &bundle_path);
    let config = fs::read(&config_path).unwrap();
    let verified = artifacts::verify(&bundle_path, Some(&digest)).unwrap();
    let chain_parameters = ledger::structure::INITIAL_PARAMETERS;
    let mut encoded_parameters = Vec::new();
    serialize::tagged_serialize(&chain_parameters, &mut encoded_parameters).unwrap();
    let parameters_path = root.0.join("chain.params");
    fs::write(&parameters_path, &encoded_parameters).unwrap();
    let accepted_path = root.0.join("accepted");
    let accepted = cli(
        &bundle_path,
        &digest,
        &config_path,
        &parameters_path,
        &accepted_path,
    );
    assert!(
        accepted.status.success(),
        "{}",
        String::from_utf8_lossy(&accepted.stderr)
    );
    let summary: Json = serde_json::from_slice(&accepted.stdout).unwrap();
    assert_eq!(summary["officialConstructorPreimageChecked"], true);
    assert_eq!(summary["nodeInvoked"], false);
    assert_eq!(
        fs::read(accepted_path.join("source-plan.json")).unwrap(),
        verified.file(Role::Plan).unwrap()
    );
    let missing_private = root.0.join("private-config-must-not-be-opened.json");
    let wrong_digest_output = root.0.join("wrong-digest");
    let wrong = cli(
        &bundle_path,
        &"0".repeat(64),
        &missing_private,
        &parameters_path,
        &wrong_digest_output,
    );
    assert!(!wrong.status.success());
    assert!(wrong.stdout.is_empty());
    assert!(!wrong_digest_output.exists());
    assert!(
        String::from_utf8(wrong.stderr)
            .unwrap()
            .contains("manifest_digest_mismatch")
    );
    for (index, relative) in [
        "plan/entrypoint.impact.json",
        "keys/entrypoint.prover",
        "profile/target.json",
    ]
    .into_iter()
    .enumerate()
    {
        let path = bundle_path.join(relative);
        let original = fs::read(&path).unwrap();
        let mut altered = original.clone();
        altered[0] ^= 1;
        fs::write(&path, &altered).unwrap();
        let rejected_output = root.0.join(format!("tampered-{index}"));
        let rejected = cli(
            &bundle_path,
            &digest,
            &missing_private,
            &parameters_path,
            &rejected_output,
        );
        assert!(!rejected.status.success());
        assert!(rejected.stdout.is_empty());
        assert!(!rejected_output.exists());
        assert!(
            String::from_utf8(rejected.stderr)
                .unwrap()
                .contains("digest_mismatch")
        );
        fs::write(path, original).unwrap();
    }
    // Once verified, no mutable public path is opened again, even if all files disappear.
    fs::remove_dir_all(&bundle_path).unwrap();
    let retained_path = root.0.join("retained");
    let parameters = circuit_keys::local_parameters().unwrap();
    let retained = assembly::assemble_verified(
        &verified,
        &config,
        &encoded_parameters,
        2_000_000_000,
        &parameters,
        &retained_path,
    )
    .unwrap();
    assert_eq!(retained["officialConstructorPreimageChecked"], true);
    assert_eq!(
        retained["predictedStateSha256"],
        summary["predictedStateSha256"]
    );
    for (role, name) in [
        (Role::Metadata, "noctium.json"),
        (Role::Plan, "source-plan.json"),
        (Role::Circuit, "zkir/claim.zkir"),
        (Role::ProverKey, "keys/claim.prover"),
        (Role::VerifierKey, "keys/claim.verifier"),
    ] {
        assert_eq!(
            fs::read(retained_path.join(name)).unwrap(),
            verified.file(role).unwrap()
        );
    }
    assert_eq!(
        fs::read(retained_path.join("ledger.params")).unwrap(),
        encoded_parameters
    );
    every_submitted_file_is_checked(&retained_path, &accepted_path);
}
