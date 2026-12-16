#![cfg(feature = "zkir-330")]

use noctium_runtime::artifacts::{self, ContractBundleSet, Recipe, Role, Selection};
use noctium_runtime::profile;
use serde_json::json;
use transient_crypto::proofs::Zkir;
use std::{fs, path::{Path, PathBuf}};

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn selection(role: Role, name: impl Into<String>, input: impl Into<PathBuf>) -> Selection {
    Selection { role, name: name.into(), input: input.into() }
}

fn recipe(native: &Path, scratch: &Path, operation: &str) -> Recipe {
    let prefix = format!("PagedOpaqueBridge.{operation}");
    Recipe {
        schema_version: 1,
        compiler_revision: "c".repeat(40),
        files: vec![
            selection(Role::Source, "tests/PagedOpaqueBridge.lean",
                fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("../tests/PagedOpaqueBridge.lean")).unwrap()),
            selection(Role::Circuit, format!("{prefix}.zkir"), native.join(format!("{prefix}.zkir"))),
            selection(Role::Plan, format!("{prefix}.impact.json"), native.join(format!("{prefix}.impact.json"))),
            selection(Role::Metadata, "noctium.json", native.join("noctium.json")),
            selection(Role::Abi, "noctium_runtime.h", scratch.join("abi.h")),
            selection(Role::Profile, "target.json", scratch.join("target.json")),
            selection(Role::LedgerParameters, "ledger.params", scratch.join("ledger.params")),
            selection(Role::ProverKey, "entrypoint.prover", scratch.join("entry.prover")),
            selection(Role::VerifierKey, "entrypoint.verifier", scratch.join("entry.verifier")),
            selection(Role::Toolchain, "native-zkir.json", scratch.join("tool.json")),
        ],
    }
}

#[test]
#[ignore = "requires locally compiled Noctium source fixture"]
fn compiled_paged_bridge_requires_pinned_complete_bundle_set() {
    let native = PathBuf::from(std::env::var_os("NOCTIUM_PAGED_BRIDGE_DIR")
        .expect("NOCTIUM_PAGED_BRIDGE_DIR"));
    let final_relation = noctium_runtime::zkir::IrSource::load(
        fs::read(native.join("PagedOpaqueBridge.finalize.zkir")).unwrap().as_slice()).unwrap();
    println!("compiled Finalize relation k={}", final_relation.k());
    let mut scratch = Scratch(std::env::temp_dir().join(format!(
        "noctium-paged-bundle-{}", std::process::id())));
    assert!(!scratch.0.exists());
    fs::create_dir(&scratch.0).unwrap();
    scratch.0 = fs::canonicalize(&scratch.0).unwrap();
    fs::write(scratch.0.join("abi.h"),
        b"#define NOCTIUM_ABI_VERSION 1u\nint noctium_session_begin(void);\n").unwrap();
    fs::write(scratch.0.join("target.json"), profile::target_json().to_string()).unwrap();
    fs::write(scratch.0.join("ledger.params"), b"public ledger parameters").unwrap();
    fs::write(scratch.0.join("entry.prover"), b"synthetic public prover key").unwrap();
    fs::write(scratch.0.join("entry.verifier"), b"synthetic public verifier key").unwrap();
    fs::write(scratch.0.join("tool.json"), json!({
        "repository":"local:runtime/vendor/zkir-continuation",
        "revision":profile::REVISION,
        "rust":"1.100.0",
        "host":"test-host",
        "version":profile::CLI_BANNER,
        "binarySha256":"a".repeat(64),
        "cargoLockSha256":"b".repeat(64),
        "command":"cargo +1.100.0 build --release --locked --manifest-path runtime/vendor/zkir-continuation/Cargo.toml --package midnight-zkir --features binary",
        "requestedVersion":profile::RELEASE,
        "releaseLabel":profile::RELEASE,
        "expectedCliVersion":profile::CRATE_VERSION,
    }).to_string()).unwrap();

    let mut bundles = Vec::new();
    for operation in ["suffix", "raw", "finalize", "view"] {
        let trusted_pin = match operation {
            "suffix" => "d1e7197dbb3089b6f53652be747a5f110a616bd0fdbc3185d1214382127e7d89",
            "raw" => "06ae5088fd05c29ac44651b00bc99bab4d9c3035cc7a391712f5bb28c7034721",
            "finalize" => "dc078d12680c9b5b6707d9cf219b1032cf094892d9b5a0dde2a04a3db797bab1",
            "view" => "2701f5393bf1368b175543c49b45ff3b286640ebb1d130b825e1e334f2078606",
            _ => unreachable!(),
        };
        let directory = scratch.0.join(operation);
        let manifest = artifacts::assemble(recipe(&native, &scratch.0, operation), &directory)
            .expect("compiled operation bundle admission");
        let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
        assert_eq!(pin, trusted_pin, "compiled bundle differs from trusted manifest");
        assert_eq!(artifacts::verify(&directory, Some(&"0".repeat(64)))
            .err().unwrap().code, "manifest_digest_mismatch");
        bundles.push(artifacts::verify(&directory, Some(trusted_pin)).unwrap());
    }
    let set = ContractBundleSet::new(bundles).expect("pinned complete contract bundle set");
    assert_eq!(set.len(), 4);
    assert!(set.operation("finalize").is_some());

    let changed = scratch.0.join("changed.zkir");
    let mut relation: serde_json::Value = serde_json::from_slice(&fs::read(
        native.join("PagedOpaqueBridge.finalize.zkir")).unwrap()).unwrap();
    relation["instructions"].as_array_mut().unwrap().pop();
    fs::write(&changed, relation.to_string()).unwrap();
    let mut forged = recipe(&native, &scratch.0, "finalize");
    forged.files.iter_mut().find(|file| file.role == Role::Circuit).unwrap().input = changed;
    assert_eq!(artifacts::assemble(forged, &scratch.0.join("forged"))
        .unwrap_err().code, "plan_mismatch");
}
