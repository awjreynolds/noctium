//! Opt-in qualification of one complete, freshly generated ConfidentialToken bundle set.

use noctium_runtime::artifacts::{self, ContractBundleSet, Role, VerifiedBundle};
use serde_json::Value;
use std::{
    env, fs,
    path::{Path, PathBuf},
};

fn rejected<T>(result: artifacts::Result<T>) -> String {
    result.err().expect("expected rejection").code.to_owned()
}

fn load(root: &Path, name: &str, pin: &str) -> VerifiedBundle {
    artifacts::verify(&root.join(name), Some(pin)).expect("pinned operation bundle")
}

fn copy_tree(source: &Path, destination: &Path) {
    fs::create_dir(destination).unwrap();
    for entry in fs::read_dir(source).unwrap() {
        let entry = entry.unwrap();
        let target = destination.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
#[ignore = "requires a fresh all-16 authenticated ConfidentialToken bundle set"]
fn complete_token_bundles_admit_and_reject_substitutions() {
    let root = PathBuf::from(env::var("NOCTIUM_TOKEN_FULL_BUNDLES_DIR").unwrap());
    let pins_path = PathBuf::from(env::var("NOCTIUM_TOKEN_FULL_BUNDLES_PINS").unwrap());
    let pins: Value = serde_json::from_slice(&fs::read(pins_path).unwrap()).unwrap();
    let operations = pins["operations"].as_object().unwrap();
    assert_eq!(operations.len(), 16);
    let names: Vec<_> = operations.keys().cloned().collect();
    let mut bundles = Vec::new();
    let mut retained = 0u64;
    for name in &names {
        let data = &operations[name];
        let pin = data["manifestSha256"].as_str().unwrap();
        let bundle = load(&root, name, pin);
        assert_eq!(
            bundle.manifest().compiler.source_revision,
            pins["compilerRevision"].as_str().unwrap()
        );
        assert_eq!(
            artifacts::digest(bundle.file(Role::Metadata).unwrap()),
            pins["metadataSha256"].as_str().unwrap()
        );
        let source = bundle
            .source("examples/openzeppelin/ConfidentialToken.lean")
            .unwrap();
        assert_eq!(
            artifacts::digest(source),
            pins["sourceSha256"].as_str().unwrap()
        );
        retained += bundle
            .manifest()
            .entries
            .iter()
            .map(|entry| entry.size)
            .sum::<u64>();
        bundles.push(bundle);
    }
    assert_eq!(retained, pins["retainedBytes"].as_u64().unwrap());
    assert!(retained <= 1 << 30);
    let set = ContractBundleSet::new(bundles).expect("complete pinned contract identity");
    assert_eq!(set.len(), 16);
    for name in &names {
        assert!(set.operation(name).is_some());
    }
    drop(set);

    let first = &names[0];
    let second = &names[1];
    let first_pin = operations[first]["manifestSha256"].as_str().unwrap();
    let second_pin = operations[second]["manifestSha256"].as_str().unwrap();
    assert_eq!(
        rejected(artifacts::verify(&root.join(first), Some(second_pin))),
        "manifest_digest_mismatch"
    );
    assert_eq!(
        rejected(ContractBundleSet::new(vec![load(&root, first, first_pin)])),
        "missing_operation"
    );
    assert_eq!(
        rejected(ContractBundleSet::new(vec![
            load(&root, first, first_pin),
            load(&root, first, first_pin),
        ])),
        "duplicate_operation"
    );
    let alternate = PathBuf::from(env::var("NOCTIUM_TOKEN_ALT_SOURCE_BUNDLE").unwrap());
    let alternate_pin = env::var("NOCTIUM_TOKEN_ALT_SOURCE_SHA256").unwrap();
    let changed_source = artifacts::verify(&alternate, Some(&alternate_pin)).unwrap();
    assert_eq!(
        rejected(ContractBundleSet::new(vec![
            changed_source,
            load(&root, second, second_pin),
        ])),
        "authority_mismatch"
    );

    let scratch =
        Scratch(env::temp_dir().join(format!("noctium-token-full-bundle-{}", std::process::id())));
    assert!(!scratch.0.exists());
    copy_tree(&root.join(first), &scratch.0);
    let verifier = scratch.0.join("keys/entrypoint.verifier");
    let original_verifier = root.join(first).join("keys/entrypoint.verifier");
    let other_verifier = root.join(second).join("keys/entrypoint.verifier");
    assert_ne!(
        fs::read(&original_verifier).unwrap(),
        fs::read(&other_verifier).unwrap()
    );
    fs::copy(&other_verifier, &verifier).unwrap();
    let checked_scratch = fs::canonicalize(&scratch.0).unwrap();
    assert_eq!(
        rejected(artifacts::verify(&checked_scratch, Some(first_pin))),
        "digest_mismatch"
    );
    fs::copy(original_verifier, verifier).unwrap();
    let source = checked_scratch.join("source/examples/openzeppelin/ConfidentialToken.lean");
    let mut data = fs::read(&source).unwrap();
    assert!(!data.is_empty());
    data[0] ^= 1;
    fs::write(source, data).unwrap();
    assert_eq!(
        rejected(artifacts::verify(&checked_scratch, Some(first_pin))),
        "digest_mismatch"
    );
}
