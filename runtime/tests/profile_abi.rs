use noctium_runtime::{native_ffi::*, profile};
use serde_json::{Value, json};
use std::{env, fs, path::PathBuf, process};

const ANY: &[u8] = b"{}";
const COINS: &[u8] = &[7; 32];
const UNKNOWN: u64 = u64::MAX;

type Begin = fn(&str, &OversizedBundle, &mut u64) -> i32;

struct OversizedBundle(PathBuf);

impl OversizedBundle {
    fn new() -> Self {
        let name = format!("noctium-profile-{}", process::id());
        let root = fs::canonicalize(env::temp_dir()).unwrap().join(name);
        fs::create_dir(&root).unwrap();
        let manifest = fs::File::create(root.join("manifest.json")).unwrap();
        manifest.set_len(1 << 30).unwrap();
        Self(root)
    }
}

impl Drop for OversizedBundle {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn pin() -> String {
    "0".repeat(64)
}

fn descriptor(profile: &str, fields: Value) -> Vec<u8> {
    let mut all = json!({"abiVersion": 1, "profile": profile, "ttl": 2_000_000_000_u64});
    all.as_object_mut()
        .unwrap()
        .extend(fields.as_object().unwrap().clone());
    serde_json::to_vec(&all).unwrap()
}

fn proof_session(profile: &str, bundle: &OversizedBundle, out: &mut u64) -> i32 {
    let begin = descriptor(
        profile,
        json!({"bundleDirectory": bundle.0, "trustedManifestSha256": pin(),
            "proofParametersSha256": pin(), "k": 9, "proofServiceCapability": "prover",
            "maxResponseBytes": 1024}),
    );
    unsafe {
        noctium_native_begin(
            begin.as_ptr(),
            begin.len(),
            ANY.as_ptr(),
            ANY.len(),
            ANY.as_ptr(),
            ANY.len(),
            ANY.as_ptr(),
            ANY.len(),
            COINS.as_ptr(),
            COINS.len(),
            out,
        )
    }
}

fn proof_from_witness(profile: &str, _: &OversizedBundle, out: &mut u64) -> i32 {
    let begin = descriptor(
        profile,
        json!({"trustedManifestSha256": pin(), "proofParametersSha256": pin(), "k": 9,
            "proofServiceCapability": "prover", "maxResponseBytes": 1024}),
    );
    unsafe {
        noctium_native_begin_from_witness(
            begin.as_ptr(),
            begin.len(),
            UNKNOWN,
            UNKNOWN,
            ANY.as_ptr(),
            ANY.len(),
            ANY.as_ptr(),
            ANY.len(),
            COINS.as_ptr(),
            COINS.len(),
            out,
        )
    }
}

fn composition_owner(profile: &str, bundle: &OversizedBundle, out: &mut u64) -> i32 {
    let begin = descriptor(
        profile,
        json!({"bundleDirectory": bundle.0, "trustedManifestSha256": pin(),
            "proofParametersSha256": pin(), "k": 9, "networkId": "undeployed",
            "contractAddress": pin()}),
    );
    let mut offer = 99;
    let status = unsafe {
        noctium_native_composition_owner_begin(
            begin.as_ptr(),
            begin.len(),
            ANY.as_ptr(),
            ANY.len(),
            ANY.as_ptr(),
            ANY.len(),
            ANY.as_ptr(),
            ANY.len(),
            ANY.as_ptr(),
            ANY.len(),
            COINS.as_ptr(),
            COINS.len(),
            out,
            &mut offer,
        )
    };
    assert_eq!(offer, 0);
    status
}

fn witness_target(profile: &str, bundle: &OversizedBundle, out: &mut u64) -> i32 {
    let begin = descriptor(
        profile,
        json!({"bundleDirectory": bundle.0, "trustedManifestSha256": pin(),
            "proofParametersSha256": pin(), "k": 9}),
    );
    let mut result = 99;
    let status = unsafe {
        noctium_native_witness_target_begin(
            begin.as_ptr(),
            begin.len(),
            ANY.as_ptr(),
            ANY.len(),
            ANY.as_ptr(),
            ANY.len(),
            COINS.as_ptr(),
            COINS.len(),
            out,
            &mut result,
        )
    };
    assert_eq!(result, 0);
    status
}

fn contract_target(profile: &str, bundle: &OversizedBundle, out: &mut u64) -> i32 {
    let begin = descriptor(
        profile,
        json!({"operations": [{"bundleDirectory": bundle.0, "trustedManifestSha256": pin()}],
            "journalDirectory": bundle.0}),
    );
    let mut metadata = 99;
    let status = unsafe {
        noctium_native_contract_target_begin(
            begin.as_ptr(),
            begin.len(),
            ANY.as_ptr(),
            ANY.len(),
            COINS.as_ptr(),
            COINS.len(),
            out,
            &mut metadata,
        )
    };
    assert_eq!(metadata, 0);
    status
}

fn client_recovery(profile: &str, _: &OversizedBundle, out: &mut u64) -> i32 {
    let begin = json!({"abiVersion": 1, "policy": {"networkId": "undeployed", "genesis": pin(),
        "specVersion": 3_000_000, "transactionVersion": 4, "profile": profile, "maxDust": "1"},
        "capabilities": {"chain": "chain", "funding": "wallet", "signing": "signer",
            "journal": "store"}})
    .to_string();
    let context = include_bytes!("fixtures/private-state/context.json");
    let transaction = "f".repeat(64);
    unsafe {
        noctium_client_recover_checked(
            begin.as_ptr(),
            begin.len(),
            context.as_ptr(),
            context.len(),
            transaction.as_ptr(),
            transaction.len(),
            out,
        )
    }
}

const ENTRIES: [(&str, Begin, i32); 6] = [
    ("proof session", proof_session, INVALID_CHAIN_PARAMETERS),
    (
        "proof from a witness",
        proof_from_witness,
        INVALID_CHAIN_PARAMETERS,
    ),
    (
        "composition owner",
        composition_owner,
        INVALID_CHAIN_PARAMETERS,
    ),
    ("witness target", witness_target, LIMIT),
    ("contract target", contract_target, LIMIT),
    ("client recovery", client_recovery, OK),
];

#[test]
fn a_descriptor_of_another_profile_is_refused_before_the_next_check() {
    let bundle = OversizedBundle::new();
    for (name, begin, next) in ENTRIES {
        let mut out = 99;
        assert_eq!(begin(profile::NAME, &bundle, &mut out), next, "{name}");
        assert_eq!(out == 0, next != OK, "{name}");
        let mut out = 99;
        let status = begin("other-profile", &bundle, &mut out);
        assert_eq!((status, out), (INVALID_ARGUMENT, 0), "{name}");
    }
}
