//! Every C function that fixes the gas of a call takes the chain's own parameters.
use noctium_runtime::{native_ffi::*, profile};
use serde_json::{Value, json};

const CHAIN: &[u8] = include_bytes!("fixtures/ledger-parameters/development.params");
const ANY: &[u8] = b"{}";
const COINS: &[u8] = &[7; 32];
const UNKNOWN: u64 = u64::MAX;

type Begin = fn(&[u8], &[u8], &mut u64) -> i32;

fn pin() -> String {
    "0".repeat(64)
}

fn descriptor(fields: Value) -> Vec<u8> {
    let mut all = json!({"abiVersion": 1, "proofParametersSha256": pin(), "k": 9,
        "ttl": 2_000_000_000_u64});
    all.as_object_mut()
        .unwrap()
        .extend(fields.as_object().unwrap().clone());
    serde_json::to_vec(&all).unwrap()
}

fn proof_session(chain: &[u8], configuration: &[u8], out: &mut u64) -> i32 {
    let begin = descriptor(
        json!({"profile": profile::NAME, "bundleDirectory": "/nonexistent",
        "trustedManifestSha256": pin(), "proofServiceCapability": "prover",
        "maxResponseBytes": 1024}),
    );
    unsafe {
        noctium_native_begin(
            begin.as_ptr(),
            begin.len(),
            configuration.as_ptr(),
            configuration.len(),
            chain.as_ptr(),
            chain.len(),
            ANY.as_ptr(),
            ANY.len(),
            COINS.as_ptr(),
            COINS.len(),
            out,
        )
    }
}

fn proof_from_witness(chain: &[u8], _: &[u8], out: &mut u64) -> i32 {
    let begin = descriptor(
        json!({"profile": profile::NAME, "trustedManifestSha256": pin(),
        "proofServiceCapability": "prover", "maxResponseBytes": 1024}),
    );
    unsafe {
        noctium_native_begin_from_witness(
            begin.as_ptr(),
            begin.len(),
            UNKNOWN,
            UNKNOWN,
            chain.as_ptr(),
            chain.len(),
            ANY.as_ptr(),
            ANY.len(),
            COINS.as_ptr(),
            COINS.len(),
            out,
        )
    }
}

fn contract_witness(chain: &[u8], inputs: &[u8], out: &mut u64) -> i32 {
    let call = descriptor(json!({"operation": "claim"}));
    let context = include_bytes!("fixtures/private-state/context.json");
    unsafe {
        noctium_native_contract_witness_begin(
            UNKNOWN,
            UNKNOWN,
            call.as_ptr(),
            call.len(),
            inputs.as_ptr(),
            inputs.len(),
            context.as_ptr(),
            context.len(),
            chain.as_ptr(),
            chain.len(),
            ANY.as_ptr(),
            ANY.len(),
            COINS.as_ptr(),
            COINS.len(),
            out,
        )
    }
}

fn contract_call(chain: &[u8], inputs: &[u8], out: &mut u64) -> i32 {
    let call = descriptor(json!({"operation": "claim"}));
    unsafe {
        noctium_client_contract_call_start(
            UNKNOWN,
            UNKNOWN,
            call.as_ptr(),
            call.len(),
            inputs.as_ptr(),
            inputs.len(),
            chain.as_ptr(),
            chain.len(),
            ANY.as_ptr(),
            ANY.len(),
            COINS.as_ptr(),
            COINS.len(),
            ANY.as_ptr(),
            ANY.len(),
            ANY.as_ptr(),
            ANY.len(),
            out,
        )
    }
}

fn check(chain: &[u8], _: &[u8], out: &mut u64) -> i32 {
    *out = 0;
    unsafe { noctium_native_check_chain_parameters(chain.as_ptr(), chain.len()) }
}

const ENTRIES: [(&str, Begin, i32); 5] = [
    ("check", check, OK),
    ("proof session", proof_session, INVALID_ARGUMENT),
    ("proof from a witness", proof_from_witness, INVALID_HANDLE),
    ("contract witness", contract_witness, INVALID_HANDLE),
    ("contract call", contract_call, INVALID_HANDLE),
];

#[test]
fn a_call_without_the_chains_parameters_is_refused_by_name() {
    let truncated = &CHAIN[..CHAIN.len() - 1];
    let trailing = [CHAIN, &[0]].concat();
    let oversized = [CHAIN, &vec![0; MAX_BYTES]].concat();
    for (name, begin, _) in ENTRIES {
        for chain in [&[][..], ANY, truncated, &trailing, &oversized] {
            let mut out = 99;
            let code = begin(chain, ANY, &mut out);
            assert_eq!(
                code,
                INVALID_CHAIN_PARAMETERS,
                "{name}: {} bytes",
                chain.len()
            );
            assert_eq!(out, 0, "{name}");
        }
    }
}

#[test]
fn the_parameters_of_a_chain_pass_on_to_the_next_check() {
    for (name, begin, next) in ENTRIES {
        let mut out = 99;
        assert_eq!(begin(CHAIN, ANY, &mut out), next, "{name}");
        assert_eq!(out, 0, "{name}");
    }
}
