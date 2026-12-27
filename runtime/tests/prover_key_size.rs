use flate2::{Compression, read::GzDecoder, write::GzEncoder};
use futures::executor::block_on;
use midnight_proofs::utils::SerdeFormat;
use noctium_runtime::{
    artifacts::{self, Role},
    circuit_keys::KeySize,
    proof::{Error, PreparedProof, TrustedParameters},
    zkir::IrSource,
};
use rand::rngs::OsRng;
use serde_json::json;
use serialize::{Serializable, Tagged};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    fs,
    io::{self, Read, Write},
};
use transient_crypto::proofs::{ParamsProver, ParamsProverProvider, ProverKey};

#[path = "common/bundles.rs"]
mod bundles;
use bundles::{Fixture, circuit_with_hashes, parameters::TestParameters};

const HASHES_OF_A_K17_CIRCUIT: usize = 40;

struct LargestRequest;

thread_local! {
    static KEY_SIZE: Cell<usize> = const { Cell::new(usize::MAX) };
    static LARGE_REQUESTS: Cell<usize> = const { Cell::new(0) };
    static LARGEST_REQUEST: Cell<usize> = const { Cell::new(0) };
}

fn note_request(bytes: usize) {
    if bytes >= KEY_SIZE.get() {
        LARGE_REQUESTS.set(LARGE_REQUESTS.get() + 1);
    }
    LARGEST_REQUEST.set(LARGEST_REQUEST.get().max(bytes));
}

fn largest_request_of<T>(run: impl FnOnce() -> T) -> (T, u64) {
    LARGEST_REQUEST.set(0);
    let result = run();
    (result, LARGEST_REQUEST.get() as u64)
}

unsafe impl GlobalAlloc for LargestRequest {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        note_request(layout.size());
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        unsafe { System.dealloc(pointer, layout) }
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        note_request(layout.size());
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        note_request(size);
        unsafe { System.realloc(pointer, layout, size) }
    }
}

#[global_allocator]
static ALLOCATOR: LargestRequest = LargestRequest;

struct NoParameters;

impl ParamsProverProvider for NoParameters {
    async fn get_params(&self, k: u8) -> io::Result<ParamsProver> {
        Err(io::Error::other(format!("asked for parameters of k={k}")))
    }
}

fn gzip(raw: &[u8]) -> Vec<u8> {
    let mut encoder = GzEncoder::new(Vec::new(), Compression::default());
    encoder.write_all(raw).unwrap();
    encoder.finish().unwrap()
}

fn key_file(raw: &[u8]) -> Vec<u8> {
    key_file_of(&gzip(raw))
}

fn key_file_of(packed: &[u8]) -> Vec<u8> {
    let mut bytes = format!("midnight:{}:", ProverKey::<IrSource>::tag()).into_bytes();
    packed.to_vec().serialize(&mut bytes).unwrap();
    bytes
}

fn unpacked(file: &[u8]) -> Vec<u8> {
    let prefix = format!("midnight:{}:", ProverKey::<IrSource>::tag());
    let payload = file.strip_prefix(prefix.as_bytes()).unwrap();
    let mut raw = Vec::new();
    GzDecoder::new(&payload[4..]).read_to_end(&mut raw).unwrap();
    raw
}

#[test]
fn an_entry_of_k17_goes_on_to_key_generation() {
    let fixture = Fixture::new();
    fixture.configure_operations(&["call", "spend"], &json!([]));
    let circuit = "Contract.spend.zkir";
    let hashes = circuit_with_hashes(HASHES_OF_A_K17_CIRCUIT);
    fs::write(fixture.path(circuit), hashes).unwrap();
    fixture.record("spend", "Contract.spend.impact.json", circuit);
    let recipe = fixture.operation_recipe("spend", &"c".repeat(64));
    let destination = fixture.path("spend");
    let error = artifacts::assemble(recipe, &NoParameters, &destination).unwrap_err();
    assert_eq!(error.code, "key_generation_failed");
    assert!(
        error.message.contains("asked for parameters of k=17"),
        "{error}"
    );
}

#[test]
fn the_size_that_the_circuit_fixes_is_the_size_of_the_key() {
    let fixture = Fixture::new();
    let made =
        artifacts::assemble(fixture.recipe(), &TestParameters, &fixture.path("call")).unwrap();
    let key = fs::read(fixture.path("call/keys/entrypoint.prover")).unwrap();
    let expected = KeySize {
        entry: "Contract.call".into(),
        k: 9,
        prover_key_bytes: unpacked(&key).len() as u64,
    };
    assert_eq!(made.size, expected);
    assert_eq!(fixture.verified("call").key_size().unwrap(), expected);
}

fn load_refusal(fixture: &Fixture, bundle: &str) -> String {
    PreparedProof::from_config(
        &fixture.verified(bundle),
        br#"{"inputs":{},"state":{}}"#,
        &ledger::structure::INITIAL_PARAMETERS,
        2_000_000_000,
        &mut OsRng,
    )
    .err()
    .unwrap()
    .to_string()
}

#[test]
fn a_small_key_file_of_a_large_circuit_reserves_no_memory_for_the_size_it_should_have() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 1), ("spend", 1)]);
    let circuit = circuit_with_hashes(HASHES_OF_A_K17_CIRCUIT);
    let file = "Contract.spend.zkir";
    fs::write(fixture.path(file), &circuit).unwrap();
    fixture.record("spend", "Contract.spend.impact.json", file);
    fixture.use_key("spend", Role::Circuit, circuit.as_bytes());
    let metadata = fs::read(fixture.path("noctium.json")).unwrap();
    fixture.use_key("spend", Role::Metadata, &metadata);
    let key = fs::read(fixture.path("spend/keys/entrypoint.prover")).unwrap();
    let beginning = key_file(&unpacked(&key)[..1024]);
    fixture.use_key("spend", Role::ProverKey, &beginning);
    let size = fixture.verified("spend").key_size().unwrap();
    assert_eq!(size.k, 17);

    let (refusal, largest) = largest_request_of(|| load_refusal(&fixture, "spend"));
    assert!(refusal.contains("the prover key of entry Contract.spend unpacks to "));
    assert!(refusal.contains(&format!("needs exactly {} bytes", size.prover_key_bytes)));
    assert!(largest < size.prover_key_bytes / 2, "{largest}");
}

#[test]
fn only_the_private_request_allocates_space_for_the_packed_prover_key() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2)]);
    let bundle = fixture.verified("call");
    let mut raw = Vec::new();
    block_on(TestParameters.get_params(9))
        .unwrap()
        .0
        .write(&mut raw, SerdeFormat::RawBytes)
        .unwrap();
    let params = TrustedParameters::from_bytes(&raw, 9, &artifacts::digest(&raw)).unwrap();
    bundle.check_keys(&params).unwrap();
    let prepared = PreparedProof::from_config(
        &bundle,
        br#"{"inputs":{},"state":{}}"#,
        &ledger::structure::INITIAL_PARAMETERS,
        2_000_000_000,
        &mut OsRng,
    )
    .unwrap();
    let key_size = bundle.file(Role::ProverKey).unwrap().len();
    LARGE_REQUESTS.set(0);
    KEY_SIZE.set(key_size);
    let (payload, largest) =
        largest_request_of(|| prepared.private_request_payload(&params, 1_048_576));
    KEY_SIZE.set(usize::MAX);
    assert_eq!(payload.unwrap().len() as u64, largest);
    assert_eq!(LARGE_REQUESTS.get(), 1);
}

#[test]
fn parameters_of_the_wrong_length_are_refused_before_they_are_parsed() {
    let parameters = block_on(TestParameters.get_params(9)).unwrap();
    let mut whole = Vec::new();
    parameters
        .0
        .write(&mut whole, SerdeFormat::RawBytes)
        .unwrap();
    let read = |file: &[u8], k| {
        let digest = artifacts::digest(file);
        largest_request_of(|| TrustedParameters::from_bytes(file, k, &digest).err())
    };
    let (accepted, parsed) = read(&whole, 9);
    assert_eq!(accepted, None);
    assert!(parsed > 1024);

    let short = &whole[..whole.len() - 1];
    let long = [whole.as_slice(), &[0]].concat();
    let claims_k25 = [&25u32.to_le_bytes(), &whole[4..]].concat();
    for (file, k) in [(short, 9), (&long, 9), (&claims_k25, 25)] {
        let (refusal, largest) = read(file, k);
        assert_eq!(refusal, Some(Error::InvalidParameters));
        assert!(largest < 1024, "{largest}");
    }
}

#[test]
fn bytes_after_the_packed_key_are_refused() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 1), ("spend", 1)]);
    let key = fs::read(fixture.path("spend/keys/entrypoint.prover")).unwrap();
    let packed = gzip(&unpacked(&key));
    let refusal = |packed: &[u8]| {
        fixture.use_key("spend", Role::ProverKey, &key_file_of(packed));
        load_refusal(&fixture, "spend")
    };
    assert_eq!(refusal(&packed), "noctium_proof_KeysNotChecked");
    for extra in [gzip(b""), vec![0]] {
        let file = [packed.as_slice(), &extra].concat();
        assert_eq!(refusal(&file), "noctium_proof_InvalidArtifacts");
    }
}

#[test]
fn a_key_that_claims_k25_in_its_header_is_refused() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 1), ("spend", 1)]);
    let key = fs::read(fixture.path("spend/keys/entrypoint.prover")).unwrap();
    let mut raw = unpacked(&key);
    assert_eq!(raw[1], 9);
    raw[1] = 25;
    fixture.use_key("spend", Role::ProverKey, &key_file(&raw));
    assert_eq!(
        load_refusal(&fixture, "spend"),
        "noctium_proof_InvalidArtifacts"
    );
}

#[test]
fn a_prover_key_of_another_size_is_refused_by_name() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 1), ("spend", 1)]);
    let key = fs::read(fixture.path("spend/keys/entrypoint.prover")).unwrap();
    let raw = unpacked(&key);
    let refusal = |file: &[u8]| {
        fixture.use_key("spend", Role::ProverKey, file);
        load_refusal(&fixture, "spend")
    };
    assert_eq!(refusal(&key), "noctium_proof_KeysNotChecked");
    let size = raw.len();
    let reason = |found: String| {
        format!(
            "noctium_proof_WrongProverKeySize: the prover key of entry Contract.spend unpacks to \
             {found}, but its circuit (k=9) needs exactly {size} bytes"
        )
    };
    let longer = [raw.as_slice(), &[0]].concat();
    let much_longer = [raw.as_slice(), &vec![0; 64 * 1024 * 1024]].concat();
    for file in [longer, much_longer] {
        assert_eq!(refusal(&key_file(&file)), reason("more bytes".into()));
    }
    let shorter = key_file(&raw[..size - 1]);
    assert_eq!(refusal(&shorter), reason(format!("{} bytes", size - 1)));
}
