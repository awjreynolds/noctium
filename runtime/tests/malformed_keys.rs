use flate2::{Compression, read::GzDecoder, write::GzEncoder};
use futures::executor::block_on;
use midnight_zk_stdlib::Relation;
use noctium_runtime::{
    artifacts::Role,
    circuit_keys::{UnpackedSize, WrongProverKeySize},
    load_circuit,
    proof::{Error, PreparedProof},
    zkir::IrSource,
};
use rand::rngs::OsRng;
use serialize::{Deserializable, Serializable, Tagged, tagged_serialize};
use std::{
    io::{Read, Write},
    panic,
    sync::atomic::{AtomicUsize, Ordering},
};
use transient_crypto::proofs::{ProverKey, VerifierKey, Zkir};

#[path = "common/bundles.rs"]
mod bundles;
use bundles::{Fixture, circuit_with_conditions, parameters::TestParameters};

fn tagged<T: Serializable + Tagged>(value: &T) -> Vec<u8> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes).unwrap();
    bytes
}
fn encoded<Key: Tagged>(raw: &[u8]) -> Vec<u8> {
    let mut bytes = format!("midnight:{}:", Key::tag()).into_bytes();
    raw.to_vec().serialize(&mut bytes).unwrap();
    bytes
}

fn payload<Key: Tagged>(tagged: &[u8]) -> Vec<u8> {
    let mut rest = &tagged[format!("midnight:{}:", Key::tag()).len()..];
    Vec::deserialize(&mut rest, 0).unwrap()
}

fn gzip(raw: &[u8]) -> Vec<u8> {
    let mut encoder = GzEncoder::new(Vec::new(), Compression::fast());
    encoder.write_all(raw).unwrap();
    encoder.finish().unwrap()
}

#[test]
fn malformed_keys_of_a_bundle_are_refused_without_a_panic() {
    let circuit = load_circuit(circuit_with_conditions(2).as_bytes()).unwrap();
    let (prover, verifier) = block_on(circuit.keygen(&TestParameters)).unwrap();
    let (prover, honest) = (tagged(&prover), tagged(&verifier));
    let raw = verifier.original_bytes();
    assert_eq!(encoded::<VerifierKey>(&raw), honest);
    let mut chips = Vec::new();
    circuit.used_chips().write(&mut chips).unwrap();
    let start = raw
        .windows(chips.len())
        .position(|bytes| bytes == chips)
        .unwrap();
    let size = start + chips.len();
    let inner_size = size + 1 + 4 + 1;
    assert_eq!([raw[size], raw[inner_size]], [circuit.k(); 2]);
    let with = |offset: usize, value: u8| {
        let mut changed = raw.clone();
        changed[offset] = value;
        changed
    };
    let with_inputs = |inputs: u32| {
        let mut changed = raw.clone();
        changed[size + 1..size + 5].copy_from_slice(&inputs.to_le_bytes());
        changed
    };

    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2)]);
    let refusal = |prover_key: &[u8], verifier_key: &[u8]| {
        fixture.use_key("call", Role::ProverKey, prover_key);
        fixture.use_key("call", Role::VerifierKey, verifier_key);
        PreparedProof::from_config(
            &fixture.verified("call"),
            br#"{"inputs":{},"state":{}}"#,
            &ledger::structure::INITIAL_PARAMETERS,
            2_000_000_000,
            &mut OsRng,
        )
        .err()
    };
    assert_eq!(refusal(&prover, &honest), Some(Error::KeysNotChecked));
    static PANICS: AtomicUsize = AtomicUsize::new(0);
    let hook = panic::take_hook();
    panic::set_hook(Box::new(move |info| {
        PANICS.fetch_add(1, Ordering::SeqCst);
        hook(info);
    }));
    for (name, bad) in [
        ("size zero", with(size, 0)),
        ("size past the field", with(size, 255)),
        ("inner size zero", with(inner_size, 0)),
        ("inner size past the field", with(inner_size, 255)),
        ("inner version", with(inner_size - 1, 0)),
        ("no public input", with_inputs(0)),
        (
            "more public inputs than rows",
            with_inputs((1 << circuit.k()) + 1),
        ),
        ("one byte short", raw[..raw.len() - 1].to_vec()),
        ("only the header", raw[..inner_size].to_vec()),
    ] {
        let error = refusal(&prover, &encoded::<VerifierKey>(&bad));
        assert_eq!(error, Some(Error::InvalidArtifacts), "{name}");
    }
    for offset in (0..=size).chain(inner_size - 1..=inner_size) {
        for value in [0, 1, 2, 8, 9, 25, 26, 33, 127, 255] {
            if value != raw[offset] {
                let bad = encoded::<VerifierKey>(&with(offset, value));
                let error = refusal(&prover, &bad);
                assert_eq!(error, Some(Error::InvalidArtifacts), "{offset} {value}");
            }
        }
    }
    let mut key = Vec::new();
    GzDecoder::new(payload::<ProverKey<IrSource>>(&prover).as_slice())
        .read_to_end(&mut key)
        .unwrap();
    assert_eq!(key[1], circuit.k());
    let changed = |change: fn(&mut Vec<u8>)| {
        let mut key = key.clone();
        change(&mut key);
        gzip(&key)
    };
    let recompressed = encoded::<ProverKey<IrSource>>(&changed(|_| ()));
    assert_eq!(refusal(&recompressed, &honest), Some(Error::KeysNotChecked));
    let expected = key.len() as u64;
    let wrong_size = |found| {
        Error::WrongProverKeySize(WrongProverKeySize {
            entry: "Contract.call".into(),
            k: circuit.k(),
            expected,
            found,
        })
    };
    for (name, bad, reason) in [
        (
            "prover one byte short",
            changed(|key| key.truncate(key.len() - 1)),
            UnpackedSize::Shorter(expected - 1),
        ),
        (
            "prover one byte long",
            changed(|key| key.push(0)),
            UnpackedSize::Longer,
        ),
    ] {
        let error = refusal(&encoded::<ProverKey<IrSource>>(&bad), &honest);
        assert_eq!(error, Some(wrong_size(reason)), "{name}");
    }
    for (name, bad) in [
        ("prover not compressed", vec![0; 64]),
        ("prover empty", vec![]),
        ("prover size zero", changed(|key| key[1] = 0)),
        ("prover size past the field", changed(|key| key[1] = 255)),
        (
            "prover scalar past the modulus",
            changed(|key| {
                let end = key.len();
                key[end - 32..].fill(255);
            }),
        ),
    ] {
        let error = refusal(&encoded::<ProverKey<IrSource>>(&bad), &honest);
        assert_eq!(error, Some(Error::InvalidArtifacts), "{name}");
    }
    assert_eq!(PANICS.load(Ordering::SeqCst), 0);
}
