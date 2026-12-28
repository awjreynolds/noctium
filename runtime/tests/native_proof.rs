//! Native caller qualification. No child process, Node runtime, network, or filesystem in core.
use flate2::{Compression, read::GzDecoder, write::GzEncoder};
use futures::{
    executor::block_on,
    future::{pending, ready},
};
use ledger::structure::{
    ContractAction, ContractCall, LedgerState, ProofPreimageMarker, ProofPreimageVersioned,
    ProofVersioned,
};
use noctium_runtime::{
    Db, artifacts,
    assembly::NativeIntent,
    proof::{
        Abort, CompositionMaterial, Error, LocalProver, PreparedComposition, PreparedProof,
        ProofRequest, ProofService, ServiceError, TrustedParameters,
    },
};
use rand::rngs::OsRng;
use serialize::{Deserializable, Serializable, tagged_deserialize, tagged_serialize};
use sha2::{Digest, Sha256};
use std::{
    cell::Cell,
    fs,
    io::{Read, Write},
    sync::Arc,
};
use storage::arena::Sp;
use transient_crypto::{
    curve::Fr,
    proofs::{DeferredAccumulator, KeyLocation, ParamsVerifier, VerifierKey},
};

type PreimageCall = ContractCall<ProofPreimageMarker, Db>;

struct Response {
    bytes: Vec<u8>,
    calls: Cell<usize>,
    payload_digest: Cell<Option<[u8; 32]>>,
}
impl Response {
    fn new(bytes: Vec<u8>) -> Self {
        Self {
            bytes,
            calls: Cell::new(0),
            payload_digest: Cell::new(None),
        }
    }
}
impl ProofService for Response {
    async fn prove(&self, request: ProofRequest<'_>) -> Result<Vec<u8>, ServiceError> {
        self.calls.set(self.calls.get() + 1);
        let payload = request.private_wire_payload().map_err(|_| ServiceError)?;
        assert!(!payload.is_empty());
        self.payload_digest
            .set(Some(Sha256::digest(&payload).into()));
        Ok(self.bytes.clone())
    }
}
struct Never {
    polled: Cell<bool>,
    dropped: Cell<bool>,
}
impl ProofService for Never {
    async fn prove(&self, _: ProofRequest<'_>) -> Result<Vec<u8>, ServiceError> {
        self.polled.set(true);
        struct Guard<'a>(&'a Cell<bool>);
        impl Drop for Guard<'_> {
            fn drop(&mut self) {
                self.0.set(true);
            }
        }
        let _guard = Guard(&self.dropped);
        pending().await
    }
}
fn encoded<T: serialize::Serializable + serialize::Tagged>(value: &T) -> Vec<u8> {
    let mut result = Vec::new();
    tagged_serialize(value, &mut result).unwrap();
    result
}
fn native(prepared: &PreparedProof) -> NativeIntent {
    tagged_deserialize(prepared.private_intent_bytes().unwrap().as_slice()).unwrap()
}
fn with_only_call_and_composed_key(
    mut intent: NativeIntent,
    change: impl FnOnce(&mut PreimageCall),
) -> NativeIntent {
    let mut actions: Vec<_> = intent.actions.iter_deref().cloned().collect();
    let [ContractAction::Call(call)] = actions.as_mut_slice() else {
        panic!("expected one call")
    };
    let mut changed = (**call).clone();
    change(&mut changed);
    let ProofPreimageVersioned::V2(preimage) = &changed.proof else {
        panic!("expected a V2 preimage")
    };
    let mut preimage = (**preimage).clone();
    let address = hex::encode(changed.address.0.0);
    let entrypoint = String::from_utf8(changed.entry_point.0.clone()).unwrap();
    preimage.key_location = KeyLocation(format!("{address}:{entrypoint}").into());
    changed.proof = ProofPreimageVersioned::V2(Arc::new(preimage));
    *call = Sp::new(changed);
    intent.actions = actions.into();
    intent
}

fn key_file(header: &[u8], payload: &[u8]) -> Vec<u8> {
    let mut bytes = header.to_vec();
    u32::try_from(payload.len())
        .unwrap()
        .serialize(&mut bytes)
        .unwrap();
    bytes.extend(payload);
    bytes
}
fn gzip(raw: &[u8]) -> Vec<u8> {
    let mut encoder = GzEncoder::new(Vec::new(), Compression::default());
    encoder.write_all(raw).unwrap();
    encoder.finish().unwrap()
}

#[test]
fn parameter_identity_and_fixed_errors_reject_without_echoing_private_values() {
    for bytes in [b"SENTINEL_PRIVATE_VALUE".as_slice(), &[]] {
        let error = TrustedParameters::from_bytes(bytes, 9, &"0".repeat(64))
            .err()
            .unwrap();
        assert!(!format!("{error:#} {error:?}").contains("SENTINEL"));
    }
    let error = ServiceError;
    assert_eq!(format!("{error}"), "noctium_proof_service_failure");
}

// Infinity is a valid point encoding, but this synthetic file is not a trusted SRS.
// Ceremony provenance and the relations between points belong to the host trust root.
fn synthetic_parameters() -> Vec<u8> {
    let mut encoding = 1u32.to_le_bytes().to_vec();
    for size in [96, 96, 96, 96, 192, 192] {
        let mut infinity = vec![0; size];
        infinity[0] = 0x40;
        encoding.extend(infinity);
    }
    encoding
}

#[test]
fn valid_parameters_with_another_digest_are_refused() {
    let encoding = synthetic_parameters();
    let own = hex::encode(Sha256::digest(&encoding));
    let trusted = TrustedParameters::from_bytes(&encoding, 1, &own).unwrap();
    assert_eq!(trusted.sha256(), own);
    let other = hex::encode(Sha256::digest(b"other parameters"));
    assert_eq!(
        TrustedParameters::from_bytes(&encoding, 1, &other).err(),
        Some(Error::InvalidParameters)
    );
}

#[test]
fn authenticated_malformed_parameters_reject_before_unchecked_native_read() {
    let digest = |bytes: &[u8]| hex::encode(Sha256::digest(bytes));
    let encoding = synthetic_parameters();
    assert!(TrustedParameters::from_bytes(&encoding, 1, &digest(&encoding)).is_ok());
    let mut cases = vec![
        vec![255, 0, 0, 0],
        vec![1, 0, 0],
        encoding[..encoding.len() - 1].to_vec(),
    ];
    let mut trailing = encoding.clone();
    trailing.push(0);
    cases.push(trailing);
    let mut wrong_header = encoding.clone();
    wrong_header[..4].copy_from_slice(&255u32.to_le_bytes());
    cases.push(wrong_header);
    for offset in [4, 4 + 3 * 96, 4 + 4 * 96, 4 + 4 * 96 + 192] {
        let mut invalid_point = encoding.clone();
        invalid_point[offset..offset + 96].fill(255);
        cases.push(invalid_point);
    }
    for bytes in cases {
        assert_eq!(
            TrustedParameters::from_bytes(&bytes, 1, &digest(&bytes)).err(),
            Some(Error::InvalidParameters)
        );
    }
}

#[test]
#[ignore = "requires authenticated source claim bundle with real native keys"]
fn authenticated_malformed_keys_reject_before_private_input() {
    use artifacts::{Manifest, Role};
    use midnight_zk_stdlib::Relation;
    let source = std::path::PathBuf::from(std::env::var("NOCTIUM_TEST_BUNDLE").unwrap());
    let manifest: Manifest =
        serde_json::from_slice(&fs::read(source.join("manifest.json")).unwrap()).unwrap();
    let root = std::env::temp_dir().join(format!(
        "noctium-malformed-key-{}",
        rand::Rng::r#gen::<u64>(&mut OsRng)
    ));
    fs::create_dir(&root).unwrap();
    let root = fs::canonicalize(root).unwrap();
    struct Cleanup(std::path::PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let _cleanup = Cleanup(root.clone());
    for entry in &manifest.entries {
        let path = root.join(&entry.path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::copy(source.join(&entry.path), path).unwrap();
    }
    let encoded = artifacts::manifest_bytes(&manifest).unwrap();
    fs::write(root.join("manifest.json"), &encoded).unwrap();
    let unchanged = artifacts::verify(&root, Some(&artifacts::digest(&encoded))).unwrap();
    assert_eq!(
        PreparedProof::from_config(
            &unchanged,
            b"SENTINEL_PRIVATE_VALUE",
            &ledger::structure::INITIAL_PARAMETERS,
            2_000_000_000,
            &mut OsRng
        )
        .err(),
        Some(Error::KeysNotChecked)
    );
    for role in [Role::ProverKey, Role::VerifierKey] {
        let index = manifest
            .entries
            .iter()
            .position(|entry| entry.role == role)
            .unwrap();
        let original = fs::read(source.join(&manifest.entries[index].path)).unwrap();
        let prefix_end = original
            .iter()
            .enumerate()
            .filter(|(_, byte)| **byte == b':')
            .nth(1)
            .unwrap()
            .0
            + 1;
        let mut reader = &original[prefix_end..];
        let size = u32::deserialize(&mut reader, 0).unwrap() as usize;
        assert_eq!(reader.len(), size);
        let header = &original[..prefix_end];
        let mut cases = vec![original[..original.len() - 1].to_vec()];
        let mut trailing = original.clone();
        trailing.push(0);
        cases.push(trailing);
        if role == Role::VerifierKey {
            // Accumulator count (4 bytes), commitment scheme, architecture, k, input count.
            let payload = reader.to_vec();
            let mut architecture = &payload[5..];
            midnight_zk_stdlib::ZkStdLibArch::read(&mut architecture).unwrap();
            let degree = payload.len() - architecture.len();
            let body = degree + 5;
            let changes: [(usize, &[u8]); 9] = [
                (0, &[1]),
                (4, &[255]),
                (5, &[255]),
                (degree, &[0]),
                (degree, &[255]),
                (degree + 1, &[0; 4]),
                (body, &[255]),
                (body + 1, &[0]),
                (body + 2, &[255; 48]),
            ];
            for (offset, bytes) in changes {
                let mut changed = payload.clone();
                assert_ne!(&changed[offset..offset + bytes.len()], bytes);
                changed[offset..offset + bytes.len()].copy_from_slice(bytes);
                cases.push(key_file(header, &changed));
            }
        } else {
            let mut raw = Vec::new();
            GzDecoder::new(reader).read_to_end(&mut raw).unwrap();
            assert_eq!(gzip(&raw).len(), size, "the key is one gzip member");
            let circuit = manifest
                .entries
                .iter()
                .find(|entry| entry.role == Role::Circuit)
                .unwrap();
            let circuit = noctium_runtime::load_circuit(
                fs::read(source.join(&circuit.path)).unwrap().as_slice(),
            )
            .unwrap();
            let mut relation = Vec::new();
            circuit.write_relation(&mut relation).unwrap();
            // Commitment scheme, k, the relation, then the verifier part and the polynomials.
            assert_eq!(raw[2..2 + relation.len()], relation);
            let body = 2 + relation.len();
            let chips = circuit.used_chips();
            let mut cs = midnight_proofs::plonk::ConstraintSystem::default();
            midnight_zk_stdlib::ZkStdLib::configure(
                &mut cs,
                (chips, chips.range_check_bit_len(u32::from(raw[1]))),
            );
            let columns =
                cs.num_fixed_columns() + cs.num_selectors() + cs.permutation().get_columns().len();
            let polynomials = body + 2 + columns * 96;
            let changes: [(usize, &[u8]); 10] = [
                (0, &[255]),
                (1, &[0]),
                (1, &[255]),
                (2, &[255]), // The embedded relation must match the retained circuit exactly.
                (body, &[255]),
                (body + 1, &[0]),
                (body + 2, &[255; 48]),
                (polynomials, &[255; 4]),
                (polynomials + 4, &[255; 4]),
                (polynomials + 8, &[255; 32]),
            ];
            for (offset, bytes) in changes {
                let mut changed = raw.clone();
                assert_ne!(&changed[offset..offset + bytes.len()], bytes);
                changed[offset..offset + bytes.len()].copy_from_slice(bytes);
                cases.push(key_file(header, &gzip(&changed)));
            }
            let two_members = [gzip(&raw), gzip(b"")].concat();
            cases.push(key_file(header, &two_members));
        }
        for (case_index, bytes) in cases.into_iter().enumerate() {
            let mut changed = manifest.clone();
            changed.entries[index].size = bytes.len() as u64;
            changed.entries[index].sha256 = artifacts::digest(&bytes);
            fs::write(root.join(&changed.entries[index].path), bytes).unwrap();
            let encoded = artifacts::manifest_bytes(&changed).unwrap();
            fs::write(root.join("manifest.json"), &encoded).unwrap();
            let bundle = artifacts::verify(&root, Some(&artifacts::digest(&encoded))).unwrap();
            assert_eq!(
                PreparedProof::from_config(
                    &bundle,
                    b"SENTINEL_PRIVATE_VALUE",
                    &ledger::structure::INITIAL_PARAMETERS,
                    2_000_000_000,
                    &mut OsRng
                )
                .err(),
                Some(Error::InvalidArtifacts),
                "{role:?} mutation {case_index}"
            );
        }
        fs::write(root.join(&manifest.entries[index].path), original).unwrap();
    }
}

#[test]
#[ignore = "requires authenticated source claim bundle, private config, and trusted native SRS"]
fn actual_source_claim_proves_verifies_and_attaches_without_subprocesses() {
    let root = std::env::var("NOCTIUM_TEST_BUNDLE").unwrap();
    let digest = std::env::var("NOCTIUM_TEST_MANIFEST_SHA256").unwrap();
    let config = fs::read(std::env::var("NOCTIUM_TEST_PRIVATE_CONFIG").unwrap()).unwrap();
    let parameter_bytes =
        fs::read(std::env::var("NOCTIUM_TEST_PROOF_PARAMETERS").unwrap()).unwrap();
    let parameter_digest = std::env::var("NOCTIUM_TEST_PROOF_PARAMETERS_SHA256").unwrap();
    let integrity_only = artifacts::verify(root.as_ref(), None).unwrap();
    assert_eq!(
        PreparedProof::from_config(
            &integrity_only,
            b"SENTINEL_PRIVATE_VALUE",
            &ledger::structure::INITIAL_PARAMETERS,
            2_000_000_000,
            &mut OsRng
        )
        .err(),
        Some(Error::UnauthenticatedBundle)
    );
    assert_eq!(
        artifacts::verify(root.as_ref(), Some(&"0".repeat(64)))
            .err()
            .unwrap()
            .code,
        "manifest_digest_mismatch"
    );
    let bundle = artifacts::verify(root.as_ref(), Some(&digest)).unwrap();
    assert_eq!(
        bundle.authenticated_manifest_sha256(),
        Some(digest.as_str())
    );
    use transient_crypto::proofs::Zkir as _;
    let circuit = bundle.file(artifacts::Role::Circuit).unwrap();
    let k = noctium_runtime::load_circuit(circuit).unwrap().k();
    let params = TrustedParameters::from_bytes(&parameter_bytes, k, &parameter_digest).unwrap();
    assert_eq!(
        PreparedProof::from_config(
            &bundle,
            &config,
            &ledger::structure::INITIAL_PARAMETERS,
            2_000_000_000,
            &mut OsRng,
        )
        .err(),
        Some(Error::KeysNotChecked)
    );
    bundle.check_keys(&params).unwrap();
    let prepared = PreparedProof::from_config(
        &bundle,
        &config,
        &ledger::structure::INITIAL_PARAMETERS,
        2_000_000_000,
        &mut OsRng,
    )
    .unwrap();
    let malformed = PreparedProof::from_config(
        &bundle,
        br#"{"inputs":"SENTINEL_PRIVATE_VALUE"}"#,
        &ledger::structure::INITIAL_PARAMETERS,
        2_000_000_000,
        &mut OsRng,
    )
    .err()
    .unwrap();
    assert_eq!(malformed, Error::InvalidPrivateInput);
    assert!(!format!("{malformed:#}").contains("SENTINEL"));
    assert_eq!(params.k(), prepared.k());
    assert_eq!(params.sha256(), parameter_digest);
    assert_eq!(
        TrustedParameters::from_bytes(&parameter_bytes, prepared.k() + 1, &parameter_digest).err(),
        Some(Error::InvalidParameters)
    );
    assert!(prepared.deployment_intent().is_some());
    assert_eq!(prepared.profile(), noctium_runtime::profile::NAME);

    // Package the same authenticated inventory without the key. Exercise the
    // normal proof path with the reconstructed bundle below.
    let proof_bundle_dir = std::env::temp_dir().canonicalize().unwrap().join(format!(
        "noctium-regenerated-key-{}",
        rand::Rng::r#gen::<u64>(&mut OsRng)
    ));
    let manifest = bundle.manifest();
    let recipe = artifacts::Recipe {
        schema_version: manifest.schema_version,
        compiler_digest: manifest.compiler.source_digest.clone(),
        files: manifest
            .entries
            .iter()
            .filter(|entry| {
                !matches!(
                    entry.role,
                    artifacts::Role::ProverKey | artifacts::Role::VerifierKey
                )
            })
            .map(|entry| artifacts::Selection {
                role: entry.role,
                name: entry.name.clone(),
                input: std::path::Path::new(&root).join(&entry.path),
            })
            .collect(),
    };
    assert_eq!(
        artifacts::assemble_without_prover_key(recipe, &params, &proof_bundle_dir)
            .unwrap()
            .manifest,
        *manifest
    );
    struct RemoveBundle(std::path::PathBuf);
    impl Drop for RemoveBundle {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let _cleanup = RemoveBundle(proof_bundle_dir.clone());
    assert_eq!(
        fs::metadata(proof_bundle_dir.join("keys/entrypoint.prover"))
            .unwrap_err()
            .kind(),
        std::io::ErrorKind::NotFound
    );
    assert_eq!(
        artifacts::verify(&proof_bundle_dir, Some(&digest))
            .err()
            .unwrap()
            .code,
        "io_error"
    );
    let ContractAction::Deploy(deploy) = prepared
        .deployment_intent()
        .unwrap()
        .actions
        .iter_deref()
        .next()
        .unwrap()
    else {
        panic!("expected deployment");
    };
    assert_eq!(
        artifacts::verify_and_regenerate(&proof_bundle_dir, &digest, &Default::default(), &params,)
            .err()
            .unwrap()
            .code,
        "regeneration_failed"
    );
    let regenerated = artifacts::verify_and_regenerate(
        &proof_bundle_dir,
        &digest,
        &deploy.initial_state,
        &params,
    )
    .unwrap();
    assert_eq!(
        regenerated.file(artifacts::Role::ProverKey).unwrap(),
        bundle.file(artifacts::Role::ProverKey).unwrap()
    );
    assert!(!proof_bundle_dir.join("keys/entrypoint.prover").exists());
    let mut wrong_key_manifest = manifest.clone();
    wrong_key_manifest
        .entries
        .iter_mut()
        .find(|entry| entry.role == artifacts::Role::ProverKey)
        .unwrap()
        .sha256 = "0".repeat(64);
    let wrong_key_bytes = artifacts::manifest_bytes(&wrong_key_manifest).unwrap();
    fs::write(proof_bundle_dir.join("manifest.json"), &wrong_key_bytes).unwrap();
    assert_eq!(
        artifacts::verify_and_regenerate(
            &proof_bundle_dir,
            &artifacts::digest(&wrong_key_bytes),
            &deploy.initial_state,
            &params,
        )
        .err()
        .unwrap()
        .code,
        "digest_mismatch"
    );
    let prepared = PreparedProof::from_config(
        &regenerated,
        &config,
        &ledger::structure::INITIAL_PARAMETERS,
        2_000_000_000,
        &mut OsRng,
    )
    .unwrap();

    // An already-triggered stop prevents the service from seeing private material.
    let response = Response::new(vec![]);
    for abort in [Abort::Cancelled, Abort::Deadline] {
        let expected = if abort == Abort::Cancelled {
            Error::Cancelled
        } else {
            Error::Deadline
        };
        assert_eq!(
            block_on(prepared.prove(&response, &params, 1_048_576, ready(abort))).err(),
            Some(expected)
        );
    }
    assert_eq!(response.calls.get(), 0);
    // A pending request is dropped after the host cancellation future fires.
    let never = Never {
        polled: Cell::new(false),
        dropped: Cell::new(false),
    };
    let stop = futures::future::poll_fn(|cx| {
        if never.polled.get() {
            std::task::Poll::Ready(Abort::Cancelled)
        } else {
            cx.waker().wake_by_ref();
            std::task::Poll::Pending
        }
    });
    assert_eq!(
        block_on(prepared.prove(&never, &params, 1_048_576, stop)).err(),
        Some(Error::Cancelled)
    );
    assert!(never.dropped.get());

    let local = LocalProver::new(OsRng);
    let proved = block_on(prepared.prove(&local, &params, 1_048_576, pending())).unwrap();
    let roundtrip: noctium_runtime::proof::ProvedNativeIntent =
        tagged_deserialize(proved.serialized()).unwrap();
    assert_eq!(encoded(&roundtrip), proved.serialized());
    let ContractAction::Call(call) = proved.native().actions.iter_deref().next().unwrap() else {
        panic!("expected call")
    };
    let ProofVersioned::V4(proof) = &call.proof else {
        panic!("expected native ledger V4 proof")
    };
    let wire = encoded(&ProofVersioned::V4(proof.clone()));
    let public_bytes = proved.public_serialized().unwrap();
    let public: noctium_runtime::proof::PublicProvedNativeIntent =
        tagged_deserialize(public_bytes.as_slice()).unwrap();
    assert_eq!(encoded(&public), public_bytes);
    assert_eq!(
        public.binding_commitment,
        proved.native().binding_commitment.into()
    );
    let ContractAction::Call(public_call) = public.actions.iter_deref().next().unwrap() else {
        panic!("expected public call")
    };
    assert_eq!(
        public_call
            .public_inputs(public.binding_commitment)
            .unwrap(),
        call.public_inputs(proved.native().binding_commitment.into())
            .unwrap()
    );
    // The verifier key accepts exactly this statement: every changed, missing or added public
    // input is refused.
    let statement = call
        .public_inputs(proved.native().binding_commitment.into())
        .unwrap();
    let verifier: VerifierKey =
        tagged_deserialize(bundle.file(artifacts::Role::VerifierKey).unwrap()).unwrap();
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice()).unwrap();
    let accepts = |statement: &[Fr]| {
        verifier
            .verify(&verifier_parameters, proof, statement.iter().copied())
            .is_ok()
    };
    assert!(accepts(&statement));
    for index in 0..statement.len() {
        let mut changed = statement.clone();
        changed[index] = changed[index] + Fr::from(1u64);
        assert!(!accepts(&changed), "public input {index}");
    }
    assert!(!accepts(&statement[..statement.len() - 1]));
    assert!(!accepts(
        &[statement.as_slice(), &[Fr::from(0u64)]].concat()
    ));
    println!("public_inputs={}", statement.len());
    let pulled = prepared
        .private_request_payload(&params, 1_048_576)
        .unwrap();
    let replay = Response::new(wire.clone());
    assert!(block_on(prepared.prove(&replay, &params, 1_048_576, pending())).is_ok());
    assert_eq!(
        replay.payload_digest.get(),
        Some(Sha256::digest(&pulled).into())
    );
    let attached = block_on(prepared.attach_response(&params, &wire, 1_048_576)).unwrap();
    assert_eq!(attached.serialized(), proved.serialized());
    println!(
        "native_bridge_sizes payload={} response={} attached={}",
        pulled.len(),
        wire.len(),
        attached.serialized().len()
    );
    // The entropy-owning local adapter is one-use. A retry needs a fresh adapter.
    assert_eq!(
        block_on(prepared.prove(&local, &params, 1_048_576, pending())).err(),
        Some(Error::Service)
    );

    let mut corrupted = proof.clone();
    corrupted.bytes[0] ^= 1;
    let mut accumulated = proof.clone();
    accumulated.accumulators.push(DeferredAccumulator {
        lhs: Default::default(),
        rhs: Default::default(),
    });
    let mut unknown_version = wire.clone();
    // The version follows the tag. Then come the proof bytes and an empty list of accumulators.
    let discriminant_offset = b"midnight:proof-versioned:".len();
    assert_eq!(wire[discriminant_offset], 3);
    unknown_version[discriminant_offset] = 255;
    // The same proof bytes under the version that Ledger 9 used.
    let mut ledger_9_response = wire[..wire.len() - 1].to_vec();
    ledger_9_response[discriminant_offset] = 2;
    // Compact form of the length u32::MAX.
    let mut huge_declared_vector = wire[..=discriminant_offset].to_vec();
    huge_declared_vector.extend([3, 255, 255, 255, 255]);
    huge_declared_vector.extend(&proof.bytes);
    let cases = [
        (vec![], Error::Limit),
        (vec![0; 1_048_577], Error::Limit),
        (wire[..wire.len() - 1].to_vec(), Error::InvalidResponse),
        (
            {
                let mut bytes = wire.clone();
                bytes.push(0);
                bytes
            },
            Error::InvalidResponse,
        ),
        (ledger_9_response, Error::InvalidResponse),
        (unknown_version, Error::InvalidResponse),
        (huge_declared_vector, Error::InvalidResponse),
        (encoded(&ProofVersioned::V4(corrupted)), Error::InvalidProof),
        (
            encoded(&ProofVersioned::V4(accumulated)),
            Error::InvalidProof,
        ),
    ];
    for (bytes, expected) in cases {
        assert_eq!(
            block_on(prepared.prove(&Response::new(bytes), &params, 1_048_576, pending())).err(),
            Some(expected)
        );
    }
    assert_eq!(
        block_on(prepared.prove(&Response::new(wire.clone()), &params, 0, pending())).err(),
        Some(Error::Limit)
    );

    let deployment = prepared.deployment_intent().unwrap();
    let Some(ContractAction::Deploy(deployed)) = deployment.actions.iter_deref().next() else {
        panic!("expected deployment")
    };
    let mut other_address = deployed.address();
    other_address.0.0[0] ^= 1;
    let mut both_deployed = LedgerState::<Db>::new("local-test");
    for address in [deployed.address(), other_address] {
        both_deployed.contract = both_deployed
            .contract
            .insert(address, deployed.initial_state.clone());
    }
    let materials = [CompositionMaterial {
        bundle: &bundle,
        parameters: &params,
    }];
    let compose = |intent| PreparedComposition::from_intent(intent, &both_deployed, &materials);
    let answer = |intent| {
        let prepared = compose(intent).unwrap();
        block_on(prepared.prove(&Response::new(wire.clone()), 1_048_576, pending())).err()
    };
    assert_eq!(
        answer(with_only_call_and_composed_key(native(&prepared), |_| ())),
        None
    );
    let to_other_contract =
        with_only_call_and_composed_key(native(&prepared), |call| call.address = other_address);
    assert_eq!(answer(to_other_contract), Some(Error::InvalidProof));
    let mut other_binding = with_only_call_and_composed_key(native(&prepared), |_| ());
    other_binding.binding_commitment = rand::Rng::r#gen(&mut OsRng);
    assert_eq!(answer(other_binding), Some(Error::InvalidProof));
    let other_communication = with_only_call_and_composed_key(native(&prepared), |call| {
        call.communication_commitment = call.communication_commitment + Fr::from(1u64);
    });
    assert_eq!(
        compose(other_communication).err(),
        Some(Error::BindingMismatch)
    );
}
