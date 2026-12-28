#[path = "common/constraints.rs"]
mod constraints;
#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;

use constraints::{BYTES, COORDINATES, Classes, Relation, accepts, alias_byte};
use noctium_runtime::{
    CheckedCircuit, Execution, Expr, Plan, Value, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state, field_decimal,
    foreign::{ForeignType, ForeignUnaryOp, ForeignValue},
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
};
use num_bigint::BigUint;
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::{EmbeddedFr, EmbeddedGroupAffine, Fr};
use transient_crypto::hash::{transient_commit, transient_hash};
use transient_crypto::proofs::ProofPreimage;

const PLAN: &str =
    include_str!("fixtures/signature-helpers/321/SignatureChecks.verify.impact.json");
const CIRCUIT: &[u8] = include_bytes!("fixtures/signature-helpers/321/SignatureChecks.verify.zkir");
const K1_S: &str = "021006b7838609339e8b415a7f9acb1b661828131aef1ecbc7955dfb01f3ca0e";
const K1_ORDER: &str = "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141";
const JUBJUB_ORDER: &str =
    "6554484396890773809930967563523245729705921265872317281365359162392183254199";
const P256_S: &str = "8bf77819ca05a6b2786c76262bf7371cef97b218e96f175a3ccdda2acc058903";
const P256_ORDER: &str = "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551";
const ED25519_ORDER: &str = "1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed";

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes","values":value})
}

fn foreign(ty: &str, encoded: Vec<u8>) -> Json {
    json!({"kind":"foreign","type":ty,"bytes":encoded})
}

fn scalar_le(hex_be: &str) -> Vec<u8> {
    let mut bytes = hex::decode(hex_be).unwrap();
    assert_eq!(bytes.len(), 32);
    bytes.reverse();
    bytes
}

const K1_GENERATOR_X: &str = "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798";
const P256_GENERATOR_X: &str = "6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296";

/// Inputs where only one refusal is left. The key is minus the generator and `r` is the x of both.
/// The verification sum is the identity for `identity_digest`. For `valid_digest`, `s = 1` is a
/// valid signature.
struct EcdsaEdge {
    identity_digest: Json,
    valid_digest: Json,
    r: Json,
    one: Json,
    zero: Json,
    key: Json,
}

fn ecdsa_edge(curve: &str) -> EcdsaEdge {
    let (x, minus_generator) = match curve {
        "Secp256k1" => (K1_GENERATOR_X, 3),
        "Secp256r1" => (P256_GENERATOR_X, 2),
        other => panic!("no ECDSA edge vector for {other}"),
    };
    let scalar = format!("{curve}Scalar");
    let digest = hex::decode(x).unwrap();
    let mut next = digest.clone();
    next[31] += 1;
    EcdsaEdge {
        identity_digest: bytes(&digest),
        valid_digest: bytes(&next),
        r: foreign(&scalar, scalar_le(x)),
        one: foreign(&scalar, [vec![1], vec![0; 31]].concat()),
        zero: foreign(&scalar, vec![0; 32]),
        key: foreign(
            &format!("{curve}Point"),
            [vec![minus_generator], digest].concat(),
        ),
    }
}

fn alternate_scalar(hex_be: &str, order: &str) -> Vec<u8> {
    let scalar = BigUint::parse_bytes(hex_be.as_bytes(), 16).unwrap();
    let order = BigUint::parse_bytes(order.as_bytes(), 16).unwrap();
    let mut bytes = (order - scalar).to_bytes_le();
    bytes.resize(32, 0);
    bytes
}

fn sec1_point(x: &str, y: &str) -> Vec<u8> {
    let x = hex::decode(x).unwrap();
    let y = hex::decode(y).unwrap();
    let mut encoded = vec![2 | (y[31] & 1)];
    encoded.extend(x);
    encoded
}

fn jubjub_scalar(value: String) -> Json {
    json!({"kind":"jubjubScalar", "value":value})
}

/// The other encodings of a scalar below the field modulus: scalar + k * order.
fn unreduced_encodings(scalar: &Json) -> Vec<BigUint> {
    let modulus = noctium_runtime::MODULUS.parse::<BigUint>().unwrap();
    let order = JUBJUB_ORDER.parse::<BigUint>().unwrap();
    let scalar = scalar["value"].as_str().unwrap();
    let mut value = scalar.parse::<BigUint>().unwrap() + &order;
    let mut encodings = vec![];
    while value < modulus {
        encodings.push(value.clone());
        value += &order;
    }
    encodings
}

fn jubjub_point(point: EmbeddedGroupAffine) -> Json {
    json!({
        "kind":"jubjubPoint",
        "x":field_decimal(point.x().unwrap()),
        "y":field_decimal(point.y().unwrap()),
    })
}

fn jubjub_signature() -> (EmbeddedGroupAffine, EmbeddedGroupAffine, Fr) {
    let generator = EmbeddedGroupAffine::generator();
    let key = generator * EmbeddedFr::from(3u64);
    let announcement = generator * EmbeddedFr::from(5u64);
    let challenge = transient_hash(&[
        announcement.x().unwrap(),
        announcement.y().unwrap(),
        key.x().unwrap(),
        key.y().unwrap(),
        Fr::from(11u64),
        Fr::from(22u64),
    ]);
    let reduced = EmbeddedFr::from_le_bytes_wide(&challenge.as_le_bytes()).unwrap();
    let response = Fr::try_from(EmbeddedFr::from(5u64) + reduced * EmbeddedFr::from(3u64)).unwrap();
    (key, announcement, response)
}

fn jubjub_identity_announcement_signature() -> (EmbeddedGroupAffine, Fr) {
    let announcement = EmbeddedGroupAffine::identity();
    let key = EmbeddedGroupAffine::generator() * EmbeddedFr::from(3u64);
    let challenge = transient_hash(&[
        announcement.x().unwrap(),
        announcement.y().unwrap(),
        key.x().unwrap(),
        key.y().unwrap(),
        Fr::from(11u64),
        Fr::from(22u64),
    ]);
    let response = Fr::try_from(
        EmbeddedFr::from_le_bytes_wide(&challenge.as_le_bytes()).unwrap() * EmbeddedFr::from(3u64),
    )
    .unwrap();
    (announcement, response)
}

fn inputs() -> BTreeMap<String, Json> {
    let (j_key, j_announcement, j_response) = jubjub_signature();
    // RustCrypto k256 0.13.4 test_vectors/ecdsa.rs, in source big-endian form.
    BTreeMap::from([
        (
            "kDigest".into(),
            bytes(
                &hex::decode("4b688df40bcedbe641ddb16ff0a1842d9c67ea1c3bf63f3e0471baa664531d1a")
                    .unwrap(),
            ),
        ),
        (
            "kR".into(),
            foreign(
                "Secp256k1Scalar",
                scalar_le("241097efbf8b63bf145c8961dbdf10c310efbb3b2676bbc0f8b08505c9e2f795"),
            ),
        ),
        ("kS".into(), foreign("Secp256k1Scalar", scalar_le(K1_S))),
        (
            "kKey".into(),
            foreign(
                "Secp256k1Point",
                sec1_point(
                    "779dd197a5df977ed2cf6cb31d82d43328b790dc6b3b7d4437a427bd5847dfcd",
                    "e94b724a555b6d017bb7607c3e3281daf5b1699d6ef4124975c9237b917d426f",
                ),
            ),
        ),
        (
            "pDigest".into(),
            bytes(
                &hex::decode("44acf6b7e36c1342c2c5897204fe09504e1e2efb1a900377dbc4e7a6a133ec56")
                    .unwrap(),
            ),
        ),
        // RustCrypto p256 0.13.2 test_vectors/ecdsa.rs, in source big-endian form.
        (
            "pR".into(),
            foreign(
                "Secp256r1Scalar",
                scalar_le("f3ac8061b514795b8843e3d6629527ed2afd6b1f6a555a7acabb5e6f79c8c2ac"),
            ),
        ),
        ("pS".into(), foreign("Secp256r1Scalar", scalar_le(P256_S))),
        (
            "pKey".into(),
            foreign(
                "Secp256r1Point",
                sec1_point(
                    "1ccbe91c075fc7f4f033bfa248db8fccd3565de94bbfb12f3c59ff46c271bf83",
                    "ce4014c68811f9a21a1fdb2c0e6113e06db7ca93b7404e78dc7ccd5ca89a4ca9",
                ),
            ),
        ),
        ("jMessage0".into(), json!(field_decimal(Fr::from(11u64)))),
        ("jMessage1".into(), json!(field_decimal(Fr::from(22u64)))),
        ("jAnnouncement".into(), jubjub_point(j_announcement)),
        ("jResponse".into(), jubjub_scalar(field_decimal(j_response))),
        ("jKey".into(), jubjub_point(j_key)),
        ("edEmpty".into(), bytes(&[])),
        ("edChanged".into(), bytes(&[0])),
        (
            "edR".into(),
            foreign(
                "Curve25519Point",
                hex::decode("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155")
                    .unwrap(),
            ),
        ),
        // RFC 8032 section 7.1, test 1.
        (
            "edS".into(),
            foreign(
                "Curve25519Scalar",
                hex::decode("5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b")
                    .unwrap(),
            ),
        ),
        (
            "edKey".into(),
            foreign(
                "Curve25519Point",
                hex::decode("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
                    .unwrap(),
            ),
        ),
        (
            "ethKey".into(),
            foreign(
                "Secp256k1Point",
                hex::decode("0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")
                    .unwrap(),
            ),
        ),
    ])
}

fn returns(k: bool, p: bool, schnorr: bool) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("secp256k1Valid".into(), json!(k)),
        ("p256Valid".into(), json!(p)),
        ("schnorrValid".into(), json!(schnorr)),
        ("ed25519Valid".into(), json!(true)),
        ("changedEd25519Valid".into(), json!(false)),
        (
            "ethereumAddress".into(),
            bytes(&hex::decode("7e5f4552091a69125d5dfcb7b8c2659029395bdf").unwrap()),
        ),
    ])
}

fn signature_record(name: &str, fields: [(&str, Json); 2]) -> Json {
    json!({
        "kind": "struct",
        "id": format!("Noctium.Crypto.{name}"),
        "fields": fields.map(|(name, value)| json!({ "name": name, "value": value }))
    })
}

fn readable_ecdsa_session(
    control: &Json,
    inputs: BTreeMap<String, Json>,
    attempt_id: &str,
) -> anyhow::Result<(Session, Json, Json)> {
    let binding_text = control["binding"].as_str().expect("embedded binding");
    let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
    let binding: Json = serde_json::from_str(binding_text)?;
    let entrypoint = binding["target"]["entrypoint"]
        .as_str()
        .expect("entrypoint binding")
        .to_owned();
    let witnesses = control["witnesses"].as_array().expect("witness metadata");
    anyhow::ensure!(witnesses.len() == 1, "expected one provider");
    let witness = &witnesses[0];
    anyhow::ensure!(
        witness["parameters"] == json!([]),
        "signature provider must take no args"
    );
    let operation = witness["operation"]
        .as_str()
        .expect("provider operation")
        .to_owned();
    let capability = witness["capability"]
        .as_str()
        .expect("provider capability")
        .to_owned();
    let input = witness["name"].as_str().expect("provider name").to_owned();
    let result_type = witness["resultType"]
        .as_str()
        .expect("provider result type")
        .to_owned();
    let mut session = Session::from_json_with_invocation_target(
        control.clone(),
        inputs,
        Context {
            protocol_version: 1,
            namespace: "noctium".into(),
            base_revision: "r0".into(),
            attempt_id: attempt_id.into(),
            operations: vec![Operation {
                operation: operation.clone(),
                argument_schema: BTreeMap::new(),
                result_schema: result_type,
            }],
            providers: vec![Provider {
                input,
                operation: operation.clone(),
                capability: capability.clone(),
                arguments: BTreeMap::new(),
            }],
            commit_capability: "commit".into(),
            limits: Limits::default(),
            capabilities: vec![
                Capability {
                    id: capability,
                    namespace: "noctium".into(),
                    key_prefix: "lookup/".into(),
                    operations: vec![operation],
                },
                Capability {
                    id: "commit".into(),
                    namespace: "noctium".into(),
                    key_prefix: "noctium/".into(),
                    operations: vec![host::CAS.into()],
                },
            ],
        },
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint,
        }),
    )?;
    let pending = session.advance()?;
    anyhow::ensure!(
        pending["status"] == "need_host",
        "expected a signature provider request"
    );
    Ok((session, pending, binding))
}

/// The plan of a modified host that skips every source assertion. It prepares an execution for
/// inputs that an ordinary host refuses.
fn without_assertions(plan: PathBuf) -> anyhow::Result<Plan> {
    fn strip(value: &mut Json) {
        while value["tag"] == "assertThen" {
            *value = value["body"].take();
        }
        match value {
            Json::Array(items) => items.iter_mut().for_each(strip),
            Json::Object(fields) => fields.values_mut().for_each(strip),
            _ => {}
        }
    }
    let mut plan: Json = serde_json::from_reader(fs::File::open(plan)?)?;
    plan["circuit"]["constraints"] = json!([]);
    strip(&mut plan);
    Ok(serde_json::from_value(plan)?)
}

/// Prepares the call of a modified host. The witness fields replace the private inputs in order.
fn forge(
    plan: &Plan,
    inputs: &BTreeMap<String, Json>,
    key: Json,
    signature: &[Fr],
) -> anyhow::Result<Execution> {
    let mut inputs = inputs.clone();
    inputs.insert("key".into(), key);
    let private = plan.circuit.inputs.iter();
    let private = private.filter(|input| input.visibility == "private");
    let private = private.collect::<Vec<_>>();
    assert_eq!(private.len(), signature.len());
    for (input, value) in private.into_iter().zip(signature) {
        inputs.insert(input.name.clone(), json!(field_decimal(*value)));
    }
    let initial = create_state(plan, &BTreeMap::new())?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    prepare(plan, &inputs, &initial, params, address)
}

fn foreign_type(name: &str) -> ForeignType {
    ForeignType::parse_source_name(name).unwrap()
}

fn foreign_one(name: &str) -> ForeignValue {
    let mut one = vec![0; 32];
    one[0] = 1;
    ForeignValue::from_bytes(foreign_type(name), &one).unwrap()
}

/// The identity point as a public input.
fn identity_key(name: &str) -> Json {
    Value::Foreign(ForeignValue::zero(foreign_type(name)).unwrap()).public_json()
}

/// The ECDSA signature that holds for this digest and the identity key: s is one, and r is the x
/// coordinate of the digest times the generator.
fn signature_for_identity_key(curve: &str, digest: &Json) -> anyhow::Result<Vec<Fr>> {
    let mut digest: Vec<u8> = serde_json::from_value(digest["values"].clone())?;
    digest.reverse();
    let scalar = foreign_type(&format!("{curve}Scalar"));
    let point = ForeignValue::from_bytes_reducing(scalar, &digest)?;
    let point = point.unary(ForeignUnaryOp::MulGenerator)?;
    let r = point.unary(ForeignUnaryOp::X)?.to_bytes()?;
    let r = ForeignValue::from_bytes_reducing(scalar, &r)?;
    let s = foreign_one(&format!("{curve}Scalar"));
    Ok([r.encode()?, s.encode()?].concat())
}

fn signature_provider_response(request: &Json, attempt_id: &str, value: Json) -> TypedResponse {
    serde_json::from_value(json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": attempt_id,
        "outcome": "value",
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
        "value": value,
    }))
    .unwrap()
}

#[test]
#[ignore = "requires fresh ReadableECDSA artifacts in NOCTIUM_READABLE_ECDSA_DIR"]
fn readable_ecdsa_callbacks_match_vectors_and_handle_invalid_scalars() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var_os("NOCTIUM_READABLE_ECDSA_DIR").unwrap());
    let supplied = inputs();
    let cases = [
        (
            "ReadableECDSA.k1",
            "keySignatureK1",
            "Secp256k1EcdsaSignature",
            "Secp256k1Scalar",
            "kDigest",
            "kKey",
            "kR",
            "kS",
        ),
        (
            "ReadableECDSA.r1",
            "keySignatureR1",
            "Secp256r1EcdsaSignature",
            "Secp256r1Scalar",
            "pDigest",
            "pKey",
            "pR",
            "pS",
        ),
    ];

    for (stem, provider, signature_type, scalar_type, digest_name, key_name, r_name, s_name) in
        cases
    {
        let control: Json = serde_json::from_reader(fs::File::open(
            directory.join(format!("{stem}.witness.control.json")),
        )?)?;
        let plan: Plan = serde_json::from_reader(fs::File::open(
            directory.join(format!("{stem}.impact.json")),
        )?)?;
        let circuit_bytes = fs::read(directory.join(format!("{stem}.zkir")))?;
        let circuit = load_circuit(circuit_bytes.as_slice())?;
        let initial = create_state(&plan, &BTreeMap::new())?;
        let base_digest = supplied[digest_name].clone();
        let key = supplied[key_name].clone();
        let valid_signature = signature_record(
            signature_type,
            [
                ("r", supplied[r_name].clone()),
                ("s", supplied[s_name].clone()),
            ],
        );
        let run = |key: &Json,
                   digest: Json,
                   signature: Json,
                   suffix: char|
         -> anyhow::Result<(Session, Json, Json)> {
            let attempt_id = suffix.to_string().repeat(64);
            let call_inputs =
                BTreeMap::from([("digest".into(), digest), ("key".into(), key.clone())]);
            let (mut session, pending, binding) =
                readable_ecdsa_session(&control, call_inputs, &attempt_id)?;
            let request = &pending["request"];
            anyhow::ensure!(
                request["name"] == provider,
                "unexpected ECDSA provider request"
            );
            anyhow::ensure!(
                request["arguments"] == json!([]),
                "signature provider takes no args"
            );
            anyhow::ensure!(
                session.advance()? == pending,
                "provider request lost correlation"
            );
            session.resume_typed(signature_provider_response(request, &attempt_id, signature))?;
            let terminal = session.advance()?;
            Ok((session, terminal, binding))
        };
        let check_result =
            |session: &mut Session, binding: &Json, expected: bool| -> anyhow::Result<()> {
                let completion = session.private_completion(&binding["nativeRelation"])?;
                let native_inputs: BTreeMap<String, Json> =
                    serde_json::from_value(completion["inputs"].clone())?;
                let mut execution = prepare(
                    &plan,
                    &native_inputs,
                    &initial,
                    &ledger::structure::INITIAL_PARAMETERS,
                    coin_structure::contract::ContractAddress::default(),
                )?;
                assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
                let returns = execution.returns_json();
                assert_eq!(returns["signatureValid"], json!(expected));
                assert_eq!(returns.len(), 1);
                // An invalid signature may stay invalid after changing r. Hold a
                // successful result fixed to isolate the private signature binding.
                if expected {
                    let private = &mut execution.preimage.private_transcript[0];
                    *private = *private + Fr::from(1u64);
                    refused_in(
                        format_args!("{stem} accepted changed private input"),
                        execution.preimage.check(circuit.as_ir()),
                        "Communications commitment mismatch",
                    );
                }
                Ok(())
            };

        let mut changed_digest = base_digest.clone();
        let first_byte = changed_digest["values"][0].as_u64().unwrap();
        changed_digest["values"][0] = json!(first_byte ^ 1);
        let (s, order) = if s_name == "pS" {
            (P256_S, P256_ORDER)
        } else {
            (K1_S, K1_ORDER)
        };
        let alternate = signature_record(
            signature_type,
            [
                ("r", supplied[r_name].clone()),
                ("s", foreign(scalar_type, alternate_scalar(s, order))),
            ],
        );
        let signatures = [
            ("known vector", valid_signature, 'b', 'c'),
            ("alternate S", alternate, 'f', 'a'),
        ];
        let mut honest = Json::Null;
        for (case, signature, valid_attempt, changed_attempt) in signatures {
            let (mut session, status, binding) =
                run(&key, base_digest.clone(), signature.clone(), valid_attempt)?;
            assert_eq!(status["status"], "completed", "{stem} {case} valid digest");
            check_result(&mut session, &binding, true)?;
            honest = session.private_completion(&binding["nativeRelation"])?["inputs"].clone();

            let (mut session, status, binding) =
                run(&key, changed_digest.clone(), signature, changed_attempt)?;
            assert_eq!(
                status["status"], "completed",
                "{stem} {case} changed digest"
            );
            check_result(&mut session, &binding, false)?;
        }

        // Without this check, anyone could sign any message for the identity key.
        let curve = scalar_type.strip_suffix("Scalar").unwrap();
        let lenient = without_assertions(directory.join(format!("{stem}.impact.json")))?;
        let forged = forge(
            &lenient,
            &serde_json::from_value(honest)?,
            identity_key(&format!("{curve}Point")),
            &signature_for_identity_key(curve, &base_digest)?,
        )?;
        assert_eq!(forged.returns_json()["signatureValid"], json!(true));
        Relation::new(&circuit_bytes).one_constraint_refuses(&forged, &forged.preimage, stem);

        let zero_r = signature_record(
            signature_type,
            [
                ("r", foreign(scalar_type, vec![0; 32])),
                ("s", supplied[s_name].clone()),
            ],
        );
        let (mut session, status, binding) = run(&key, supplied[digest_name].clone(), zero_r, 'd')?;
        assert_eq!(status["status"], "completed", "{stem} zero r");
        check_result(&mut session, &binding, false)?;

        let zero_s = signature_record(
            signature_type,
            [
                ("r", supplied[r_name].clone()),
                ("s", foreign(scalar_type, vec![0; 32])),
            ],
        );
        let (mut session, status, binding) = run(&key, supplied[digest_name].clone(), zero_s, 'e')?;
        assert_eq!(status["status"], "completed", "{stem} zero s");
        check_result(&mut session, &binding, false)?;

        let edge = ecdsa_edge(scalar_type.strip_suffix("Scalar").unwrap());
        for (case, digest, s, expected, attempt) in [
            ("s = 1", &edge.valid_digest, &edge.one, true, '5'),
            (
                "s = 0 in its place",
                &edge.valid_digest,
                &edge.zero,
                false,
                '6',
            ),
            ("identity sum", &edge.identity_digest, &edge.one, false, '7'),
        ] {
            let signature =
                signature_record(signature_type, [("r", edge.r.clone()), ("s", s.clone())]);
            let (mut session, status, binding) =
                run(&edge.key, digest.clone(), signature, attempt)?;
            assert_eq!(status["status"], "completed", "{stem} {case}");
            check_result(&mut session, &binding, expected)?;
        }

        let records: Json =
            serde_json::from_str(include_str!("../../tests/fixtures/ecdsa-digest-order.json"))?;
        let case = records["cases"]
            .as_array()
            .unwrap()
            .iter()
            .find(|case| case["typedProvider"] == provider)
            .unwrap();
        assert_eq!(case["signatureType"], signature_type);
        assert_eq!(case["scalarType"], scalar_type);
        let reduction_key = foreign(
            key["type"].as_str().unwrap(),
            hex::decode(case["fixedKeySec1"].as_str().unwrap())?,
        );
        let fixed = |name: &str| {
            foreign(
                scalar_type,
                scalar_le(case["fixedSignature"][name].as_str().unwrap()),
            )
        };
        let reduction_signature =
            signature_record(signature_type, [("r", fixed("r")), ("s", fixed("s"))]);
        for (name, attempt) in [
            ("zero", '1'),
            ("order", '2'),
            ("orderPlusOne", '3'),
            ("reversedOrder", '4'),
        ] {
            let digest = hex::decode(case["digestsBigEndian"][name].as_str().unwrap())?;
            assert_eq!(digest.len(), 32);
            let (mut session, status, binding) = run(
                &reduction_key,
                bytes(&digest),
                reduction_signature.clone(),
                attempt,
            )?;
            assert_eq!(status["status"], "completed", "{stem} {name}");
            check_result(
                &mut session,
                &binding,
                case["results"][name].as_bool().unwrap(),
            )?;
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh ReadableSignatures artifacts in NOCTIUM_READABLE_SIGNATURES_DIR"]
fn readable_schnorr_and_ed25519_callbacks_match_vectors() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var_os("NOCTIUM_READABLE_SIGNATURES_DIR").unwrap());
    let supplied = inputs();

    let schnorr_stem = "ReadableSignatures.schnorr";
    let schnorr_control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{schnorr_stem}.witness.control.json")),
    )?)?;
    let schnorr_plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{schnorr_stem}.impact.json")),
    )?)?;
    let schnorr_circuit = load_circuit(fs::File::open(
        directory.join(format!("{schnorr_stem}.zkir")),
    )?)?;
    let schnorr_initial = create_state(&schnorr_plan, &BTreeMap::new())?;
    let schnorr_inputs = BTreeMap::from([
        ("message0".into(), supplied["jMessage0"].clone()),
        (
            "changedMessage0".into(),
            json!(field_decimal(Fr::from(12u64))),
        ),
        ("message1".into(), supplied["jMessage1"].clone()),
        ("key".into(), supplied["jKey"].clone()),
    ]);
    let schnorr_signature = signature_record(
        "JubjubSchnorrSignature",
        [
            ("announcement", supplied["jAnnouncement"].clone()),
            ("response", supplied["jResponse"].clone()),
        ],
    );
    let schnorr_attempt = "e".repeat(64);
    let (mut schnorr_session, schnorr_pending, schnorr_binding) =
        readable_ecdsa_session(&schnorr_control, schnorr_inputs, &schnorr_attempt)?;
    let schnorr_request = &schnorr_pending["request"];
    assert_eq!(schnorr_request["name"], "schnorrSignature");
    assert_eq!(schnorr_request["arguments"], json!([]));
    assert_eq!(schnorr_session.advance()?, schnorr_pending);
    let mut malformed = schnorr_signature.clone();
    malformed["fields"].as_array_mut().unwrap().pop();
    let mut refused = vec![(malformed, "aggregate field arity mismatch")];
    let encodings = unreduced_encodings(&supplied["jResponse"]);
    assert!(!encodings.is_empty());
    for encoding in encodings {
        let mut unreduced = schnorr_signature.clone();
        unreduced["fields"][1]["value"] = jubjub_scalar(encoding.to_str_radix(10));
        refused.push((unreduced, "Jubjub scalar out of range"));
    }
    for (value, reason) in refused {
        exact::refused(
            schnorr_session.resume_typed(signature_provider_response(
                schnorr_request,
                &schnorr_attempt,
                value,
            )),
            reason,
        );
        assert_eq!(schnorr_session.advance()?, schnorr_pending);
    }
    schnorr_session.resume_typed(signature_provider_response(
        schnorr_request,
        &schnorr_attempt,
        schnorr_signature,
    ))?;
    let schnorr_terminal = schnorr_session.advance()?;
    assert_eq!(schnorr_terminal["status"], "completed");
    assert!(schnorr_terminal.get("request").is_none());
    let schnorr_completion =
        schnorr_session.private_completion(&schnorr_binding["nativeRelation"])?;
    let schnorr_native_inputs: BTreeMap<String, Json> =
        serde_json::from_value(schnorr_completion["inputs"].clone())?;
    let schnorr_execution = prepare(
        &schnorr_plan,
        &schnorr_native_inputs,
        &schnorr_initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(
        check(&schnorr_execution, &schnorr_circuit)?,
        schnorr_execution.activity_schedule
    );
    assert_eq!(
        schnorr_execution.returns_json()["signatureValid"],
        json!(true)
    );
    assert_eq!(
        schnorr_execution.returns_json()["changedSignatureValid"],
        json!(false)
    );
    // Without this check, one signature would hold for every message and the identity key.
    let generator = EmbeddedGroupAffine::generator();
    let forged = forge(
        &without_assertions(directory.join(format!("{schnorr_stem}.impact.json")))?,
        &schnorr_native_inputs,
        jubjub_point(EmbeddedGroupAffine::identity()),
        &[
            generator.x().unwrap(),
            generator.y().unwrap(),
            Fr::from(1u64),
        ],
    )?;
    let both = BTreeMap::from([
        ("signatureValid".to_owned(), json!(true)),
        ("changedSignatureValid".to_owned(), json!(true)),
    ]);
    assert_eq!(forged.returns_json(), both);
    let schnorr_bytes = fs::read(directory.join(format!("{schnorr_stem}.zkir")))?;
    Relation::new(&schnorr_bytes).one_constraint_refuses(&forged, &forged.preimage, schnorr_stem);

    let ed_stem = "ReadableSignatures.ed25519";
    let ed_control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{ed_stem}.witness.control.json")),
    )?)?;
    let ed_plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{ed_stem}.impact.json")),
    )?)?;
    let ed_circuit = load_circuit(fs::File::open(directory.join(format!("{ed_stem}.zkir")))?)?;
    let ed_initial = create_state(&ed_plan, &BTreeMap::new())?;
    let ed_inputs = BTreeMap::from([
        ("message".into(), supplied["edEmpty"].clone()),
        ("changedMessage".into(), supplied["edChanged"].clone()),
        ("key".into(), supplied["edKey"].clone()),
    ]);
    let ed_signature = signature_record(
        "Ed25519Signature",
        [
            ("r", supplied["edR"].clone()),
            ("s", supplied["edS"].clone()),
        ],
    );
    let ed_attempt = "f".repeat(64);
    let (mut ed_session, ed_pending, ed_binding) =
        readable_ecdsa_session(&ed_control, ed_inputs, &ed_attempt)?;
    let ed_request = &ed_pending["request"];
    assert_eq!(ed_request["name"], "ed25519Signature");
    assert_eq!(ed_request["arguments"], json!([]));
    assert_eq!(ed_session.advance()?, ed_pending);
    ed_session.resume_typed(signature_provider_response(
        ed_request,
        &ed_attempt,
        ed_signature,
    ))?;
    let ed_terminal = ed_session.advance()?;
    assert_eq!(ed_terminal["status"], "completed");
    assert!(ed_terminal.get("request").is_none());
    let ed_completion = ed_session.private_completion(&ed_binding["nativeRelation"])?;
    let ed_native_inputs: BTreeMap<String, Json> =
        serde_json::from_value(ed_completion["inputs"].clone())?;
    let ed_execution = prepare(
        &ed_plan,
        &ed_native_inputs,
        &ed_initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(
        check(&ed_execution, &ed_circuit)?,
        ed_execution.activity_schedule
    );
    assert_eq!(ed_execution.returns_json()["signatureValid"], json!(true));
    assert_eq!(
        ed_execution.returns_json()["changedSignatureValid"],
        json!(false)
    );
    // Without this check, one signature would hold for every message and the identity key.
    let one = foreign_one("Curve25519Scalar");
    let generator = one.unary(ForeignUnaryOp::MulGenerator)?;
    let forged = forge(
        &without_assertions(directory.join(format!("{ed_stem}.impact.json")))?,
        &ed_native_inputs,
        identity_key("Curve25519Point"),
        &[generator.encode()?, one.encode()?].concat(),
    )?;
    assert_eq!(forged.returns_json(), both);
    let ed_bytes = fs::read(directory.join(format!("{ed_stem}.zkir")))?;
    Relation::new(&ed_bytes).one_constraint_refuses(&forged, &forged.preimage, ed_stem);

    Ok(())
}

/// Gives each signature component a second encoding, and returns this encoding.
///
/// Without these checks, one r or s would have several records that a contract sees as different,
/// so a contract that remembers used records would accept the same signature again. Every other
/// circuit that reads a curve value from a record gets its checks from the same compiler function.
fn refuse_second_encodings(relation: &Relation, claim: &Execution) {
    let power = |bits: usize| BigUint::from(1u8) << bits;
    let order = BigUint::parse_bytes(ED25519_ORDER.as_bytes(), 16).unwrap();
    for (name, alias) in [
        ("k1.r.$curve0", power(192)),
        ("k1.s.$curve0", power(192)),
        ("r1.r.$curve0", power(192)),
        ("r1.s.$curve0", power(192)),
        ("ed.r.$curve0", power(192)),
        ("ed.r.$curve2", power(192)),
        // The decoder adds the limbs of this scalar as field elements, so the order disappears.
        ("ed.s.$curve0", order),
    ] {
        let input = format!("%input_{name}");
        let place = relation.offset("private_input", &input);
        let alias = Fr::from_le_bytes(&alias.to_bytes_le()).unwrap();
        let mut altered = claim.preimage.clone();
        altered.private_transcript[place] = altered.private_transcript[place] + alias;
        // The circuit returns its private inputs in order.
        let (_, opening) = altered.communications_commitment.unwrap();
        let commitment = transient_commit(&altered.private_transcript[..], opening);
        altered.communications_commitment = Some((commitment, opening));
        relation.one_constraint_refuses(claim, &altered, name);
    }
}

#[test]
#[ignore = "requires fresh SignaturePayloads artifacts in NOCTIUM_SIGNATURE_PAYLOADS_DIR"]
fn portable_signature_records_roundtrip_and_reject_wrong_identity() -> anyhow::Result<()> {
    let dir = PathBuf::from(std::env::var_os("NOCTIUM_SIGNATURE_PAYLOADS_DIR").unwrap());
    let entry = "echo";
    let stem = format!("SignaturePayloads.{entry}");
    let control: Json = serde_json::from_reader(fs::File::open(
        dir.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding_text = control["binding"].as_str().expect("embedded binding");
    let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
    let values = inputs();
    let signatures = BTreeMap::from([
        (
            "schnorr".into(),
            signature_record(
                "JubjubSchnorrSignature",
                [
                    ("announcement", values["jAnnouncement"].clone()),
                    ("response", values["jResponse"].clone()),
                ],
            ),
        ),
        (
            "k1".into(),
            signature_record(
                "Secp256k1EcdsaSignature",
                [("r", values["kR"].clone()), ("s", values["kS"].clone())],
            ),
        ),
        (
            "r1".into(),
            signature_record(
                "Secp256r1EcdsaSignature",
                [("r", values["pR"].clone()), ("s", values["pS"].clone())],
            ),
        ),
        (
            "ed".into(),
            signature_record(
                "Ed25519Signature",
                [("r", values["edR"].clone()), ("s", values["edS"].clone())],
            ),
        ),
    ]);
    let start = |entry: &str, control: &Json, pin: &str, inputs| {
        Session::from_json_with_invocation_target(
            control.clone(),
            inputs,
            Context {
                protocol_version: 1,
                namespace: "noctium".into(),
                base_revision: "r0".into(),
                attempt_id: "b".repeat(64),
                operations: vec![],
                providers: vec![],
                commit_capability: "commit".into(),
                limits: Limits::default(),
                capabilities: vec![Capability {
                    id: "commit".into(),
                    namespace: "noctium".into(),
                    key_prefix: "noctium/".into(),
                    operations: vec![host::CAS.into()],
                }],
            },
            Some(pin),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
                entrypoint: entry.into(),
            }),
        )
    };
    for (name, other, wrong_role) in [
        ("k1", "r1", "pR"),
        ("r1", "k1", "kR"),
        ("ed", "schnorr", "kKey"),
        ("schnorr", "ed", "edR"),
    ] {
        let mut wrong_identity = signatures.clone();
        wrong_identity.get_mut(name).unwrap()["id"] = signatures[other]["id"].clone();
        exact::refused(
            start(entry, &control, &pin, wrong_identity),
            "aggregate nominal type mismatch",
        );
        let mut wrong_curve = signatures.clone();
        wrong_curve.get_mut(name).unwrap()["fields"][0]["value"] = values[wrong_role].clone();
        exact::refused(
            start(entry, &control, &pin, wrong_curve),
            if name == "schnorr" {
                "unknown or missing aggregate field"
            } else {
                "aggregate curve value type mismatch"
            },
        );
        if name == "schnorr" {
            let mut wrong_kind = signatures.clone();
            wrong_kind.get_mut(name).unwrap()["fields"][0]["value"]["kind"] = json!("foreign");
            exact::refused(
                start(entry, &control, &pin, wrong_kind),
                "aggregate curve value type mismatch",
            );
        }
        let mut missing = signatures.clone();
        missing.get_mut(name).unwrap()["fields"]
            .as_array_mut()
            .unwrap()
            .pop();
        exact::refused(
            start(entry, &control, &pin, missing),
            "aggregate field arity mismatch",
        );
    }
    for (name, order) in [
        ("k1", K1_ORDER),
        ("r1", P256_ORDER),
        (
            "ed",
            "1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed",
        ),
    ] {
        let mut invalid = signatures.clone();
        invalid.get_mut(name).unwrap()["fields"][1]["value"]["bytes"] = json!(scalar_le(order));
        exact::refused(
            start(entry, &control, &pin, invalid),
            "foreign bytes are not canonical",
        );
    }

    let roundtrip = |entry: &str, records: &BTreeMap<String, Json>| -> anyhow::Result<_> {
        let stem = format!("SignaturePayloads.{entry}");
        let control: Json = serde_json::from_reader(fs::File::open(
            dir.join(format!("{stem}.witness.control.json")),
        )?)?;
        let binding_text = control["binding"].as_str().expect("embedded binding");
        let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
        let binding: Json = serde_json::from_str(binding_text)?;
        let plan: Plan =
            serde_json::from_reader(fs::File::open(dir.join(format!("{stem}.impact.json")))?)?;
        let circuit_bytes = fs::read(dir.join(format!("{stem}.zkir")))?;
        let circuit = load_circuit(circuit_bytes.as_slice())?;
        let initial = create_state(&plan, &BTreeMap::new())?;
        let mut inputs = records.clone();
        if entry == "frames" {
            inputs.remove("schnorr");
        }
        let mut session = start(entry, &control, &pin, inputs)?;
        assert_eq!(session.advance()?["status"], "completed");
        let completion = session.private_completion(&binding["nativeRelation"])?;
        let mut execution = prepare(
            &plan,
            &serde_json::from_value(completion["inputs"].clone())?,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        let returned = execution.returns_json();
        if entry == "echo" {
            for (name, record) in records {
                assert_eq!(&returned[&format!("{name}Result")], record);
            }
            refuse_second_encodings(&Relation::new(&circuit_bytes), &execution);
        } else {
            for name in ["k1", "r1", "ed"] {
                let record = &records[name]["fields"];
                let mut frame = Vec::new();
                for (i, field) in ["r", "s"].into_iter().enumerate() {
                    assert_eq!(record[i]["name"], field);
                    let bytes: [u8; 32] =
                        serde_json::from_value(record[i]["value"]["bytes"].clone())?;
                    frame.extend(bytes);
                }
                assert_eq!(returned[&format!("{name}Bytes")], bytes(&frame));
            }
        }
        let (commitment, randomness) = execution.preimage.communications_commitment.unwrap();
        execution.preimage.communications_commitment =
            Some((commitment + Fr::from(1u64), randomness));
        refused(
            execution.preimage.check(circuit.as_ir()),
            "Communications commitment mismatch",
        );
        Ok(returned)
    };
    roundtrip("echo", &signatures)?;
    let original = roundtrip("frames", &signatures)?;
    let mut swapped = signatures.clone();
    for name in ["k1", "r1"] {
        let fields = &mut swapped.get_mut(name).unwrap()["fields"];
        fields[0]["value"] = signatures[name]["fields"][1]["value"].clone();
        fields[1]["value"] = signatures[name]["fields"][0]["value"].clone();
    }
    roundtrip("echo", &swapped)?;
    let reordered = roundtrip("frames", &swapped)?;
    for name in ["k1Bytes", "r1Bytes"] {
        assert_ne!(original[name], reordered[name]);
    }
    let (identity, response) = jubjub_identity_announcement_signature();
    let mut announcement = signatures;
    let fields = &mut announcement.get_mut("schnorr").unwrap()["fields"];
    fields[0]["value"] = jubjub_point(identity);
    fields[1]["value"]["value"] = json!(field_decimal(response));
    roundtrip("echo", &announcement)?;
    Ok(())
}

#[test]
fn signature_helpers_match_known_vectors_and_reject_invalid_preconditions() {
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    let circuit = load_circuit(CIRCUIT).unwrap();
    check_signature_vectors(&plan, &circuit);
}

fn signature_execution(supplied: &BTreeMap<String, Json>) -> Execution {
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    let state = create_state(&plan, &BTreeMap::new()).unwrap();
    let address = coin_structure::contract::ContractAddress::default();
    let params = &ledger::structure::INITIAL_PARAMETERS;
    prepare(&plan, supplied, &state, params, address).unwrap()
}

/// Inputs that make each signature wrong, so that every result but the address is false.
fn wrong_signatures() -> BTreeMap<String, Json> {
    let mut supplied = inputs();
    let mut one = vec![0; 32];
    one[0] = 1;
    for (name, ty) in [
        ("kR", "Secp256k1Scalar"),
        ("pR", "Secp256r1Scalar"),
        ("edS", "Curve25519Scalar"),
    ] {
        supplied.insert(name.into(), foreign(ty, one.clone()));
    }
    supplied.insert("jMessage0".into(), json!(field_decimal(Fr::from(12u64))));
    supplied
}

/// Keeps the claimed results and replaces one private input.
fn with_private(
    relation: &Relation,
    preimage: &ProofPreimage,
    name: &str,
    value: &[Fr],
) -> ProofPreimage {
    relation.with_input(preimage, "private_input", &format!("%input_{name}"), value)
}

fn foreign_zero(ty: &str) -> Vec<Fr> {
    let ty = ForeignType::parse_source_name(ty).unwrap();
    ForeignValue::zero(ty).unwrap().encode().unwrap()
}

#[test]
fn signature_results_refuse_another_key_message_or_signature() {
    let circuit = load_circuit(CIRCUIT).unwrap();
    let mut claim = signature_execution(&inputs());
    assert_eq!(claim.returns_json(), returns(true, true, true));
    check(&claim, &circuit).unwrap();
    let generator = EmbeddedGroupAffine::generator();
    let mut one = vec![0; 32];
    one[0] = 1;
    let k1_generator = "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798";
    let p256_generator = "036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296";
    let k1_generator = foreign("Secp256k1Point", hex::decode(k1_generator).unwrap());
    let edwards_generator = [vec![0x58], vec![0x66; 31]].concat();
    let edwards_generator = foreign("Curve25519Point", edwards_generator);
    let other = [
        ("kDigest", bytes(&one)),
        ("kR", foreign("Secp256k1Scalar", one.clone())),
        ("kS", foreign("Secp256k1Scalar", one.clone())),
        ("kKey", k1_generator),
        ("pDigest", bytes(&one)),
        ("pR", foreign("Secp256r1Scalar", one.clone())),
        ("pS", foreign("Secp256r1Scalar", one.clone())),
        (
            "pKey",
            foreign("Secp256r1Point", hex::decode(p256_generator).unwrap()),
        ),
        ("jMessage0", json!("12")),
        ("jMessage1", json!("23")),
        ("jAnnouncement", jubjub_point(generator)),
        ("jResponse", jubjub_scalar("1".into())),
        ("jKey", jubjub_point(generator)),
        ("edR", edwards_generator.clone()),
        ("edS", foreign("Curve25519Scalar", one.clone())),
        ("edKey", edwards_generator),
        ("ethKey", inputs()["kKey"].clone()),
    ];
    for (name, value) in other {
        let mut supplied = inputs();
        supplied.insert(name.into(), value);
        let honest = signature_execution(&supplied);
        check(&honest, &circuit).unwrap();
        assert_ne!(honest.returns_json(), claim.returns_json(), "{name}");
        let mut altered = claim.preimage.clone();
        altered.private_transcript = honest.preimage.private_transcript.clone();
        assert!(!accepts(&circuit, &mut claim, &altered), "{name}");
    }
}

/// These signatures replace an operand that ECDSA cannot use. The replacement must not verify.
#[test]
fn an_ecdsa_result_refuses_a_zero_scalar_or_an_identity_sum() {
    let circuit = load_circuit(CIRCUIT).unwrap();
    for (name, curve, refused) in [
        ("k", "Secp256k1", returns(false, true, true)),
        ("p", "Secp256r1", returns(true, false, true)),
    ] {
        let edge = ecdsa_edge(curve);
        let mut valid = inputs();
        for (field, value) in [
            ("Digest", &edge.valid_digest),
            ("R", &edge.r),
            ("S", &edge.one),
            ("Key", &edge.key),
        ] {
            valid.insert(format!("{name}{field}"), value.clone());
        }
        let mut claim = signature_execution(&valid);
        assert_eq!(claim.returns_json(), returns(true, true, true));
        check(&claim, &circuit).unwrap();
        for (field, value) in [
            ("R", &edge.zero),
            ("S", &edge.zero),
            ("Digest", &edge.identity_digest),
        ] {
            let mut supplied = valid.clone();
            supplied.insert(format!("{name}{field}"), value.clone());
            let honest = signature_execution(&supplied);
            check(&honest, &circuit).unwrap();
            assert_eq!(honest.returns_json(), refused, "{curve} {field}");
            let mut altered = claim.preimage.clone();
            altered.private_transcript = honest.preimage.private_transcript.clone();
            assert!(!accepts(&circuit, &mut claim, &altered), "{curve} {field}");
        }
    }
}

#[test]
fn signature_inputs_refuse_noncanonical_scalars_and_points_off_the_curve() {
    let circuit = load_circuit(CIRCUIT).unwrap();
    let relation = Relation::new(CIRCUIT);
    let mut claim = signature_execution(&wrong_signatures());
    check(&claim, &circuit).unwrap();
    let limb = BigUint::from(1u8) << 192usize;
    for (name, order) in [("kR", K1_ORDER), ("pR", P256_ORDER), ("edS", ED25519_ORDER)] {
        let start = relation.offset("private_input", &format!("%input_{name}"));
        let limbs = &claim.preimage.private_transcript[start..start + 2];
        let [low, high] = [0, 1].map(|index| BigUint::from_bytes_le(&limbs[index].as_le_bytes()));
        let order = BigUint::parse_bytes(order.as_bytes(), 16).unwrap();
        let same = low + high * &limb + order;
        let same = [&same % &limb, same / &limb]
            .map(|part| Fr::from_le_bytes(&part.to_bytes_le()).unwrap());
        let altered = with_private(&relation, &claim.preimage, name, &same);
        assert!(
            !accepts(&circuit, &mut claim, &altered),
            "{name} plus its order"
        );
    }
    for name in [
        "kKey",
        "pKey",
        "jAnnouncement_x",
        "jKey_x",
        "edR",
        "edKey",
        "ethKey",
    ] {
        let start = relation.offset("private_input", &format!("%input_{name}"));
        let moved = claim.preimage.private_transcript[start] + Fr::from(1u64);
        let altered = with_private(&relation, &claim.preimage, name, &[moved]);
        assert!(
            !accepts(&circuit, &mut claim, &altered),
            "{name} off its curve"
        );
    }
}

/// Refuses each digest byte outside its width of 8 bits.
fn check_byte_widths(relation: &Relation, claim: &mut Execution) {
    let width = |name: &str| relation.find(&format!("constrain_bits %input_{name} 8"));
    for digest in ["kDigest", "pDigest"] {
        let start = relation.offset("private_input", &format!("%input_{digest}_byte_0"));
        for byte in 0..31 {
            let mut altered = claim.preimage.clone();
            alias_byte(&mut altered.private_transcript[start..start + 31], byte);
            let name = format!("{digest}_byte_{byte}");
            relation.refused_only_by(width(&name), claim, &altered, &name);
        }
    }
    // Each of these bytes fills a field element of its own, whose width bytes_from_natives checks.
    for name in ["kDigest_byte_31", "pDigest_byte_31", "edChanged_byte_0"] {
        let altered = with_private(relation, &claim.preimage, name, &[Fr::from(256u64)]);
        relation.refused_again(&[width(name)], BYTES, &altered, name);
    }
}

/// Refuses identity keys.
fn check_assertions(relation: &Relation, claim: &mut Execution) {
    for (name, compared, identity) in [
        ("kKey", "%input_kKey == %v8", foreign_zero("Secp256k1Point")),
        (
            "pKey",
            "%input_pKey == %v119",
            foreign_zero("Secp256r1Point"),
        ),
        (
            "jKey_x",
            "%v5 == %v228",
            vec![Fr::from(0u64), Fr::from(1u64)],
        ),
        ("edKey", "%v239 == %v241", foreign_zero("Curve25519Point")),
    ] {
        let assert = relation.find(&format!("assert {compared} == 0x00"));
        let altered = with_private(relation, &claim.preimage, name, &identity);
        relation.refused_only_by(assert, claim, &altered, name);
    }
    // The identity of a Weierstrass curve has no coordinates.
    let compared = "%input_ethKey == %v8";
    let repeated = [
        relation.find(&format!("assert {compared} == 0x00")),
        relation.find(&format!("assert not({compared})")),
    ];
    let identity = foreign_zero("Secp256k1Point");
    let altered = with_private(relation, &claim.preimage, "ethKey", &identity);
    relation.refused_again(&repeated, COORDINATES, &altered, "ethKey");
}

#[test]
fn each_signature_constraint_is_noticed_or_repeated_by_another_instruction() {
    let relation = Relation::new(CIRCUIT);
    let mut claim = signature_execution(&wrong_signatures());
    check(&claim, &relation.without(&[])).unwrap();
    let mut expected = returns(false, false, false);
    expected.insert("ed25519Valid".into(), json!(false));
    assert_eq!(claim.returns_json(), expected);
    relation.classify_constants(&claim);
    check_byte_widths(&relation, &mut claim);
    check_assertions(&relation, &mut claim);

    for name in ["jAnnouncement_x", "jKey_x"] {
        let start = relation.offset("private_input", &format!("%input_{name}"));
        let x = claim.preimage.private_transcript[start] + Fr::from(2u64);
        let altered = with_private(&relation, &claim.preimage, name, &[x]);
        relation.refused_by_execution("from_coordinates", "Cannot build a Jubjub point", &altered);
    }
    // The executor reduces a response, so it needs the comparison with the reduced response.
    let bound = relation.find("constrain_eq %input_jResponse %v4");
    for encoding in unreduced_encodings(&inputs()["jResponse"]) {
        let encoding = noctium_runtime::canonical_field(&encoding.to_str_radix(10)).unwrap();
        let altered = with_private(&relation, &claim.preimage, "jResponse", &[encoding]);
        relation.refused_only_by(bound, &mut claim, &altered, "jResponse");
    }
    relation.assert_classes(&Classes {
        noticed: 62 + 4 + 1,
        repeated: 3 + 2,
        constant: &["constrain_eq 0x00 %v229", "constrain_eq 0x01 %v230"],
        // ECDSA inverts one instead of a zero s. It reads the coordinates of the key, which is not
        // the identity, instead of an identity sum. So no execution breaks its last four checks.
        by_reading: &[
            "constrain_eq %input_jAnnouncement_x %v1",
            "constrain_eq %input_jAnnouncement_y %v2",
            "constrain_eq %input_jKey_x %v6",
            "constrain_eq %input_jKey_y %v7",
            "assert not(%v89 == %v11)",
            "assert not(%v100 == %v8)",
            "assert not(%v198 == %v122)",
            "assert not(%v209 == %v119)",
        ],
        ..Classes::default()
    });
}

#[test]
fn ethereum_address_binds_the_key_concatenation_and_the_digest_slice() {
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    let circuit = load_circuit(CIRCUIT).unwrap();
    let state = create_state(&plan, &BTreeMap::new()).unwrap();
    let execute = |plan: &Plan| {
        let address = coin_structure::contract::ContractAddress::default();
        let params = &ledger::structure::INITIAL_PARAMETERS;
        prepare(plan, &inputs(), &state, params, address).unwrap()
    };
    let honest = execute(&plan);
    check(&honest, &circuit).unwrap();
    let known = hex::decode("7e5f4552091a69125d5dfcb7b8c2659029395bdf").unwrap();
    assert_eq!(honest.returns_json()["ethereumAddress"], bytes(&known));

    for position in [0, 19] {
        let mut values = known.clone();
        values[position] ^= 1;
        let mut forged = plan.clone();
        let result = forged
            .returns
            .iter_mut()
            .find(|r| r.name == "ethereumAddress");
        result.unwrap().expression = Expr::BytesLiteral { length: 20, values };
        refused_in(
            format_args!("changed byte {position}"),
            execute(&forged).preimage.check(circuit.as_ir()),
            "Communications commitment mismatch",
        );
    }

    let relation: Json = serde_json::from_slice(CIRCUIT).unwrap();
    let instructions = relation["instructions"].as_array().unwrap();
    let last = |op: &str| instructions.iter().rposition(|i| i["op"] == op).unwrap();
    let mut moved = relation.clone();
    assert_eq!(moved["instructions"][last("slice")]["start"], json!(12));
    moved["instructions"][last("slice")]["start"] = json!(11);
    let mut swapped = relation.clone();
    let parts = &mut swapped["instructions"][last("concat")]["inputs"];
    parts.as_array_mut().unwrap().reverse();
    for (name, altered) in [("moved slice", moved), ("swapped concatenation", swapped)] {
        let altered = load_circuit(altered.to_string().as_bytes()).unwrap();
        refused_in(
            format_args!("{name}"),
            honest.preimage.check(altered.as_ir()),
            "Communications commitment mismatch",
        );
    }
}

#[test]
#[ignore = "requires fresh SignatureChecks artifacts in NOCTIUM_SIGNATURE_CHECKS_DIR"]
fn fresh_signature_helpers_bind_known_vectors_and_key_preconditions() -> anyhow::Result<()> {
    let dir = PathBuf::from(std::env::var("NOCTIUM_SIGNATURE_CHECKS_DIR")?);
    let plan: Plan = serde_json::from_reader(fs::File::open(
        dir.join("SignatureChecks.verify.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(dir.join("SignatureChecks.verify.zkir"))?)?;
    check_signature_vectors(&plan, &circuit);
    Ok(())
}

fn check_signature_vectors(plan: &Plan, circuit: &CheckedCircuit) {
    let initial = create_state(plan, &BTreeMap::new()).unwrap();
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let supplied = inputs();
    let mut execution = prepare(plan, &supplied, &initial, params, address).unwrap();
    assert_eq!(
        check(&execution, circuit).unwrap(),
        execution.activity_schedule
    );
    assert_eq!(execution.returns_json(), returns(true, true, true));
    assert_eq!(execution.preimage.private_transcript.len(), 105);
    let original = execution.preimage.private_transcript[0];
    execution.preimage.private_transcript[0] = original + Fr::from(1u64);
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );

    // One signature has one response. The evaluator and the constraints refuse response + k * order.
    let execution = prepare(plan, &supplied, &initial, params, address).unwrap();
    let (_, _, response) = jubjub_signature();
    let transcript = &execution.preimage.private_transcript;
    let position = transcript
        .iter()
        .position(|value| *value == response)
        .unwrap();
    let encodings = unreduced_encodings(&supplied["jResponse"]);
    assert!(!encodings.is_empty());
    for encoding in encodings {
        let mut unreduced = supplied.clone();
        unreduced.insert("jResponse".into(), jubjub_scalar(encoding.to_str_radix(10)));
        exact::refused(
            prepare(plan, &unreduced, &initial, params, address),
            "invalid input 'jResponse': Jubjub scalar out of range",
        );
        let mut altered = execution.preimage.clone();
        altered.private_transcript[position] =
            noctium_runtime::canonical_field(&encoding.to_str_radix(10)).unwrap();
        refusal::refused_in(
            format_args!("response {encoding}"),
            altered.check(circuit.as_ir()),
            "Equality constraint failed: Native(",
        );
    }

    let mut high_low_s = supplied.clone();
    high_low_s.insert(
        "kS".into(),
        foreign("Secp256k1Scalar", alternate_scalar(K1_S, K1_ORDER)),
    );
    high_low_s.insert(
        "pS".into(),
        foreign("Secp256r1Scalar", alternate_scalar(P256_S, P256_ORDER)),
    );
    let high_low_s = prepare(plan, &high_low_s, &initial, params, address).unwrap();
    check(&high_low_s, circuit).unwrap();
    assert_eq!(high_low_s.returns_json(), returns(true, true, true));

    let (announcement, response) = jubjub_identity_announcement_signature();
    let mut identity_announcement = supplied.clone();
    identity_announcement.insert("jAnnouncement".into(), jubjub_point(announcement));
    identity_announcement.insert("jResponse".into(), jubjub_scalar(field_decimal(response)));
    let identity_announcement =
        prepare(plan, &identity_announcement, &initial, params, address).unwrap();
    check(&identity_announcement, circuit).unwrap();
    assert_eq!(
        identity_announcement.returns_json(),
        returns(true, true, true)
    );

    let mut changed = supplied.clone();
    changed.get_mut("kDigest").unwrap()["values"][0] = json!(5);
    changed.get_mut("pDigest").unwrap()["values"][0] = json!(5);
    changed.insert("jMessage0".into(), json!(field_decimal(Fr::from(12u64))));
    let changed = prepare(plan, &changed, &initial, params, address).unwrap();
    check(&changed, circuit).unwrap();
    assert_eq!(changed.returns_json(), returns(false, false, false));

    let rejects = |name: &str, invalid: &BTreeMap<String, Json>| {
        exact::refused_in(
            name,
            prepare(plan, invalid, &initial, params, address),
            "helper assertion failed",
        );
    };
    let mut zero_k_r = supplied.clone();
    zero_k_r.insert("kR".into(), foreign("Secp256k1Scalar", vec![0; 32]));
    let zero_k_r = prepare(plan, &zero_k_r, &initial, params, address).unwrap();
    check(&zero_k_r, circuit).unwrap();
    assert_eq!(zero_k_r.returns_json(), returns(false, true, true));
    let mut zero_p_r = supplied.clone();
    zero_p_r.insert("pR".into(), foreign("Secp256r1Scalar", vec![0; 32]));
    let zero_p_r = prepare(plan, &zero_p_r, &initial, params, address).unwrap();
    check(&zero_p_r, circuit).unwrap();
    assert_eq!(zero_p_r.returns_json(), returns(true, false, true));
    // Compact 0.38.0 aborts for a zero `s` and for an identity sum. Its main branch returns false
    // since commit 684e9b0, so that a contract reaches its own branch for an invalid signature.
    for (name, curve, refused) in [
        ("k", "Secp256k1", returns(false, true, true)),
        ("p", "Secp256r1", returns(true, false, true)),
    ] {
        let edge = ecdsa_edge(curve);
        let accepted = returns(true, true, true);
        for (case, digest, s, expected) in [
            ("s = 1", &edge.valid_digest, &edge.one, &accepted),
            ("zero s", &edge.valid_digest, &edge.zero, &refused),
            ("identity sum", &edge.identity_digest, &edge.one, &refused),
        ] {
            let mut changed = supplied.clone();
            changed.insert(format!("{name}Digest"), digest.clone());
            changed.insert(format!("{name}R"), edge.r.clone());
            changed.insert(format!("{name}S"), s.clone());
            changed.insert(format!("{name}Key"), edge.key.clone());
            let execution = prepare(plan, &changed, &initial, params, address).unwrap();
            check(&execution, circuit).unwrap();
            assert_eq!(&execution.returns_json(), expected, "{curve} {case}");
        }
    }
    let mut identity_k = supplied.clone();
    identity_k.insert("kKey".into(), foreign("Secp256k1Point", vec![0; 33]));
    rejects("identity secp256k1 key", &identity_k);
    let mut identity_p = supplied.clone();
    identity_p.insert("pKey".into(), foreign("Secp256r1Point", vec![0; 33]));
    rejects("identity secp256r1 key", &identity_p);
    let mut identity_key = supplied.clone();
    identity_key.insert("jKey".into(), jubjub_point(EmbeddedGroupAffine::identity()));
    rejects("identity Jubjub key", &identity_key);
    let mut identity_ed = supplied.clone();
    identity_ed.insert(
        "edKey".into(),
        foreign("Curve25519Point", [vec![1], vec![0; 31]].concat()),
    );
    rejects("identity Ed25519 key", &identity_ed);
    let mut identity_eth = supplied.clone();
    identity_eth.insert("ethKey".into(), foreign("Secp256k1Point", vec![0; 33]));
    rejects("identity Ethereum key", &identity_eth);
}

#[test]
#[ignore = "requires pinned Compact results in NOCTIUM_ETHEREUM_ADDRESS_COMPACT_RESULTS"]
fn ordinary_ethereum_address_matches_pinned_compact_and_checks_typed_boundary() -> anyhow::Result<()>
{
    let compact_path = std::env::var_os("NOCTIUM_ETHEREUM_ADDRESS_COMPACT_RESULTS")
        .expect("NOCTIUM_ETHEREUM_ADDRESS_COMPACT_RESULTS must point to Compact vectors");
    let oracle: Json = serde_json::from_slice(&fs::read(compact_path)?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    let cases = oracle["cases"].as_array().expect("Compact case array");
    assert_eq!(cases.len(), 3);
    assert!(oracle["identityRejected"].as_bool().unwrap());
    let case_ids = ["generator", "double-generator", "negative-double-generator"];

    let plan: Plan = serde_json::from_str(PLAN)?;
    assert_eq!(
        plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    let circuit = load_circuit(CIRCUIT)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let contract = coin_structure::contract::ContractAddress::default();

    for (case, id) in cases.iter().zip(case_ids) {
        assert_eq!(case["id"], id);
        let point = &case["point"];
        assert_eq!(point["kind"], "foreign", "{}", case["id"]);
        assert_eq!(point["type"], "Secp256k1Point", "{}", case["id"]);
        let encoded = point["bytes"].as_array().expect("typed SEC1 bytes");
        assert_eq!(encoded.len(), 33, "{}", case["id"]);
        assert!(matches!(encoded[0].as_u64(), Some(2 | 3)), "{}", case["id"]);
        assert_eq!(
            case["preimage"].as_array().unwrap().len(),
            64,
            "{}",
            case["id"]
        );
        assert_eq!(case["expected"]["kind"], "bytes", "{}", case["id"]);
        assert_eq!(
            case["expected"]["values"].as_array().unwrap().len(),
            20,
            "{}",
            case["id"]
        );

        let mut supplied = inputs();
        supplied.insert("ethKey".into(), point.clone());
        let execution = prepare(&plan, &supplied, &initial, params, contract)?;
        assert_eq!(
            check(&execution, &circuit)?,
            execution.activity_schedule,
            "{}",
            case["id"]
        );
        let mut expected = returns(true, true, true);
        expected.insert("ethereumAddress".into(), case["expected"].clone());
        assert_eq!(execution.returns_json(), expected, "{}", case["id"]);
    }

    let mut identity = inputs();
    identity.insert("ethKey".into(), foreign("Secp256k1Point", vec![0; 33]));
    refused(
        prepare(&plan, &identity, &initial, params, contract),
        "helper assertion failed",
    );

    let mut malformed = inputs();
    let mut encoded =
        hex::decode("0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")?;
    encoded[0] = 4;
    malformed.insert("ethKey".into(), foreign("Secp256k1Point", encoded));
    refused(
        prepare(&plan, &malformed, &initial, params, contract),
        "invalid input 'ethKey': Invalid Secp256k1Point encoding",
    );
    Ok(())
}
