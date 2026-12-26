#[path = "common/curve_returns.rs"]
mod curve_returns;
#[path = "common/refusal.rs"]
mod refusal;

use futures::executor::block_on;
use noctium_runtime::{
    Plan, check, create_state, prepare, proof::TrustedParameters, zkir::IrSource,
};
use num_bigint::BigUint;
use rand::rngs::OsRng;
use refusal::refused_in;
use serde_json::Value as Json;
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, Zkir},
};

const OFFICIAL_GROUP_SRS: [(u8, &str); 4] = [
    (
        11,
        "9901589d7956ff58be0d85569b2f455b77b58c3758026ffb5bbe4807000b96d1",
    ),
    (
        15,
        "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de",
    ),
    (
        16,
        "09c877216d6589b370263e18af40a030a901b41a7a7c37ef58c9901db41f05c6",
    ),
    (
        17,
        "4a9ef6c7c0619aab74eede44b13e753e3ba54508a02dd3b7106a949aabb73b74",
    ),
];

fn artifact_directory() -> PathBuf {
    PathBuf::from(
        env::var_os("NOCTIUM_CURVE_GROUP_PARITY_DIR")
            .expect("NOCTIUM_CURVE_GROUP_PARITY_DIR must point to fresh Lean outputs"),
    )
}

fn compact_results() -> PathBuf {
    PathBuf::from(
        env::var_os("NOCTIUM_CURVE_GROUP_PARITY_COMPACT_RESULTS").expect(
            "NOCTIUM_CURVE_GROUP_PARITY_COMPACT_RESULTS must point to pinned Compact output",
        ),
    )
}

fn proof_parameters_directory() -> PathBuf {
    PathBuf::from(
        env::var_os("NOCTIUM_CURVE_GROUP_PARITY_SRS_DIR")
            .expect("NOCTIUM_CURVE_GROUP_PARITY_SRS_DIR must point to pinned native SRS files"),
    )
}

fn inputs(values: &Json) -> BTreeMap<String, Json> {
    values
        .as_object()
        .expect("Compact case inputs must be an object")
        .iter()
        .map(|(name, value)| (name.clone(), value.clone()))
        .collect()
}

fn returns(values: &Json) -> BTreeMap<String, Json> {
    values
        .as_object()
        .expect("Compact expected outputs must be an object")
        .iter()
        .map(|(name, value)| (name.clone(), value.clone()))
        .collect()
}

#[test]
#[ignore = "requires fresh CurveGroupParity artifacts and pinned Compact results"]
fn native_curve_group_overloads_match_pinned_compact() -> anyhow::Result<()> {
    let directory = artifact_directory();
    let oracle: Json = serde_json::from_slice(&fs::read(compact_results())?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    let cases = oracle["cases"].as_array().expect("Compact cases array");
    assert_eq!(cases.len(), 72);

    for case in cases {
        let entry = case["entry"].as_str().expect("entry name");
        let stem = format!("CurveGroupParity.{entry}");
        let plan: Plan =
            serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
        let relation =
            IrSource::load(fs::read(directory.join(format!("{stem}.zkir")))?.as_slice())?;
        let initial = create_state(&plan, &BTreeMap::new())?;
        let execution = prepare(
            &plan,
            &inputs(&case["inputs"]),
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        assert_eq!(
            check(&execution, &relation)?,
            execution.activity_schedule,
            "{}",
            case["id"]
        );
        assert_eq!(
            execution.returns_json(),
            returns(&case["expected"]),
            "{}",
            case["id"]
        );
    }
    Ok(())
}

const GROUP_ORDERS: [(&str, &str); 4] = [
    (
        "jubjubGroup",
        "6554484396890773809930967563523245729705921265872317281365359162392183254199",
    ),
    (
        "secp256k1Group",
        "115792089237316195423570985008687907852837564279074904382605163141518161494337",
    ),
    (
        "secp256r1Group",
        "115792089210356248762697446949407573529996955224135760342422259061068512044369",
    ),
    (
        "curve25519Group",
        "7237005577332262213973186563042994240857116359379907606001950938285454250989",
    ),
];

// Independent affine multiples from the standard generators. For the two SEC1
// curves use slope (3*x*x+a)/(2*y). For the Edwards curves double with
// (2*x*y/(1+d*x*x*y*y), (x*x+y*y)/(1-d*x*x*y*y)). Negation changes one sign.
fn group_points(entry: &str) -> [Json; 7] {
    use serde_json::json;
    if entry == "jubjubGroup" {
        let point = |x: &str, y: &str| json!({"kind":"jubjubPoint","x":x,"y":y});
        let y = "39385640392217313770878525135509063452020585410343666726093009378539878503883";
        return [
            point("0", "1"),
            point(
                "28336281903124990867587793011069573392383982287722241916350956173377953689573",
                y,
            ),
            point(
                "28470720865600895264575250048565445848783776096727055802752773414594395577565",
                "22436823168302830732060329876357833227584559018655015131868680653136578255473",
            ),
            point(
                "8976934280167817951893283006885971257354735267084857365287645009060806900685",
                "32390198301931076333580527807646215534390721674374179703346145430428257692101",
            ),
            point(
                "52314913592789878805517974153014629220250507019089108027564561641173449264214",
                "316401541904675051751671509748590036265704531513998184420066319217098126774",
            ),
            point(
                "24099593272001199611859947497116392445306570212805395906252702526560627494940",
                y,
            ),
            point(
                "23965154309525295214872490459620519988906776403800582019850885285344185606948",
                "22436823168302830732060329876357833227584559018655015131868680653136578255473",
            ),
        ];
    }
    let (family, g, double, triple, four) = match entry {
        "secp256k1Group" => (
            "Secp256k1Point",
            "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798",
            "02c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5",
            "02f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9",
            "02e493dbf1c10d80f3581e4904930b1404cc6c13900ee0758474fa94abe8c4cd13",
        ),
        "secp256r1Group" => (
            "Secp256r1Point",
            "036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296",
            "037cf27b188d034f7e8a52380304b51ac3c08969e277f21b35a60b48fc47669978",
            "025ecbe4d1a6330a44c8f7ef951d4bf165e6c6b721efada985fb41661bc6e7fd6c",
            "02e2534a3532d08fbba02dde659ee62bd0031fe2db785596ef509302446b030852",
        ),
        "curve25519Group" => (
            "Curve25519Point",
            "5866666666666666666666666666666666666666666666666666666666666666",
            "c9a3f86aae465f0e56513864510f3997561fa2c9e85ea21dc2292309f3cd6022",
            "d4b4f5784868c3020403246717ec169ff79e26608ea126a1ab69ee77d1b16712",
            "2f1132ca61ab38dff00f2fea3228f24c6c71d58085b80e47e19515cb27e8d047",
        ),
        _ => unreachable!(),
    };
    let mut inverse = hex::decode(g).unwrap();
    let mut identity = vec![0; inverse.len()];
    let mut inverse_two = hex::decode(double).unwrap();
    if family == "Curve25519Point" {
        identity[0] = 1;
        inverse[31] ^= 128;
        inverse_two[31] ^= 128;
    } else {
        inverse[0] ^= 1;
        inverse_two[0] ^= 1;
    }
    [
        identity,
        hex::decode(g).unwrap(),
        hex::decode(double).unwrap(),
        hex::decode(triple).unwrap(),
        hex::decode(four).unwrap(),
        inverse,
        inverse_two,
    ]
    .map(|bytes| json!({"kind":"foreign","type":family,"bytes":bytes}))
}

fn scalar(entry: &str, number: &BigUint) -> Json {
    if entry == "jubjubGroup" {
        return serde_json::json!({"kind":"jubjubScalar", "value":number.to_string()});
    }
    let mut bytes = number.to_bytes_le();
    bytes.resize(32, 0);
    let ty = match entry {
        "secp256k1Group" => "Secp256k1Scalar",
        "secp256r1Group" => "Secp256r1Scalar",
        "curve25519Group" => "Curve25519Scalar",
        _ => unreachable!(),
    };
    serde_json::json!({"kind":"foreign", "type":ty, "bytes":bytes})
}

fn noncanonical_scalar(entry: &str) -> &'static str {
    if entry == "jubjubGroup" {
        "Jubjub scalar out of range"
    } else {
        "foreign bytes are not canonical"
    }
}

#[test]
#[ignore = "requires fresh CurveGroupParity artifacts"]
fn curve_group_results_bind_independent_boundary_vectors() -> anyhow::Result<()> {
    for (entry, order) in GROUP_ORDERS {
        let q = BigUint::parse_bytes(order.as_bytes(), 10).unwrap();
        let [zero, g, two, three, four, inverse, inverse_two] = group_points(entry);
        let dir = artifact_directory();
        let stem = format!("CurveGroupParity.{entry}");
        let plan: Plan =
            serde_json::from_slice(&fs::read(dir.join(format!("{stem}.impact.json")))?)?;
        let relation = IrSource::load(fs::File::open(dir.join(format!("{stem}.zkir")))?)?;
        let state = create_state(&plan, &BTreeMap::new())?;
        let run = |values: &BTreeMap<String, Json>| {
            prepare(
                &plan,
                values,
                &state,
                &ledger::structure::INITIAL_PARAMETERS,
                coin_structure::contract::ContractAddress::default(),
            )
        };
        // The 3 × 4 multiplication matrix and six addition cases from
        // tests/compact/curve-group-parity.mjs, with independent expected points.
        let mut vectors = Vec::new();
        for (point, doubled, negative) in [
            (&zero, &zero, &zero),
            (&g, &two, &inverse),
            (&two, &four, &inverse_two),
        ] {
            for (n, multiple, generated) in [
                (0u8.into(), &zero, &zero),
                (1u8.into(), point, &g),
                (2u8.into(), doubled, &two),
                (&q - 1u8, negative, &inverse),
            ] {
                vectors.push((point, &zero, n, point, multiple, generated, negative));
            }
        }
        for (point, other, sum, negative) in [
            (&zero, &zero, &zero, &zero),
            (&g, &zero, &g, &inverse),
            (&zero, &g, &g, &zero),
            (&g, &g, &two, &inverse),
            (&g, &two, &three, &inverse),
            (&g, &inverse, &zero, &inverse),
        ] {
            vectors.push((point, other, 1u8.into(), sum, point, &g, negative));
        }
        assert_eq!(vectors.len(), 18);
        for (point, other, n, sum, multiple, generated, negative) in vectors {
            let supplied = BTreeMap::from([
                ("point".into(), point.clone()),
                ("other".into(), other.clone()),
                ("scalar".into(), scalar(entry, &n)),
            ]);
            let execution = run(&supplied)?;
            assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
            let returns = execution.returns_json();
            for (name, expected) in [
                ("resultAdded", sum),
                ("resultMultiplied", multiple),
                ("resultGenerated", generated),
            ] {
                assert_eq!(&returns[name], expected, "{entry} {n} {name}");
            }
            if entry == "jubjubGroup" {
                assert_eq!(&returns["resultNegated"], negative);
            }
            if point != &g || other != &g {
                continue;
            }
            if entry == "jubjubGroup" {
                curve_returns::reject_substitution(
                    &plan,
                    &supplied,
                    &state,
                    &execution,
                    &relation,
                    "resultNegated",
                    "resultGenerated",
                )?;
            }
            for (name, replacement) in [
                ("resultAdded", "resultGenerated"),
                ("resultMultiplied", "resultAdded"),
                ("resultGenerated", "resultAdded"),
            ] {
                curve_returns::reject_substitution(
                    &plan,
                    &supplied,
                    &state,
                    &execution,
                    &relation,
                    name,
                    replacement,
                )?;
            }
            let different = if entry == "secp256k1Group" {
                "secp256r1Group"
            } else {
                "secp256k1Group"
            };
            let (other_curve, other_scalar) = if entry == "jubjubGroup" {
                ("invalid JubjubPoint object", "invalid JubjubScalar object")
            } else {
                (
                    "invalid foreign value object",
                    "invalid foreign value object",
                )
            };
            for (name, value, reason) in [
                ("other", group_points(different)[1].clone(), other_curve),
                ("scalar", scalar(different, &n), other_scalar),
                ("scalar", scalar(entry, &q), noncanonical_scalar(entry)),
            ] {
                let mut invalid = supplied.clone();
                invalid.insert(name.into(), value);
                refused_in(
                    format!("{entry} {name}"),
                    run(&invalid),
                    &format!("invalid input '{name}': {reason}"),
                );
            }
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh CurveGroupParity artifacts"]
fn curve_group_inputs_reject_the_first_noncanonical_scalar() -> anyhow::Result<()> {
    let directory = artifact_directory();
    for (entry, order) in GROUP_ORDERS {
        let [zero, generator, ..] = group_points(entry);
        let order = BigUint::parse_bytes(order.as_bytes(), 10).unwrap();
        let plan: Plan = serde_json::from_slice(&fs::read(
            directory.join(format!("CurveGroupParity.{entry}.impact.json")),
        )?)?;
        let initial = create_state(&plan, &BTreeMap::new())?;
        let run = |number: &BigUint| {
            prepare(
                &plan,
                &BTreeMap::from([
                    ("point".into(), generator.clone()),
                    ("other".into(), zero.clone()),
                    ("scalar".into(), scalar(entry, number)),
                ]),
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                coin_structure::contract::ContractAddress::default(),
            )
        };
        run(&(&order - 1u8))?;
        refused_in(entry, run(&order), noncanonical_scalar(entry));
    }
    Ok(())
}

fn group_proof_binds_its_results(entry: &str) -> anyhow::Result<()> {
    let directory = artifact_directory();
    let stem = format!("CurveGroupParity.{entry}");
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let k = relation.k();
    let (_, srs_hash) = OFFICIAL_GROUP_SRS
        .into_iter()
        .find(|(supported, _)| *supported == k)
        .unwrap_or_else(|| panic!("{entry} needs k={k}, which has no pinned parameters"));
    let parameter_bytes =
        fs::read(proof_parameters_directory().join(format!("bls_midnight_2p{k}")))?;
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, k, srs_hash)?;
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;

    let [_, generator, double, triple, four, _, negated] = group_points(entry);
    let execution = prepare(
        &plan,
        &BTreeMap::from([
            ("point".into(), double.clone()),
            ("other".into(), generator),
            ("scalar".into(), scalar(entry, &2u8.into())),
        ]),
        &create_state(&plan, &BTreeMap::new())?,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    let returns = execution.returns_json();
    assert_eq!(returns["resultAdded"], triple);
    assert_eq!(returns["resultMultiplied"], four);
    assert_eq!(returns["resultGenerated"], double);
    assert_eq!(
        returns.get("resultNegated"),
        (entry == "jubjubGroup").then_some(&negated)
    );

    let (prover_key, verifier_key) = block_on(relation.keygen(&parameters))?;
    let (proof, statement, activity) =
        block_on(relation.prove(OsRng, &parameters, prover_key, &execution.preimage))?;
    assert_eq!(activity, execution.activity_schedule);
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;

    let (commitment, _) = execution
        .preimage
        .communications_commitment
        .expect("the results have a communications commitment");
    assert_eq!(statement.get(1), Some(&commitment));
    for index in 0..statement.len() {
        let mut changed = statement.clone();
        changed[index] = changed[index] + Fr::from(1u64);
        refused_in(
            format!("{entry} public value {index}"),
            verifier_key.verify(&verifier_parameters, &proof, changed.into_iter()),
            "Invalid outer proof",
        );
    }
    println!("{entry}: k={k}, public values={}", statement.len());
    Ok(())
}

#[test]
#[ignore = "requires fresh CurveGroupParity artifacts and the K11 parameters"]
fn jubjub_group_proof_binds_its_results() -> anyhow::Result<()> {
    group_proof_binds_its_results("jubjubGroup")
}

#[test]
#[ignore = "requires fresh CurveGroupParity artifacts and the K15 parameters"]
fn secp256k1_group_proof_binds_its_results() -> anyhow::Result<()> {
    group_proof_binds_its_results("secp256k1Group")
}

#[test]
#[ignore = "requires fresh CurveGroupParity artifacts and the K16 parameters"]
fn secp256r1_group_proof_binds_its_results() -> anyhow::Result<()> {
    group_proof_binds_its_results("secp256r1Group")
}

#[test]
#[ignore = "requires fresh CurveGroupParity artifacts and the K17 parameters"]
fn curve25519_group_proof_binds_its_results() -> anyhow::Result<()> {
    group_proof_binds_its_results("curve25519Group")
}
