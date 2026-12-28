#[path = "common/input.rs"]
mod input;
#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use input::input_path;
use noctium_runtime::{
    Expr, Plan, check, create_state, field_decimal, field_value, load_circuit, prepare,
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs};
use transient_crypto::{
    curve::{EmbeddedFr, EmbeddedGroupAffine, Fr},
    fab::AlignedValueExt,
};

fn inputs(secret: [u8; 32], scalar: &str) -> BTreeMap<String, Json> {
    BTreeMap::from([
        (
            "secret".into(),
            json!({"kind":"bytes", "values":secret.as_slice()}),
        ),
        (
            "scalar".into(),
            json!({"kind":"jubjubScalar", "value":scalar}),
        ),
        ("enabled".into(), json!(true)),
    ])
}

#[test]
fn opaque_getter_returns_match_sha_curve_and_full_width_commitments() {
    let plan = include_bytes!(
        "fixtures/native-opaque-returns/321/NativeOpaqueReturns.compute.impact.json"
    );
    let circuit =
        include_bytes!("fixtures/native-opaque-returns/321/NativeOpaqueReturns.compute.zkir");
    check_getter_returns(plan, circuit, None);
}

#[test]
#[ignore = "needs fresh NativeOpaqueReturns output and the output of tests/compact/mixed-opaque-returns.mjs"]
fn opaque_getter_returns_match_fresh_compact_output() {
    let directory = input_path(
        "NOCTIUM_NATIVE_OPAQUE_RETURNS_DIR",
        "the ledger output of tests/NativeOpaqueReturns.lean",
    );
    let compact = input_path(
        "NOCTIUM_NATIVE_OPAQUE_RETURNS_COMPACT",
        "the output of tests/compact/mixed-opaque-returns.mjs",
    );
    let read = |name: &str| fs::read(directory.join(name)).unwrap();
    let oracle: Json = serde_json::from_slice(&fs::read(compact).unwrap()).unwrap();
    assert_eq!(oracle["fixture"], "MixedOpaqueReturns.compute");
    assert!(
        oracle["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(
        oracle["outputOrder"],
        json!(["Bytes32", "JubjubScalar", "JubjubPoint", "Field"])
    );
    assert_eq!(oracle["cases"].as_array().unwrap().len(), 2);
    check_getter_returns(
        &read("NativeOpaqueReturns.compute.impact.json"),
        &read("NativeOpaqueReturns.compute.zkir"),
        Some(&oracle),
    );
}

fn check_getter_returns(plan: &[u8], circuit: &[u8], compact: Option<&Json>) {
    let plan: Plan = serde_json::from_slice(plan).unwrap();
    let circuit = load_circuit(circuit).unwrap();
    let state = create_state(&plan, &BTreeMap::from([("marker".into(), json!("0"))])).unwrap();
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let mut last_secret = [0u8; 32];
    let mut last_digest = [0u8; 32];
    let maximum = "6554484396890773809930967563523245729705921265872317281365359162392183254198";
    for (case_index, (secret, scalar_text, scalar)) in [
        ([0u8; 32], "7", EmbeddedFr::from(7u64)),
        ([9u8; 32], maximum, -EmbeddedFr::from(1u64)),
    ]
    .into_iter()
    .enumerate()
    {
        let execution =
            prepare(&plan, &inputs(secret, scalar_text), &state, params, address).unwrap();
        check(&execution, &circuit).unwrap();
        let digest: [u8; 32] = Sha256::digest(secret).into();
        let point = EmbeddedGroupAffine::generator() * scalar;
        let x = point.x().unwrap();
        let y = point.y().unwrap();
        let actual = execution.returns_json();
        assert_eq!(
            actual,
            BTreeMap::from([
                (
                    "digest".into(),
                    json!({"kind":"bytes","values":digest.as_slice()})
                ),
                (
                    "scalarValue".into(),
                    json!({"kind":"jubjubScalar","value":scalar_text})
                ),
                (
                    "pointValue".into(),
                    json!({"kind":"jubjubPoint","x":field_decimal(x),"y":field_decimal(y)})
                ),
                ("markerValue".into(), json!("7")),
            ])
        );
        if let Some(oracle) = compact {
            let case = &oracle["cases"][case_index];
            assert_eq!(case["secret"], json!(secret));
            assert_eq!(case["scalar"], scalar_text);
            assert_eq!(case["digest"], json!(digest));
            assert_eq!(case["point"]["x"], field_decimal(x));
            assert_eq!(case["point"]["y"], field_decimal(y));
            assert_eq!(case["marker"], "7");
            assert_eq!(actual["digest"]["values"], case["digest"]);
            assert_eq!(actual["scalarValue"]["value"], case["scalar"]);
            assert_eq!(actual["pointValue"]["x"], case["point"]["x"]);
            assert_eq!(actual["pointValue"]["y"], case["point"]["y"]);
            assert_eq!(actual["markerValue"], case["marker"]);
        }
        let mut fields = Vec::new();
        AlignedValue::from(digest).value_only_field_repr(&mut fields);
        fields.extend([
            noctium_runtime::canonical_field(scalar_text).unwrap(),
            x,
            y,
            Fr::from(7u64),
        ]);
        assert_eq!(fields.len(), 6);
        let exact_fields = match case_index {
            0 => [
                "37",
                "73096749128902868514139628699825908059138759393165817866082543087809882214",
                "7",
                "47805549206756120863994733988949966563868680443409072344285414365387721651928",
                "10883866336127360287053583923937114185802477515052223349661086820822299756070",
                "7",
            ],
            1 => [
                "5",
                "76173404870675842271105676354877139560744073489197597912958460777237384332",
                maximum,
                "24099593272001199611859947497116392445306570212805395906252702526560627494940",
                "39385640392217313770878525135509063452020585410343666726093009378539878503883",
                "7",
            ],
            _ => unreachable!(),
        };
        assert_eq!(
            fields
                .iter()
                .map(|field| field_decimal(*field))
                .collect::<Vec<_>>(),
            exact_fields
        );
        let fields: Vec<_> = fields.into_iter().map(field_value).collect();
        let (commitment, randomness) = execution.preimage.communications_commitment.unwrap();
        assert_eq!(
            commitment,
            onchain_runtime::communication_commitment(
                AlignedValue::concat(std::iter::empty::<&AlignedValue>()),
                AlignedValue::concat(&fields),
                randomness
            )
        );
        last_secret = secret;
        last_digest = digest;
    }
    let mut forged = plan.clone();
    // FAB places the trailing digest octet in its separate high-byte field.
    last_digest[31] ^= 1;
    forged.returns[0].expression = Expr::Bytes32Literal {
        values: last_digest.to_vec(),
    };
    let execution = prepare(
        &forged,
        &inputs(last_secret, maximum),
        &state,
        params,
        address,
    )
    .unwrap();
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    refused(
        check(&execution, &circuit),
        "native circuit assertion or preimage check failed",
    );
}
