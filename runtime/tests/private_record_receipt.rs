//! Reconcile fresh source outputs with the retained accepted call, entirely offline.
#![cfg(feature = "zkir-321")]

use anyhow::Result;
use noctium_runtime::{
    Db, Plan,
    artifacts::{self, Role, digest},
    create_state, field_decimal,
    proof::TrustedParameters,
    zkir::IrSource,
};
use onchain_runtime::state::{ContractOperation, ContractState, EntryPointBuf};
use serde_json::{Value as Json, json};
use serialize::{tagged_deserialize, tagged_serialize};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::{
    curve::{EmbeddedFr, EmbeddedGroupAffine},
    proofs::{VerifierKey, Zkir},
};

#[test]
#[ignore = "requires emitted PrivateStateMixed, the retained public bundle and K12 parameters"]
fn accepted_record_call_matches_current_circuit_and_synthetic_state() -> Result<()> {
    let receipt: Json = serde_json::from_str(include_str!(
        "../../docs/development/private-record-stage-localnet-receipt.json"
    ))?;
    let bundle = artifacts::verify(
        &PathBuf::from(env::var("NOCTIUM_PRIVATE_RECORD_STAGE_BUNDLE")?),
        Some(receipt["manifestSha256"].as_str().unwrap()),
    )?;
    assert_eq!(
        bundle.manifest().compiler.source_revision,
        receipt["compilerRevision"]
    );
    assert_eq!(
        bundle.manifest().zkir_revision,
        receipt["nativeZkirRevision"]
    );
    let dir = PathBuf::from(env::var("NOCTIUM_MIXED_PRIVATE_STATE_ARTIFACTS")?);
    let stem = receipt["entrypoint"].as_str().unwrap();
    // The source gained a second entry. Only the selected entry's artifacts
    // are expected to remain identical to those in the earlier manifest.
    for (role, suffix) in [
        (Role::Circuit, "zkir"),
        (Role::Plan, "impact.json"),
        (Role::WitnessBinding, "witness.json"),
        (Role::WitnessControl, "witness.control.json"),
    ] {
        assert_eq!(
            fs::read(dir.join(format!("{stem}.{suffix}")))?,
            bundle.file(role)?,
            "{suffix}"
        );
    }
    let relation = bundle.file(Role::Circuit)?;
    assert_eq!(digest(relation), receipt["circuitSha256"]);
    let circuit = IrSource::load(relation)?;
    let parameters = TrustedParameters::from_bytes(
        &fs::read(env::var("NOCTIUM_PRIVATE_RECORD_PARAMETERS")?)?,
        circuit.k(),
        receipt["parametersSha256"].as_str().unwrap(),
    )?;
    assert_eq!(parameters.k(), 12);

    // Both snapshots include the same installed verifier. Compare canonical
    // ledger serialization, including the default authority and balances.
    let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    let mut verifier_bytes = bundle.file(Role::VerifierKey)?;
    let verifier: VerifierKey = tagged_deserialize(&mut verifier_bytes)?;
    assert!(verifier_bytes.is_empty());
    let operation = ContractOperation::new(Some(verifier), None);
    for (name, count) in [("deployment", "1"), ("acceptedCall", "2")] {
        let mut state = ContractState::<Db> {
            data: create_state(&plan, &BTreeMap::from([("count".into(), json!(count))]))?,
            ..Default::default()
        };
        state.operations = state.operations.insert(
            EntryPointBuf(plan.entrypoint.as_bytes().to_vec()),
            operation.clone(),
        );
        let mut bytes = Vec::new();
        tagged_serialize(&state, &mut bytes)?;
        assert_eq!(bytes.len(), 1724);
        assert_eq!(receipt[name]["contractStateBytes"], bytes.len());
        assert_eq!(
            receipt[name]["contractStateSha256"],
            digest(&bytes),
            "{name}"
        );
    }

    // Reconstruct exactly the six synthetic fixture slots, never the user's host store.
    let control: Json = serde_json::from_slice(bundle.file(Role::WitnessControl)?)?;
    let types: BTreeMap<_, _> = control["witnesses"]
        .as_array()
        .unwrap()
        .iter()
        .map(|witness| {
            let key = witness["privateKey"]
                .as_str()
                .unwrap()
                .strip_prefix("noctium/PrivateStateMixed.Wallet/")
                .unwrap();
            (key, &witness["resultType"])
        })
        .collect();
    assert_eq!(types.len(), 6);
    let mut state: BTreeMap<_, _> = types.keys().map(|name| (*name, Json::Null)).collect();
    assert_eq!(
        digest(&serde_json::to_vec(&state)?),
        receipt["initialPrivateSha256"]
    );
    state.insert("amount", json!({"type":types["amount"],"value":"19"}));
    let initialized = digest(&serde_json::to_vec(&state)?);
    assert_eq!(initialized, receipt["initializedPrivateSha256"]);
    assert_eq!(initialized, receipt["cancelledPrivateSha256"]);

    let point = EmbeddedGroupAffine::generator() * EmbeddedFr::from(11u64);
    let values = [
        ("saved", json!("2")),
        ("enabled", json!(false)),
        ("amount", json!("42")),
        ("secret", json!({"kind":"jubjubScalar","value":"11"})),
        (
            "recipient",
            json!({"kind":"jubjubPoint","x":field_decimal(point.x().unwrap()),"y":field_decimal(point.y().unwrap())}),
        ),
        (
            "receipt",
            json!({"kind":"struct","id":"MeterReceipt","fields":[
                {"name":"amount","value":{"kind":"uint","maximum":"255","value":"3"}},
                {"name":"okay","value":{"kind":"bool","value":false}}
            ]}),
        ),
    ];
    for (name, value) in values {
        state.insert(name, json!({"type":types[name],"value":value}));
    }
    assert_eq!(
        digest(&serde_json::to_vec(&state)?),
        receipt["finalPrivateSha256"]
    );
    let accepted = &receipt["acceptedCall"];
    assert_eq!(accepted["height"], "55361");
    assert_eq!(accepted["finalizedHeight"], accepted["height"]);
    assert_eq!(accepted["blockHash"], accepted["finalizedHash"]);
    assert_eq!(
        accepted["contractAddress"],
        receipt["deployment"]["contractAddress"]
    );
    assert_eq!(accepted["contractStateSha256"], receipt["finalStateSha256"]);
    assert_eq!(receipt["repeatedCasReceiptIdempotent"], true);
    Ok(())
}
