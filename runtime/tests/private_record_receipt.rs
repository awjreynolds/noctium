//! Reconcile a bundle built from current source with the recorded call, entirely offline.

use anyhow::Result;
use noctium_runtime::{
    Db, Plan,
    artifacts::{self, Role, VerifiedBundle, digest},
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

/// Verify a fresh bundle and compare it with the recorded one. The manifest also names the
/// compiler revision, so another checkout changes its digest. The artifacts must stay identical.
fn recorded_bundle(name: &str, recorded: &Json) -> Result<VerifiedBundle> {
    let bundle = artifacts::verify(
        &PathBuf::from(env::var(format!("NOCTIUM_PRIVATE_RECORD_{name}_BUNDLE"))?),
        Some(&env::var(format!(
            "NOCTIUM_PRIVATE_RECORD_{name}_MANIFEST_SHA256"
        ))?),
    )?;
    assert_eq!(
        bundle.manifest().zkir_revision,
        recorded["nativeZkirRevision"]
    );
    let plan: Json = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    let part = |key: &str| plan[key].as_str().unwrap();
    assert_eq!(
        format!("{}.{}", part("contractName"), part("entrypoint")),
        recorded["entrypoint"].as_str().unwrap(),
        "{name} entrypoint"
    );
    for (role, field) in [
        (Role::Circuit, "circuitSha256"),
        (Role::Plan, "impactPlanSha256"),
        (Role::VerifierKey, "verifierKeySha256"),
        (Role::Profile, "profileSha256"),
    ] {
        assert_eq!(
            digest(bundle.file(role)?),
            recorded[field],
            "{name} {field}"
        );
    }
    Ok(bundle)
}

fn operation(bundle: &VerifiedBundle) -> Result<(EntryPointBuf, ContractOperation)> {
    let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    let mut bytes = bundle.file(Role::VerifierKey)?;
    let verifier: VerifierKey = tagged_deserialize(&mut bytes)?;
    assert!(bytes.is_empty());
    Ok((
        EntryPointBuf(plan.entrypoint.into_bytes()),
        ContractOperation::new(Some(verifier), None),
    ))
}

#[test]
#[ignore = "requires emitted PrivateStateMixed, its two bundles and K12 parameters"]
fn accepted_record_call_matches_current_circuit_and_synthetic_state() -> Result<()> {
    let receipt: Json = serde_json::from_str(include_str!(
        "../../docs/development/private-record-stage-localnet-receipt.json"
    ))?;
    let bundle = recorded_bundle("STAGE", &receipt["artifacts"]["advance"])?;
    let conditional = recorded_bundle("CONDITIONAL", &receipt["artifacts"]["conditional"])?;
    assert_eq!(
        receipt["artifacts"]["advance"]["entrypoint"],
        receipt["entrypoint"]
    );
    let dir = PathBuf::from(env::var("NOCTIUM_MIXED_PRIVATE_STATE_ARTIFACTS")?);
    let stem = receipt["entrypoint"].as_str().unwrap();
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

    // Both snapshots include the same two installed verifiers. Compare canonical
    // ledger serialization, including the default authority and balances.
    let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    let operations = [operation(&bundle)?, operation(&conditional)?];
    for (name, count) in [("deployment", "1"), ("acceptedCall", "2")] {
        let mut state = ContractState::<Db> {
            data: create_state(&plan, &BTreeMap::from([("count".into(), json!(count))]))?,
            ..Default::default()
        };
        for (entrypoint, operation) in operations.clone() {
            state.operations = state.operations.insert(entrypoint, operation);
        }
        let mut bytes = Vec::new();
        tagged_serialize(&state, &mut bytes)?;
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
