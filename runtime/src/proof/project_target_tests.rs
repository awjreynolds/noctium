use super::*;
use crate::{bundles::Fixture, client::tests::prepared_deployment_fixture};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::json;

const TTL: u64 = 2_000_000_000;
const REVISION: &str = "Invalid revision. Rebuild the project and check the deployment record.";
const OPERATIONS: &str =
    "Operations changed outside this revision. Check the address and restore the recorded session.";

fn bundles(conditions: usize) -> ContractBundleSet {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", conditions)]);
    ContractBundleSet::new(vec![fixture.verified("call")]).unwrap()
}

fn deployed(target: &WitnessContractTarget) -> SubmissionAttempt {
    let intent = target.inner.deployment.intent();
    let Some(ContractAction::Deploy(deployment)) = intent.actions.iter_deref().next() else {
        panic!("no deployment")
    };
    prepared_deployment_fixture((**deployment).clone()).0
}

#[test]
fn a_saved_deployment_restores_its_authority_and_refuses_another_bundle() {
    let mut rng = StdRng::seed_from_u64(225);
    let state = br#"{"state":{}}"#;
    let owner = ContractMaintenanceAuthority {
        committee: vec![ContractMaintenanceVerifyingKey::Schnorr(
            base_crypto::schnorr::SigningKey::sample(&mut rng).verifying_key(),
        )],
        threshold: 1,
        counter: 0,
    };
    let target = WitnessContractTarget::from_state_config(bundles(1), state, TTL, &mut rng)
        .and_then(|target| target.with_authority(owner.clone(), TTL, &mut rng))
        .unwrap();
    let attempt = deployed(&target);
    let original = target.inner.bundles.identity();
    let wrong_pin = WitnessContractTarget::project_revision(
        bundles(1),
        &"f".repeat(64),
        &attempt,
        &attempt,
        owner.clone(),
        TTL,
        &mut rng,
    );
    assert_eq!(wrong_pin.err(), Some(REVISION));
    let saved = WitnessContractTarget::project_revision(
        bundles(1),
        original,
        &attempt,
        &attempt,
        owner.clone(),
        TTL,
        &mut rng,
    )
    .unwrap();
    assert_eq!(saved.contract_address(), target.contract_address());
    assert_eq!(saved.inner.ready_state, target.inner.ready_state);
    assert_eq!(saved.inner.ready_state.maintenance_authority, owner);
    assert_eq!(
        saved.inner.deployment_identity,
        target.inner.deployment_identity
    );
    let fixture = Fixture::new();
    let mut plan = fixture.json("entry.impact.json");
    plan["state"] = json!([{"name":"extra","kind":{"cell":"Native"}}]);
    std::fs::write(fixture.path("entry.impact.json"), plan.to_string()).unwrap();
    fixture.assemble_with_conditions(&[("call", 1)]);
    let extra = ContractBundleSet::new(vec![fixture.verified("call")]).unwrap();
    let extra_pin = extra.identity().to_owned();
    let wrong_root = WitnessContractTarget::project_revision(
        extra,
        &extra_pin,
        &attempt,
        &attempt,
        owner.clone(),
        TTL,
        &mut rng,
    );
    assert_eq!(wrong_root.err(), Some(REVISION));
    let fixture = Fixture::new();
    let mut plan = fixture.json("entry.impact.json");
    plan["state"] = json!([{"name":"bytes","kind":{"cell":"OpaqueBytes"}}]);
    plan["opaqueBytesCodec"] = json!("suffix-01-v1");
    std::fs::write(fixture.path("entry.impact.json"), plan.to_string()).unwrap();
    fixture.assemble_with_conditions(&[("call", 1)]);
    let plan: Plan = serde_json::from_value(plan).unwrap();
    let data = crate::create_state(
        &plan,
        &BTreeMap::from([(
            "bytes".to_string(),
            json!({"kind":"opaqueBytes","values":[1,2]}),
        )]),
    )
    .unwrap();
    for damaged in [None, Some(0), Some(1)] {
        let mut slots = crate::root_layout::split_root(data.get_ref(), 2).unwrap();
        if let Some(index) = damaged {
            slots[index] = onchain_runtime::state::StateValue::Null;
        }
        let mut deployment = saved_deployment(&attempt).unwrap();
        deployment.initial_state.data =
            onchain_runtime::state::ChargedState::new(crate::root_layout::join_root(slots));
        let saved = prepared_deployment_fixture(deployment).0;
        let bytes = ContractBundleSet::new(vec![fixture.verified("call")]).unwrap();
        let pin = bytes.identity().to_owned();
        let restored = WitnessContractTarget::project_revision(
            bytes,
            &pin,
            &saved,
            &saved,
            owner.clone(),
            TTL,
            &mut rng,
        );
        assert_eq!(restored.err(), damaged.map(|_| REVISION));
    }
    let different = bundles(2);
    let different_pin = different.identity().to_owned();
    let other = WitnessContractTarget::project_revision(
        different,
        &different_pin,
        &attempt,
        &attempt,
        owner.clone(),
        TTL,
        &mut rng,
    );
    assert_eq!(other.err(), Some(OPERATIONS));
    let expired = WitnessContractTarget::project_revision(
        bundles(1),
        original,
        &attempt,
        &attempt,
        owner.clone(),
        0,
        &mut rng,
    );
    assert_eq!(expired.err(), Some(REVISION));
}

#[test]
fn ledger_assertions_get_their_messages_only_when_the_counts_agree() {
    let check = json!({"tag": "bool", "value": true});
    let plan = json!({
        "schemaVersion": 2, "entrypoint": "call", "operations": [], "reads": [], "state": [],
        "guards": [check, check],
        "circuit": {"inputs": [], "outputs": [], "sharedBindings": [], "constraints": [check]}
    });
    let named = |count: usize| {
        let messages: Vec<_> = (0..count)
            .map(|line| {
                json!({"message": format!("message {line}"),
                    "span": {"file": "Contract.lean", "line": line, "column": 1}})
            })
            .collect();
        let record = serde_json::from_value(json!({
            "nativePlanSha256": "", "nativeCircuitSha256": "",
            "stateLayout": crate::state_layout::supported_json(), "assertionDiagnostics": messages
        }))
        .unwrap();
        let source = plan.to_string().into_bytes();
        let mut plan: Plan = serde_json::from_slice(&source).unwrap();
        name_ledger_assertions(&mut plan, &source, &record).unwrap();
        let named = plan.circuit.diagnostics.into_iter();
        named.map(|(_, row)| row.message).collect::<Vec<_>>()
    };
    assert_eq!(named(2), ["message 0", "message 1"]);
    assert!(named(1).is_empty());
    assert!(named(3).is_empty());
}
