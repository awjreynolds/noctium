use super::*;
use crate::{bundles::Fixture, client::tests::prepared_deployment_fixture};
use rand::{SeedableRng, rngs::StdRng};

const TTL: u64 = 2_000_000_000;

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
    let saved =
        WitnessContractTarget::from_saved_deployment(bundles(1), &attempt, TTL, &mut rng).unwrap();
    assert_eq!(saved.contract_address(), target.contract_address());
    assert_eq!(saved.inner.ready_state, target.inner.ready_state);
    assert_eq!(saved.inner.ready_state.maintenance_authority, owner);
    assert_eq!(
        saved.inner.deployment_identity,
        target.inner.deployment_identity
    );
    let other = WitnessContractTarget::from_saved_deployment(bundles(2), &attempt, TTL, &mut rng);
    assert_eq!(other.err(), Some(Error::BindingMismatch));
    let expired = WitnessContractTarget::from_saved_deployment(bundles(1), &attempt, 0, &mut rng);
    assert_eq!(expired.err(), Some(Error::InvalidIntent));
}
