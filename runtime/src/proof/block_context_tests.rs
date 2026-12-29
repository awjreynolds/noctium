use super::{
    Error, WitnessContractTarget,
    key_check_tests::{TTL, deployed, k9},
};
use crate::{
    artifacts::{ContractBundleSet, VerifiedBundle},
    bundles::{Fixture, assemble, emitted_recipe},
};
use base_crypto::time::Timestamp;
use ledger::structure::INITIAL_PARAMETERS;
use onchain_runtime::context::BlockContext;
use rand::{SeedableRng, rngs::StdRng};
use serde_json::json;
use std::{collections::BTreeMap, path::PathBuf};

fn check_time_bundle() -> VerifiedBundle {
    let emitted =
        PathBuf::from(std::env::var_os("NOCTIUM_BLOCK_TIME_DIR").expect("NOCTIUM_BLOCK_TIME_DIR"));
    let recipe = emitted_recipe(
        "contracts/NativeBlockTime.lean",
        &emitted,
        "NativeBlockTime.checkTime",
    );
    let folder = Fixture::new();
    assemble(recipe, &folder.path("checkTime")).unwrap();
    folder.verified("checkTime")
}

#[test]
#[ignore = "requires fresh NativeBlockTime artifacts in NOCTIUM_BLOCK_TIME_DIR"]
fn a_time_comparison_without_a_block_is_refused_and_keeps_the_state_token() {
    let mut rng = StdRng::seed_from_u64(1);
    let target = WitnessContractTarget::from_state_config(
        ContractBundleSet::new(vec![check_time_bundle()]).unwrap(),
        br#"{"state":{}}"#,
        TTL,
        &mut rng,
    )
    .unwrap();
    let (_, parameters) = k9();
    let operation = target.operation("checkTime", &parameters, TTL).unwrap();
    let mut current = Some(deployed(&target, "checkTime"));
    let inputs = || {
        BTreeMap::from([
            ("enabled".into(), json!(true)),
            ("cutoff".into(), json!(u64::MAX.to_string())),
        ])
    };

    let refused = operation.prepare_call(
        &mut current,
        &parameters,
        inputs(),
        &INITIAL_PARAMETERS,
        &mut rng,
    );
    assert_eq!(refused.err(), Some(Error::InvalidPrivateInput));
    assert!(current.is_some(), "a refused call took the state token");

    let block = BlockContext {
        tblock: Timestamp::from_secs(TTL - 1_800),
        ..Default::default()
    };
    let prepared = operation.prepare_call_in_block(
        &mut current,
        &parameters,
        inputs(),
        &INITIAL_PARAMETERS,
        &block,
        &mut rng,
    );
    assert_eq!(prepared.err(), None);
    assert!(current.is_none(), "a prepared call kept the state token");
}
