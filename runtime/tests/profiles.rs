use noctium_runtime::profile;
use serde_json::{Value as Json, json};
use std::borrow::Cow;
use transient_crypto::proofs::Zkir;
use transient_crypto::proofs::{KeyLocation, ProofPreimage};

#[test]
fn build_profile_and_unlabeled_plan_rules_are_explicit() {
    let expected = ("4.0.0-rc.2", "57039d9cb4648424f563197b07be89dd198df704");
    assert_eq!((profile::RELEASE, profile::REVISION), expected);
    assert_eq!(profile::CLI_BANNER, "midnight-zkir 4.0.0-rc.2");
    assert_eq!(profile::CRATE_VERSION, "4.0.0-rc.2");
    assert_eq!(profile::validate_plan(None, None), false);
    let target = profile::target_json();
    assert!(profile::validate_plan(Some(profile::NAME), Some(&target)));
    assert!(!profile::validate_plan(Some("other"), Some(&target)));
    let mut mixed = target.clone();
    mixed["zkir"] = json!("4.0.0-rc.1");
    assert!(!profile::validate_plan(Some(profile::NAME), Some(&mixed)));
    assert_eq!(
        target,
        serde_json::from_str::<Json>(include_str!(
            "../../profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
        ))
        .unwrap()
    );
    assert_eq!(target["zkir"], profile::RELEASE);
    assert_eq!(target["nativeSource"]["revision"], profile::REVISION);
    assert_eq!(
        target["nativeSource"]["declaredCrateVersion"],
        profile::CRATE_VERSION
    );
    assert_eq!(
        target["nativeSource"]["reportedCliVersion"],
        profile::CLI_BANNER
    );
}
fn preimage(inputs: Vec<transient_crypto::curve::Fr>) -> ProofPreimage {
    ProofPreimage {
        inputs,
        private_transcript: vec![],
        public_transcript_inputs: vec![],
        public_transcript_outputs: vec![],
        binding_input: 42u64.into(),
        communications_commitment: None,
        key_location: KeyLocation(Cow::Borrowed("noctium/profile-regression")),
        inner_proofs: vec![],
    }
}
#[test]
fn boolean_release_semantic_cases_use_the_linked_official_checker() {
    let circuit = noctium_runtime::zkir::IrSource::load(
        include_bytes!("../../tests/zkir321/boolean-deserialization-contract.zkir").as_slice(),
    )
    .unwrap();
    let cases: Vec<Json> =
        serde_json::from_slice(include_bytes!("../../tests/zkir321/boolean-cases.json")).unwrap();
    for case in cases {
        let inputs = [
            case["byte"].as_str().unwrap(),
            case["flag"].as_str().unwrap(),
            case["result"].as_str().unwrap_or("0"),
        ]
        .into_iter()
        .map(|v| noctium_runtime::canonical_field(v).unwrap())
        .collect();
        let accepted = preimage(inputs).check(&circuit).is_ok();
        assert_eq!(
            accepted,
            case["accepted"].as_bool().unwrap(),
            "{}",
            case["name"]
        );
    }
}
#[test]
fn selected_321_pin_sizes_intermediate_jubjub_without_old_chip_panic() {
    let circuit = noctium_runtime::zkir::IrSource::load(
        include_bytes!("../../tests/zkir321/jubjub-intermediate.zkir").as_slice(),
    )
    .unwrap();
    assert_eq!(circuit.k(), 10);
    assert!(
        preimage(vec![7u64.into()])
            .check(&circuit)
            .unwrap()
            .is_empty()
    );
}
