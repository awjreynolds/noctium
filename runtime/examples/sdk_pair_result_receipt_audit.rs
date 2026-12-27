//! Read-only PairCallArguments audit for the disposable SDK fixture.
//! Usage: sdk_pair_result_receipt_audit http://127.0.0.1:PORT /path/to/K9 < receipts.json

mod pair_audit;

const DEPLOY_SHA: &str = "43c22194aba3d22fd55ab4465f9586c37e996196fee07a73e6825950f9897f23";
const CALL_SHA: &str = "b67e0d6e86966377659800bd37fe7c16dacb20fbe7a401fd10ba4a1c3b76520f";
const KEY_SHA: &str = "3bc10c07d8b3a3156ac39d6b291888549e825a4c874f0feffc91cf213452bca3";

fn main() -> anyhow::Result<()> {
    pair_audit::run()
}

#[test]
fn named_profile_matches_independent_callee() {
    let record: serde_json::Value = serde_json::from_str(include_str!(
        "../../docs/development/sdk-pair-callee-recovery.json"
    ))
    .unwrap();
    let deployment = &record["deployments"][0];
    assert_eq!(
        deployment["operation"],
        "TypedWitness.PairCallArguments.claim"
    );
    assert_eq!(deployment["installedVerifierSha256"], KEY_SHA);
    assert_eq!(deployment["verifierKeySha256"], KEY_SHA);
    assert_eq!(deployment["receipt"]["contractStateSha256"], DEPLOY_SHA);
    assert_eq!(record["callee"]["contractStateSha256"], CALL_SHA);
}
