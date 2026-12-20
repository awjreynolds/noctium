//! Read-only PairCallArguments audit for the disposable Ledger 9 SDK fixture.
//! Usage: sdk_pair_result_receipt_audit http://127.0.0.1:PORT /path/to/K7 < receipts.json

mod pair_audit;

const DEPLOY_SHA: &str = "97010787355adabdff37a673633a7a710473b2854db004242bf2914fbc0a0bbb";
const CALL_SHA: &str = "1292bcf4b008bd756b01f466a005f224dad843746c3809568ac26e0e229cbe52";
const KEY_SHA: &str = "89f837b0267514c3cb9bedf2a79931194e72e3e7a49f9829b8cd7876aa8643ad";

fn main() -> anyhow::Result<()> {
    pair_audit::run()
}

#[test]
fn named_profile_matches_independent_callee() {
    let record: serde_json::Value = serde_json::from_str(include_str!(
        "../../docs/development/sdk-pair-composed-call.json"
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
