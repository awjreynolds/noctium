//! Read-only PairWitness audit for the disposable SDK fixture.
//! Usage: sdk_pair_witness_receipt_audit http://127.0.0.1:PORT /path/to/K9 < receipts.json

mod pair_audit;

const DEPLOY_SHA: &str = "8ada1e33400e3aa80084b92324a5dcb80c669dbc2e225fea7137eeb63359c717";
const CALL_SHA: &str = "f2e4fb63b9964d5a6380703f3c2ab11feb24afcd7b3823a2c423760812cbaf1b";
const KEY_SHA: &str = "88e32ef60dfa70767f56528cbe9ea659b4a9e8aeaf93c81ccde9e8e703da1abe";

fn main() -> anyhow::Result<()> {
    pair_audit::run()
}

#[test]
fn unit_profile_matches_independent_call() {
    let record: serde_json::Value = serde_json::from_str(include_str!(
        "../../docs/development/sdk-pair-witness-call.json"
    ))
    .unwrap();
    assert_eq!(record["verifierKeySha256"], KEY_SHA);
    assert_eq!(record["deployment"]["contractStateSha256"], DEPLOY_SHA);
    assert_eq!(record["receipt"]["contractStateSha256"], CALL_SHA);
}
