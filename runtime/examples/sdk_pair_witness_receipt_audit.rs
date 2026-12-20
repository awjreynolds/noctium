//! Read-only PairWitness audit for the disposable Ledger 9 SDK fixture.
//! Usage: sdk_pair_witness_receipt_audit http://127.0.0.1:PORT /path/to/K7 < receipts.json

mod pair_audit;

const DEPLOY_SHA: &str = "c72b6c7fe3b43727d8bcf6135c212dc446df39f18941a8a97979aca91ab644e1";
const CALL_SHA: &str = "ebdc7da3032bb00f84e17bbbef785b101e500d680870f92c530f12463d046211";
const KEY_SHA: &str = "09fbb2cbba08107900bf453d988c275d7903a142eefa19753abbd9de738161bd";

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
