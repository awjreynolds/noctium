use super::*;

pub(super) fn caller_fixture() -> (Plan, CheckedCircuit) {
    (
        serde_json::from_str(include_str!(
            "../fixtures/native-call-claims/321/NativeCallClaims.claim.impact.json"
        ))
        .unwrap(),
        load_circuit(
            include_bytes!("../fixtures/native-call-claims/321/NativeCallClaims.claim.zkir")
                .as_slice(),
        )
        .unwrap(),
    )
}

pub(super) fn callee_fixture() -> (Plan, CheckedCircuit) {
    (
        serde_json::from_str(include_str!(
            "../fixtures/native-returns/321/NativeReturns.advance.impact.json"
        ))
        .unwrap(),
        load_circuit(
            include_bytes!("../fixtures/native-returns/321/NativeReturns.advance.zkir").as_slice(),
        )
        .unwrap(),
    )
}
