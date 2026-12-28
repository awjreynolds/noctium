use super::buffers::encoded;
use super::contract_witness::contract_witness_status;
use serde_json::{Value as Json, json};

// The execution engine produces these five typed scheduling fields. Its full
// control status and private request belong to different ABI channels.
fn execution_status() -> Json {
    json!({
        "abiVersion": 2,
        "status": "need_host",
        "request": {
            "requestId": u64::MAX.to_string(),
            "attemptId": "a".repeat(64),
            "operation": "noctium.lookup.v1",
            "capability": "lookup",
            "schema": "UIntRange<256>",
            "protocolVersion": 2,
            "name": "private-provider",
            "arguments": [{"name": "private-seed", "type": "UIntRange<256>"}],
            "invocationWrites": {"cache/last": {"value": "private-write"}},
            "extra": {"value": "private-request"}
        },
        "result": {"amount": "private-result"},
        "arguments": {"seed": "private-argument"},
        "error": {"code": "execution_rejected", "reason": "private-reason"},
        "extra": ["private-extension"]
    })
}

fn public_status(value: &Json) -> Json {
    let bytes = encoded(contract_witness_status(value)).unwrap();
    assert!(!bytes.windows(8).any(|part| part == b"private-"));
    serde_json::from_slice(&bytes).unwrap()
}

#[test]
fn need_host_exports_only_five_correlation_fields() {
    assert_eq!(
        public_status(&execution_status()),
        json!({
            "abiVersion": 1,
            "status": "need_host",
            "request": {
                "requestId": "18446744073709551615",
                "attemptId": "a".repeat(64),
                "operation": "noctium.lookup.v1",
                "capability": "lookup",
                "schema": "UIntRange<256>"
            }
        })
    );
}

#[test]
fn non_host_status_discards_requests_results_and_error_details() {
    for (status, expected) in [
        ("completed", "completed"),
        ("failed", "failed"),
        ("cancelled", "cancelled"),
        ("ready", "ready"),
        ("private-unknown", "ready"),
    ] {
        let mut value = execution_status();
        value["status"] = json!(status);
        assert_eq!(
            public_status(&value),
            json!({"abiVersion": 1, "status": expected})
        );
    }
    let mut value = execution_status();
    value.as_object_mut().unwrap().remove("status");
    assert_eq!(
        public_status(&value),
        json!({"abiVersion": 1, "status": "ready"})
    );
}
