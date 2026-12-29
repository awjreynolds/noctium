use super::*;

fn context() -> Context {
    Context {
        protocol_version: PROTOCOL_VERSION,
        namespace: "test".into(),
        base_revision: "r0".into(),
        attempt_id: "a".repeat(64),
        capabilities: vec![Capability {
            id: "store".into(),
            namespace: "test".into(),
            key_prefix: "claims/".into(),
            operations: vec!["lookup.v1".into(), STAGE.into(), CAS.into()],
        }],
        operations: vec![Operation {
            operation: "lookup.v1".into(),
            argument_schema: BTreeMap::new(),
            result_schema: "Native".into(),
        }],
        providers: vec![Provider {
            input: "lookup".into(),
            operation: "lookup.v1".into(),
            capability: "store".into(),
            arguments: BTreeMap::new(),
        }],
        commit_capability: "store".into(),
        limits: Limits::default(),
    }
}

fn fixture_runtime() -> (Runtime, Registry, WitnessSignature) {
    let registry = Registry::default();
    let signature = WitnessSignature {
        name: "lookup".into(),
        operation: "lookup.v1".into(),
        capability: "store".into(),
        parameters: Vec::new(),
        result_type: "Native".into(),
        private_key: None,
    };
    let runtime = Runtime::new_typed(
        context(),
        &["lookup".into()],
        "contract".into(),
        "claim".into(),
        &registry,
    )
    .unwrap();
    (runtime, registry, signature)
}

#[test]
fn constructor_validation_order_and_typed_input_effects_are_pinned() {
    let (runtime, _, _) = fixture_runtime();
    assert_eq!(runtime.public_status()["phase"], "open");
    assert!(runtime.invariant());

    let mut bad_version = context();
    bad_version.protocol_version = 0;
    bad_version.limits.requests = 0;
    assert_eq!(
        Runtime::new_typed(
            bad_version,
            &["lookup".into()],
            "contract".into(),
            "claim".into(),
            &Registry::default(),
        )
        .err()
        .unwrap()
        .to_string(),
        "invalid host descriptor"
    );

    let mut bad_limit = context();
    bad_limit.limits.requests = 0;
    assert_eq!(
        Runtime::new_typed(
            bad_limit,
            &["lookup".into()],
            "contract".into(),
            "claim".into(),
            &Registry::default(),
        )
        .err()
        .unwrap()
        .to_string(),
        "host limit exceeded"
    );

    let mut bad_commit = context();
    bad_commit.commit_capability = "missing".into();
    assert_eq!(
        Runtime::new_typed(
            bad_commit,
            &["lookup".into()],
            "contract".into(),
            "claim".into(),
            &Registry::default(),
        )
        .err()
        .unwrap()
        .to_string(),
        "host capability denied"
    );

    let (mut runtime, registry, signature) = fixture_runtime();
    let invalid = json!({"unexpected": 1});
    assert_eq!(
        runtime
            .begin_typed_input("lookup", 4, &signature, &invalid, &registry)
            .err()
            .unwrap()
            .to_string(),
        "invalid host response"
    );
    assert_eq!(runtime.requests, 0);
    assert!(runtime.pending.is_none());

    let request = runtime
        .begin_typed_input("lookup", 4, &signature, &json!({}), &registry)
        .unwrap()
        .unwrap();
    assert_eq!(
        request,
        json!({
            "protocolVersion": 2,
            "requestId": "4",
            "attemptId": "a".repeat(64),
            "name": "lookup",
            "operation": "lookup.v1",
            "capability": "store",
            "schema": "Native",
            "arguments": []
        })
    );
    assert_eq!(runtime.requests, 1);
    assert!(runtime.pending.is_some());
    assert_eq!(
        runtime
            .begin_typed_input("lookup", 5, &signature, &json!({}), &registry)
            .err()
            .unwrap()
            .to_string(),
        "invalid host lifecycle state"
    );
    assert_eq!(runtime.requests, 1);
    assert!(runtime.pending.is_some());
}
