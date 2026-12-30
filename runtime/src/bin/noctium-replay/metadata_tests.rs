use super::replay_limits;
use serde_json::json;

#[test]
fn opaque_storage_requires_the_exact_marker() {
    let mut kind = json!({"opaqueString": true});
    let accepted = |kind| replay_limits(&json!({"state": [{"kind": kind}]})).is_empty();
    assert!(accepted(kind.clone()));
    for field in kind.as_object().unwrap().keys() {
        for changed in [json!(false), json!(1), json!("true"), json!(null)] {
            let mut altered = kind.clone();
            altered[field] = changed;
            assert!(!accepted(altered));
        }
        let mut missing = kind.clone();
        missing.as_object_mut().unwrap().remove(field);
        assert!(!accepted(missing));
    }
    kind["unexpected"] = json!(true);
    assert!(!accepted(kind));
}
