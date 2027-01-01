use noctium_runtime::{
    control::{InvocationTarget, Session},
    host::Context,
};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::Path};

const STACK_BYTES: usize = 512 * 1024;

/// Returns the smallest value of a scalar type that a limit plan uses.
fn least(token: &str) -> Json {
    if let Some(length) = token.strip_prefix("Bytes<") {
        let length: usize = length.trim_end_matches('>').parse().unwrap();
        return json!({"kind":"bytes","values":vec![0; length]});
    }
    match token {
        "Unit" => json!({"kind":"unit"}),
        "UIntRange<256>" | "Native" => json!("0"),
        _ => panic!("no value for {token}"),
    }
}

/// Runs one compiled plan with the smallest values and returns its last status.
fn run(text: &str) -> Json {
    let plan: Json = serde_json::from_str(text).unwrap();
    let binding = plan["binding"].as_str().unwrap();
    let digest = hex::encode(Sha256::digest(binding.as_bytes()));
    let attempt = "1".repeat(64);
    let context = Context::for_control_plan(&plan, "limits", "r0", &attempt).unwrap();
    let inputs = plan["inputs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|input| {
            let name = input["name"].as_str().unwrap().to_owned();
            (name, least(input["type"].as_str().unwrap()))
        })
        .collect::<BTreeMap<_, _>>();
    let target = InvocationTarget {
        contract_address: "0".repeat(64),
        entrypoint: plan["name"].as_str().unwrap().to_owned(),
    };
    let mut session = Session::from_json_with_invocation_target(
        plan,
        inputs,
        context,
        Some(&digest),
        Some(target),
    )
    .unwrap();
    loop {
        let status = session.advance().unwrap();
        if status["status"] != "need_host" {
            return status;
        }
        let request = &status["request"];
        let response = json!({
            "protocolVersion":2,
            "requestId":request["requestId"],
            "attemptId":attempt,
            "outcome":"value",
            "operation":request["operation"],
            "capability":request["capability"],
            "schema":request["schema"],
            "value":least(request["schema"].as_str().unwrap()),
        });
        session
            .resume_typed(serde_json::from_value(response).unwrap())
            .unwrap();
    }
}

#[test]
#[ignore = "requires the plans of tests/HostLimits.lean in NOCTIUM_HOST_LIMITS_DIR"]
fn a_plan_just_below_each_compiler_limit_finishes() {
    let directory = std::env::var_os("NOCTIUM_HOST_LIMITS_DIR").expect("NOCTIUM_HOST_LIMITS_DIR");
    let mut names = Vec::new();
    for file in fs::read_dir(Path::new(&directory)).unwrap() {
        let path = file.unwrap().path();
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let text = fs::read_to_string(&path).unwrap();
        let status = std::thread::Builder::new()
            .name(name.clone())
            .stack_size(STACK_BYTES)
            .spawn(move || run(&text))
            .unwrap()
            .join()
            .unwrap_or_else(|_| panic!("{name} did not run"));
        assert_eq!(status["status"], "completed", "{name}: {status}");
        names.push(name);
    }
    assert_eq!(names.len(), 14, "{names:?}");
}
