#[path = "common/exact.rs"]
mod exact;
#[path = "common/parameters.rs"]
mod parameters;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::{Context as _, Result};
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use ledger::structure::{ContractDeploy, INITIAL_PARAMETERS};
use noctium_runtime::{
    CheckedCircuit, Db, Expr, Plan,
    assembly::prepare_constructor_deployment,
    check,
    circuit_keys::CircuitKeys,
    construct_state,
    constructor::{ConstructorHost, InitialValue, decode_opaque_string, deployment_state},
    control::TypedResponse,
    field_value, host, load_circuit, prepare,
};
use onchain_runtime::state::{ChargedState, StateValue};
use parameters::TestParameters;
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

fn fixture(name: &str) -> Result<(Plan, CheckedCircuit)> {
    let dir = PathBuf::from(std::env::var("NOCTIUM_INITIALIZATION_DIR")?);
    let stem = format!("{name}Initialization.inspect");
    Ok((
        serde_json::from_reader(File::open(dir.join(format!("{stem}.impact.json")))?)?,
        load_circuit(File::open(dir.join(format!("{stem}.zkir")))?)?,
    ))
}

fn cell<'a>(plan: &Plan, state: &'a ChargedState<Db>, name: &str) -> &'a AlignedValue {
    let slot = plan
        .state
        .iter()
        .position(|decl| decl.name == name)
        .unwrap();
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected storage array")
    };
    let StateValue::Cell(value) = root.get(slot).unwrap() else {
        panic!("expected cell")
    };
    value
}

fn inspect(
    plan: &Plan,
    ir: &CheckedCircuit,
    state: &ChargedState<Db>,
    address: ContractAddress,
    inputs: BTreeMap<String, Json>,
) -> Result<noctium_runtime::Execution> {
    let read = prepare(plan, &inputs, state, &INITIAL_PARAMETERS, address)?;
    assert_eq!(check(&read, ir)?, read.activity_schedule);
    Ok(read)
}

#[test]
fn sealed_default_cells_keep_typed_storage_and_reject_duplicate_initialization() -> Result<()> {
    let mut plan: Plan = serde_json::from_str(include_str!(
        "fixtures/constructor-metadata/321/ConstructorMetadata.inspect.impact.json"
    ))?;
    let constructor = plan.constructor.as_mut().unwrap();
    let initializer = constructor
        .initializers
        .iter()
        .find(|item| item.state == "initialized")
        .unwrap()
        .clone();
    constructor.parameters.clear();
    constructor.initializers.clear();
    let initial = deployment_state(&plan, &BTreeMap::new())?;
    assert_eq!(decode_opaque_string(cell(&plan, &initial, "name"))?, "");
    assert_eq!(cell(&plan, &initial, "decimals"), &AlignedValue::from(0u8));
    assert_eq!(
        cell(&plan, &initial, "initialized"),
        &AlignedValue::from(false)
    );
    plan.constructor.as_mut().unwrap().initializers = vec![initializer.clone(), initializer];
    refused(
        construct_state(&plan, &BTreeMap::new()),
        "duplicate constructor initializer",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh NOCTIUM_INITIALIZATION_DIR artifacts"]
fn sealed_defaults_and_constructor_only_helper_reach_native_storage() -> Result<()> {
    let (plan, ir) = fixture("Default")?;
    let initial = deployment_state(&plan, &BTreeMap::new())?;
    assert_eq!(cell(&plan, &initial, "amount"), &AlignedValue::from(0u8));
    assert_eq!(cell(&plan, &initial, "flag"), &AlignedValue::from(false));
    assert_eq!(decode_opaque_string(cell(&plan, &initial, "label"))?, "");
    let read = inspect(
        &plan,
        &ir,
        &initial,
        ContractAddress::default(),
        BTreeMap::new(),
    )?;
    assert_eq!(
        read.returns_json(),
        BTreeMap::from([
            ("result".into(), json!("0")),
            ("enabled".into(), json!(false))
        ])
    );
    assert_eq!(
        cell(&plan, &read.after.state, "marker"),
        &field_value(Fr::from(37u64))
    );
    for name in ["amount", "flag", "label"] {
        assert_eq!(
            cell(&plan, &read.after.state, name),
            cell(&plan, &initial, name)
        );
    }

    let (plan, ir) = fixture("Helper")?;
    let args = BTreeMap::from([("seed".into(), json!("513"))]);
    let initial = construct_state(&plan, &args)?;
    assert_eq!(
        cell(&plan, &initial, "marker"),
        &field_value(Fr::from(514u64))
    );
    let slot = plan
        .state
        .iter()
        .position(|item| item.name == "entries")
        .unwrap();
    let StateValue::Array(root) = initial.get_ref() else {
        panic!("expected array")
    };
    let StateValue::Map(entries) = root.get(slot).unwrap() else {
        panic!("expected map")
    };
    let key = field_value(Fr::from(513u64));
    assert_eq!(entries.size(), 1);
    let item = entries.get(&key).unwrap();
    let StateValue::Cell(stored) = &*item else {
        panic!("expected map cell")
    };
    assert_eq!(&**stored, &key);
    let read = inspect(
        &plan,
        &ir,
        &initial,
        ContractAddress::default(),
        BTreeMap::from([("key".into(), json!("513"))]),
    )?;
    assert_eq!(
        read.returns_json(),
        BTreeMap::from([
            ("result".into(), json!("514")),
            ("value".into(), json!("513"))
        ])
    );
    assert_eq!(read.after.state, initial);
    Ok(())
}

fn context(control: &Json, attempt: &str) -> Result<host::Context> {
    let signature = &control["witnesses"][0];
    let capability = &signature["capability"];
    let operation = &signature["operation"];
    Ok(serde_json::from_value(json!({
        "protocolVersion":1,"namespace":"setup","baseRevision":"r0","attemptId":attempt,
        "capabilities":[
            {"id":capability,"namespace":"setup","keyPrefix":"lookup/","operations":[operation]},
            {"id":"private_state:SetupWallet","namespace":"setup","keyPrefix":"noctium/SetupWallet/","operations":[host::STAGE,host::CAS]}
        ],
        "operations":[{"operation":operation,"argumentSchema":{"seed":"Native"},"resultSchema":"Native"}],
        "providers":[{"input":signature["name"],"operation":operation,"capability":capability,"arguments":{}}],
        "commitCapability":"private_state:SetupWallet"
    }))?)
}

fn response(request: &Json, args: &Json) -> Result<TypedResponse> {
    assert_eq!(args, &json!({"seed":"9"}));
    Ok(serde_json::from_value(json!({
        "protocolVersion":2,"requestId":request["requestId"],"attemptId":request["attemptId"],
        "outcome":"value","operation":request["operation"],"capability":request["capability"],
        "schema":request["schema"],"value":"77"
    }))?)
}

fn witness_control(plan: &Plan) -> &Json {
    let constructor = plan.constructor.as_ref().unwrap();
    &constructor.witness.as_ref().unwrap().control
}

fn digest(plan: &Plan) -> Result<String> {
    let control = witness_control(plan);
    let binding = control["binding"].as_str().context("standalone binding")?;
    Ok(hex::encode(Sha256::digest(binding.as_bytes())))
}

fn initialize(
    plan: &Plan,
    enabled: bool,
    attempt: &str,
    binding: &str,
    provider: &mut dyn FnMut(&Json, &Json) -> Result<TypedResponse>,
) -> Result<(ContractDeploy<Db>, host::Runtime)> {
    let control = witness_control(plan);
    let arguments = BTreeMap::from([
        ("seed".into(), json!("9")),
        ("enabled".into(), json!(enabled)),
    ]);
    refused(
        deployment_state(plan, &arguments),
        "constructor requires a private witness host",
    );
    let (_, circuit) = fixture("Private")?;
    let verifier = CircuitKeys::derive("call", &circuit, &TestParameters)?
        .verifier_key()
        .clone();
    prepare_constructor_deployment(
        plan,
        &arguments,
        &["inspect".into()],
        vec![("inspect".into(), verifier)],
        ConstructorHost {
            context: context(control, attempt)?,
            binding_sha256: binding,
            provide: provider,
        },
        &mut OsRng,
    )
}

fn notice(attempt: &str, event: &str) -> host::Notice {
    host::Notice {
        abi_version: 1,
        event: event.into(),
        attempt_id: attempt.into(),
        transaction_id: "b".repeat(64),
    }
}

#[test]
#[ignore = "requires fresh NOCTIUM_INITIALIZATION_DIR artifacts"]
fn private_initialization_defers_commits_until_accepted_deployment() -> Result<()> {
    let (plan, ir) = fixture("Private")?;
    for enabled in [true, false] {
        let attempt = if enabled { "a" } else { "c" }.repeat(64);
        let mut calls = 0;
        let (deployment, mut runtime) = initialize(
            &plan,
            enabled,
            &attempt,
            &digest(&plan)?,
            &mut |request, args| {
                calls += 1;
                response(request, args)
            },
        )?;
        assert_eq!(calls, usize::from(enabled));
        let value = if enabled { 77u64 } else { 0 };
        let state = &deployment.initial_state.data;
        assert_eq!(cell(&plan, state, "marker"), &field_value(Fr::from(value)));
        let read = inspect(&plan, &ir, state, deployment.address(), BTreeMap::new())?;
        assert_eq!(
            read.returns_json(),
            BTreeMap::from([
                ("result".into(), json!(value.to_string())),
                ("defaultFlag".into(), json!(false))
            ])
        );
        assert_eq!(read.after.state, *state);
        assert_eq!(runtime.public_status()["phase"], "prepared");
        refused(runtime.private_journal(), "invalid host lifecycle state");
        refused(runtime.begin_cas(1), "invalid host lifecycle state");
        assert!(!runtime.notify(notice(&attempt, "bind"))?);
        let journal = runtime.private_journal()?;
        assert_eq!(
            journal["contractAddress"],
            hex::encode(deployment.address().0.0)
        );
        assert_eq!(
            journal["writes"],
            json!({"noctium/SetupWallet/saved":{"type":"Native","value":value.to_string()}})
        );
        for event in ["persisted", "submitted"] {
            assert!(!runtime.notify(notice(&attempt, event))?);
            refused(runtime.begin_cas(1), "invalid host lifecycle state");
        }
        if !enabled {
            assert!(!runtime.notify(notice(&attempt, "rejected"))?);
            assert_eq!(runtime.public_status()["phase"], "rejected");
            refused(runtime.private_journal(), "invalid host lifecycle state");
            refused(runtime.begin_cas(1), "invalid host lifecycle state");
            continue;
        }
        assert!(runtime.notify(notice(&attempt, "accepted"))?);
        assert_eq!(runtime.public_status()["hostCasAcknowledged"], false);
        runtime.begin_cas(1)?;
        let ack = json!({"attemptId":attempt,"transactionId":"b".repeat(64),"journalDigest":journal["journalDigest"],
            "outcome":"committed","baseRevision":"r0","revision":"r1"});
        let mut stale = ack.clone();
        stale["journalDigest"] = json!("0".repeat(64));
        refused(
            runtime.finish_cas(
                1,
                Some(host::CAS),
                Some("private_state:SetupWallet"),
                Some(host::CAS_SCHEMA),
                stale,
            ),
            "invalid host response",
        );
        assert_eq!(runtime.public_status()["hostCasAcknowledged"], false);
        runtime.finish_cas(
            1,
            Some(host::CAS),
            Some("private_state:SetupWallet"),
            Some(host::CAS_SCHEMA),
            ack,
        )?;
        assert_eq!(runtime.public_status()["hostCasAcknowledged"], true);
        refused(runtime.private_journal(), "invalid host lifecycle state");
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh NOCTIUM_INITIALIZATION_DIR artifacts"]
fn invalid_witness_or_late_write_failure_returns_no_deployment_or_journal() -> Result<()> {
    let (plan, _) = fixture("Private")?;
    let binding = digest(&plan)?;
    let attempt = "f".repeat(64);
    let mut unexpected = |_: &Json, _: &Json| -> Result<TypedResponse> {
        panic!("invalid metadata reached provider")
    };
    refused(
        initialize(&plan, true, &attempt, &"0".repeat(64), &mut unexpected),
        "witness binding digest mismatch",
    );
    let mut wrong = plan.clone();
    let constructor = wrong.constructor.as_mut().unwrap();
    constructor.witness.as_mut().unwrap().ty = "Bool".into();
    refused(
        initialize(&wrong, true, &attempt, &binding, &mut unexpected),
        "constructor requires a standalone scalar witness with matching result type",
    );
    let mut duplicate = plan.clone();
    let constructor = duplicate.constructor.as_mut().unwrap();
    constructor.witness.as_mut().unwrap().name = "seed".into();
    refused(
        initialize(&duplicate, true, &attempt, &binding, &mut unexpected),
        "invalid or duplicate constructor witness binding",
    );
    for stale in [true, false] {
        let mut called = false;
        let result = initialize(&plan, true, &attempt, &binding, &mut |req, args| {
            called = true;
            let mut reply = response(req, args)?;
            if stale {
                reply.attempt_id = "e".repeat(64)
            } else {
                reply.value = Some(json!(false))
            }
            Ok(reply)
        });
        assert!(called);
        exact::refused(
            result,
            if stale {
                "invalid typed control host response"
            } else {
                "expected canonical Native decimal"
            },
        );
    }
    let mut late = plan.clone();
    late.constructor.as_mut().unwrap().initializers[0].value = InitialValue::ScalarExpression {
        expression: Expr::Reference {
            name: "unknownAfterStage".into(),
        },
    };
    let mut called = false;
    let result = initialize(&late, true, &attempt, &binding, &mut |req, args| {
        called = true;
        response(req, args)
    });
    assert!(called);
    let error = result
        .err()
        .expect("late constructor failure must discard staged private writes");
    assert!(error.to_string().contains("unbound reference"), "{error:#}");
    Ok(())
}

#[test]
#[ignore = "requires fresh tests/modules/ConstructorHelper.lean in NOCTIUM_MODULE_INITIALIZATION_DIR"]
fn imported_constructor_writes_only_the_canonical_sealed_slot() -> Result<()> {
    let dir = PathBuf::from(std::env::var("NOCTIUM_MODULE_INITIALIZATION_DIR")?);
    let metadata: Json = serde_json::from_reader(File::open(dir.join("noctium.json"))?)?;
    let contracts = metadata["contracts"].as_array().unwrap();
    assert_eq!(contracts.len(), 2);
    let mut canonical = None;
    for name in [
        "ModuleInitialization",
        "LocalModule.ScopedModuleInitialization",
    ] {
        let contract = contracts
            .iter()
            .find(|item| item["name"] == name)
            .context("missing module contract")?;
        let [entry] = contract["entrypoints"].as_array().unwrap().as_slice() else {
            panic!("constructor helper must not be an exported entry")
        };
        assert_eq!(entry["name"], "inspect");
        let plan: Plan =
            serde_json::from_reader(File::open(dir.join(format!("{name}.inspect.impact.json")))?)?;
        let ir = load_circuit(File::open(dir.join(format!("{name}.inspect.zkir")))?)?;
        let [slot] = plan.state.as_slice() else {
            panic!("expected one state slot")
        };
        assert!(slot.sealed);
        assert_eq!(
            canonical.get_or_insert_with(|| slot.name.clone()),
            &slot.name
        );
        assert_eq!(
            contract["constructor"]["initializers"][0]["state"],
            slot.name
        );
        for seed in [0u64, 513] {
            let args = BTreeMap::from([("seed".into(), json!(seed.to_string()))]);
            let state = deployment_state(&plan, &args)?;
            assert_eq!(
                cell(&plan, &state, &slot.name),
                &field_value(Fr::from(seed))
            );
            let read = inspect(
                &plan,
                &ir,
                &state,
                ContractAddress::default(),
                BTreeMap::new(),
            )?;
            assert_eq!(
                read.returns_json(),
                BTreeMap::from([("result".into(), json!(seed.to_string()))])
            );
            assert_eq!(read.after.state, state);
        }
    }
    Ok(())
}
