use super::{PreparationCursor, PreparationStep};
use crate::plan::Plan;
use crate::primitives::{Db, field_value};
use crate::sha256::digest;
use crate::value::byte_projection_bindings;
use base_crypto::fab::AlignedValue;
use base_crypto::hash::HashOutput;
use coin_structure::coin::{Info, Nonce, PublicAddress, ShieldedTokenType};
use coin_structure::contract::ContractAddress;
use coin_structure::transfer::{Recipient, SenderEvidence};
use ledger::structure::INITIAL_PARAMETERS;
use onchain_runtime::context::QueryContext;
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use std::fmt::Write;
use storage::arena::Sp;
use transient_crypto::curve::Fr;

fn record_schema() -> Json {
    json!({"id":"Trace.Pair","fields":[{"name":"a","type":"Native"},{"name":"b","type":"Bool"}]})
}

fn bytes(value: [u8; 32]) -> Json {
    json!({"tag":"bytesLiteral","length":32,"values":value})
}

fn reference(name: &str) -> Json {
    json!({"tag":"reference","name":name})
}

fn operations() -> Vec<Json> {
    let field = json!({"tag":"constant","value":"7"});
    let flag = json!({"tag":"bool","value":true});
    let key = json!({"alignment":"field","expression":field});
    let amount = json!({"tag":"uint","maximum":u128::MAX.to_string(),"value":"3"});
    let limit = json!({"tag":"uint","maximum":u64::MAX.to_string(),"value":"2"});
    let hash = bytes([0; 32]);
    let color = bytes([1; 32]);
    let coin = Info {
        nonce: Nonce(HashOutput([0; 32])),
        type_: ShieldedTokenType(HashOutput([1; 32])),
        value: 3,
    };
    let address = ContractAddress::default();
    let commitment = bytes(coin.commitment(&Recipient::Contract(address)).0.0);
    let nullifier = bytes(coin.nullifier(&SenderEvidence::Contract(address)).0.0);
    let schema = record_schema();
    let result = reference("r");
    vec![
        json!({"op":"dup"}),
        json!({"op":"checkpoint"}),
        json!({"op":"new"}),
        json!({"op":"member"}),
        json!({"op":"index","slot":0,"pushPath":true}),
        json!({"op":"indexPath","slot":1,"pushPath":false,"keys":[key]}),
        json!({"op":"indexRecordPath","slot":6,"schema":schema,"expressions":[field,flag]}),
        json!({"op":"push","storage":false,"alignment":"field","expression":field}),
        json!({"op":"pushFields","storage":false,"schema":schema,"expressions":[field,flag]}),
        json!({"op":"popeq","expression":result,"alignment":"u64"}),
        json!({"op":"popeqFields","expressions":[reference("a"),reference("b")],"schema":schema}),
        json!({"op":"insert","n":2}),
        json!({"op":"listLength","slot":2,"keys":[],"expression":result}),
        json!({"op":"listHead","slot":2,"keys":[],"schema":"Native","expressions":[result]}),
        list_push(),
        json!({"op":"listPopFront","slot":2,"keys":[]}),
        json!({"op":"listReset","slot":2,"keys":[]}),
        json!({"op":"mapSize","slot":1,"keys":[],"expression":result}),
        json!({"op":"mapIsEmpty","slot":1,"keys":[],"destination":"r"}),
        json!({"op":"mapRemove","slot":1,"keys":[key]}),
        json!({"op":"mapRemoveRecord","slot":6,"schema":schema,"expressions":[field,flag]}),
        json!({"op":"merkleTreeIsFull","slot":3,"depth":2,"destination":"r"}),
        json!({"op":"merkleTreeCheckRoot","slot":3,"depth":2,"expected":field,"destination":"r"}),
        json!({"op":"merkleTreeInsertHash","slot":3,"depth":2,"hash":hash}),
        json!({"op":"merkleTreeInsertHashIndex","slot":3,"depth":2,"hash":hash,"index":limit}),
        json!({"op":"merkleTreeReset","slot":3,"depth":2}),
        json!({"op":"merkleTreeResetHistory","slot":3,"depth":2}),
        json!({"op":"addImmediate","amount":2}),
        json!({"op":"subImmediate","amount":2}),
        json!({"op":"numberedInsert","slot":4,"key":key,"advance":true}),
        json!({"op":"counterRaiseTo","slot":0,"keys":[],"threshold":limit}),
        json!({"op":"counterLowerTo","slot":0,"keys":[],"threshold":limit}),
        json!({"op":"counterLessThan","slot":0,"keys":[],"threshold":limit,"destination":"r"}),
        json!({"op":"claimcontractcall","address":hash,"entryPointHash":color,"commitment":field}),
        json!({"op":"claimShielded","kind":"receive","digest":hash}),
        json!({"op":"receiveShielded","nonce":hash,"color":color,"amount":amount,"commitment":commitment}),
        json!({"op":"outputShielded","nonce":hash,"color":color,"amount":amount,"commitment":commitment,"isContract":flag,"recipient":hash}),
        json!({"op":"spendShieldedInput","nonce":hash,"color":color,"amount":amount,"nullifier":nullifier}),
        json!({"op":"mintShielded","domain":hash,"amount":limit}),
        json!({"op":"mintUnshielded","domain":hash,"amount":limit}),
        json!({"op":"incUnshieldedInputs","color":color,"amount":amount,"isUnshielded":flag}),
        json!({"op":"incUnshieldedOutputs","color":color,"amount":amount,"isUnshielded":flag}),
        json!({"op":"claimUnshieldedCoinSpend","color":color,"amount":amount,"isUnshielded":flag,"isContract":flag,"recipient":hash}),
        json!({"op":"requireContractCaller","address":hash}),
        json!({"op":"readCaller","present":"p","isContract":"c","contractAddress":"ca","userAddress":"ua"}),
        json!({"op":"readContractAddress","destination":"r"}),
        json!({"op":"readTokenBalance","destination":"r","color":color,"isUnshielded":flag,"comparison":{"lessThan":amount}}),
        json!({"op":"emitEvent","tag":0,"payload":color}),
        json!({"op":"blockTimeCompare","destination":"r","before":true,"deadline":limit}),
    ]
}

fn list_push() -> Json {
    json!({"op":"listPushFront","slot":2,"keys":[],"schema":"Native","expressions":[{"tag":"constant","value":"5"}]})
}

fn address_read(name: &str) -> Json {
    let projections = byte_projection_bindings(name, 32)
        .unwrap()
        .into_iter()
        .map(|(name, ty)| json!({"name":name,"type":ty}))
        .collect::<Vec<_>>();
    json!({"name":name,"type":"Bytes<32>","projections":projections})
}

fn reads(name: &str) -> Vec<Json> {
    match name {
        "popeq" | "listLength" | "mapSize" => {
            vec![json!({"name":"r","type":"UIntRange<18446744073709551616>"})]
        }
        "popeqFields" => vec![
            json!({"name":"r","type":"Composite","schema":record_schema(),"components":record_schema()["fields"]}),
        ],
        "listHead" => vec![json!({"name":"r","type":"Native"})],
        "requireContractCaller" => (0..5)
            .map(|i| json!({"name":format!("_noctium_contract_caller_0_{i}"),"type":"Native"}))
            .collect(),
        "readCaller" => vec![
            json!({"name":"p","type":"Bool"}),
            json!({"name":"c","type":"Bool"}),
            address_read("ca"),
            address_read("ua"),
        ],
        "readContractAddress" => vec![address_read("r")],
        "readTokenBalance"
        | "blockTimeCompare"
        | "mapIsEmpty"
        | "counterLessThan"
        | "merkleTreeIsFull"
        | "merkleTreeCheckRoot" => vec![json!({"name":"r","type":"Bool"})],
        _ => vec![],
    }
}

fn program(mut op: Json, guard: Option<bool>, invalid: bool) -> Plan {
    let name = op["op"].as_str().unwrap().to_owned();
    let mut operations = match name.as_str() {
        "pushFields" if !invalid => {
            vec![json!({"op":"indexPath","slot":6,"pushPath":false,"keys":[]})]
        }
        "popeqFields" if !invalid => {
            vec![json!({"op":"indexPath","slot":5,"pushPath":false,"keys":[]})]
        }
        "popeq" | "addImmediate" | "subImmediate" => {
            vec![json!({"op":"index","slot":0,"pushPath":false})]
        }
        "popeqFields" => vec![json!({"op":"index","slot":5,"pushPath":false})],
        "listHead" | "listPopFront" => vec![list_push()],
        _ => vec![],
    };
    let mut reads = reads(&name);
    if invalid && guard.is_none() {
        if !reads.is_empty() {
            reads.clear();
        } else if op.get("slot").is_some() {
            op["slot"] = json!(99);
        } else if let Some(key) = ["amount", "expression", "digest", "address", "payload"]
            .iter()
            .find(|k| op.get(**k).is_some())
        {
            op[*key] = reference("absent");
        } else if name == "pushFields" {
            op["expressions"] = json!([]);
        } else if name == "insert" {
            op["n"] = json!(1);
        } else {
            reads.push(json!({"name":"extra","type":"Bool"}));
        }
    }
    let record_map = !invalid && name == "indexRecordPath";

    operations.push(op);
    if record_map {
        reads.push(json!({"name":"r","type":"Native"}));
        operations.push(json!({"op":"popeq","expression":reference("r"),"alignment":"field"}));
    }
    if let Some(active) = guard {
        let condition = if invalid {
            reference("missing_guard")
        } else {
            json!({"tag":"bool","value":active})
        };
        for read in &mut reads {
            read["guard"] = condition.clone();
        }
        let first = if !invalid
            && matches!(
                name.as_str(),
                "pushFields" | "popeqFields" | "indexRecordPath"
            ) {
            0
        } else {
            operations.len() - 1
        };
        for operation in &mut operations[first..] {
            *operation = json!({"op":"guarded","guard":condition,"operation":operation});
        }
    }
    let keys = if record_map {
        json!({"map":[{"composite":record_schema()},{"scalar":"Native"}]})
    } else {
        json!({"set":{"composite":record_schema()}})
    };
    serde_json::from_value(json!({
        "target":crate::profile::NAME,"targetProfile":crate::profile::target_json(),"schemaVersion":2,"entrypoint":"trace","operations":operations,"reads":reads,
        "circuit":{"inputs":[],"sharedBindings":[],"outputs":[]},
        "state":[
            {"name":"counter","kind":{"tree":{"counter":true}}},
            {"name":"map","kind":{"map":["Native","Native"]}},
            {"name":"list","kind":{"tree":{"list":{"scalar":"Native"}}}},
            {"name":"tree","kind":{"merkleTree":2,"historic":true}},
            {"name":"set","kind":{"tree":{"numberedSet":"Native"}}},
            {"name":"pair","kind":{"tree":{"composite":record_schema()}}},
            {"name":"keys","kind":{"tree":keys}}
        ]
    })).unwrap()
}

fn initial_state(plan: &Plan) -> anyhow::Result<ChargedState<Db>> {
    let config = BTreeMap::from([
        ("counter".into(), json!("4")),
        ("pair".into(), json!({"a":"6","b":true})),
        ("map".into(), json!([])),
        ("list".into(), json!([])),
        ("tree".into(), json!([])),
        ("set".into(), json!([])),
        ("keys".into(), json!([])),
    ]);
    let state = crate::create_state(plan, &config)?;
    if plan.state[6].kind["tree"].get("map").is_none() {
        return Ok(state);
    }
    let StateValue::Array(root) = state.get_ref() else {
        anyhow::bail!("expected root array")
    };
    let Some(StateValue::Map(map)) = root.get(6) else {
        anyhow::bail!("expected record Map")
    };
    let key = AlignedValue::concat([field_value(Fr::from(7u64)), AlignedValue::from(true)].iter());
    let value = StateValue::Cell(Sp::new(field_value(Fr::from(42u64))));
    let seeded = StateValue::Map(map.insert(key, value));
    Ok(ChargedState::new(StateValue::Array(
        root.insert(6, seeded).unwrap(),
    )))
}

fn trace(mut plan: Plan, invalid: bool) -> anyhow::Result<(String, bool)> {
    let state = initial_state(&plan)?;
    let address = ContractAddress::default();
    let mut context = QueryContext::new(state, address);
    context.call_context.caller = Some(PublicAddress::Contract(address));
    let isolated = invalid.then(|| std::mem::take(&mut plan.operations));
    let mut c = PreparationCursor::from_context(
        &plan,
        &BTreeMap::new(),
        context,
        &INITIAL_PARAMETERS,
        true,
    )?;
    if let Some(operations) = isolated {
        c.plan.operations = operations;
    }
    let mut log = String::new();
    for _ in 0..=c.plan.operations.len() {
        let step = c.step().map_err(|e| format!("{e:#}"));
        writeln!(
            log,
            "{step:?} {:?} {:?} {:?} {:?}",
            *c.env, c.program, c.activity_schedule, c.shielded_actions
        )?;
        writeln!(
            log,
            "{:?} {:?} {:?}",
            c.previous_index,
            c.prefix_context.state,
            (
                c.next_operation,
                c.read_index,
                c.materialized_prefix,
                c.mutation_boundary,
                c.member_result_pending,
                c.has_written,
                c.poisoned,
                c.completed
            )
        )?;
        match step {
            Ok(PreparationStep::Operation { .. }) => (),
            Ok(PreparationStep::Complete) => {
                if plan.state[6].kind["tree"].get("map").is_some() {
                    let expected = if c.program.is_empty() { 0u64 } else { 42u64 };
                    assert_eq!(c.env["r"], crate::Value::Native(Fr::from(expected)));
                }
                return Ok((log, true));
            }
            Err(_) => {
                writeln!(log, "{}", c.step().unwrap_err())?;
                return Ok((log, false));
            }
            Ok(PreparationStep::PendingInputs(_)) => anyhow::bail!("unexpected pending input"),
        }
    }
    anyhow::bail!("cursor did not terminate")
}

#[test]
fn generated_preparation_records() -> anyhow::Result<()> {
    let mut expected = include_str!("records.txt").lines();
    for op in operations() {
        let name = op["op"].as_str().unwrap();
        for (mode, guard, invalid) in [
            ("direct", None, false),
            ("active", Some(true), false),
            ("skip", Some(false), false),
            ("invalid", None, true),
            ("bad_guard", Some(true), true),
        ] {
            let (log, ok) = trace(program(op.clone(), guard, invalid), invalid)
                .map_err(|e| e.context(format!("{name} {mode}")))?;
            let actual = format!("{name} {mode} {}", digest(log.as_bytes()));
            assert_eq!(
                expected.next(),
                Some(actual.as_str()),
                "mismatch for {name} {mode}\n{log}"
            );
            assert_ne!(ok, invalid, "{name} {mode} {log}");
        }
    }

    assert_eq!(expected.next(), None);
    Ok(())
}

#[test]
fn probe_order_and_impact_widths() {
    use crate::impact_widths::impact_field_counts;
    use crate::preparation::probe::probe_instruction;
    let mut plan = program(json!({"op":"dup"}), None, false);
    plan.circuit.inputs = serde_json::from_value(json!([
        {"name":"first","type":"Native","visibility":"private"},
        {"name":"second","type":"Native","visibility":"private"}
    ]))
    .unwrap();
    let operation = serde_json::from_value(
        json!({"op":"mintShielded","domain":reference("first"),"amount":reference("second")}),
    )
    .unwrap();
    let mut env = crate::Environment::new();
    for name in ["first", "second"] {
        let input = probe_instruction(&operation, &plan, &env, &BTreeMap::new(), None)
            .unwrap()
            .unwrap();
        assert_eq!(input.name, name);
        env.insert(name.to_owned(), crate::Value::Native(Fr::from(7u64)));
    }
    assert!(
        probe_instruction(&operation, &plan, &env, &BTreeMap::new(), None)
            .unwrap()
            .is_none()
    );
    assert_eq!(
        impact_field_counts(&operation, &plan).unwrap(),
        [1, 4, 6, 1, 1, 1, 5, 1, 1, 2, 1, 1, 2, 1, 1, 1]
    );
    let push = |alignment: &str| {
        serde_json::from_value(json!({"op":"push","storage":false,"alignment":alignment,"expression":reference("first")})).unwrap()
    };
    assert_eq!(impact_field_counts(&push("field"), &plan).unwrap(), [5]);
    assert_eq!(
        impact_field_counts(&push("invalid"), &plan)
            .unwrap_err()
            .to_string(),
        "unsupported alignment"
    );
    let missing = push("field");
    plan.circuit.inputs.clear();
    let err = probe_instruction(
        &missing,
        &plan,
        &crate::Environment::new(),
        &BTreeMap::new(),
        None,
    )
    .err()
    .unwrap();
    assert_eq!(err.to_string(), "unbound reference 'first'");

    plan.state[0].kind = json!({"tree":{"map":["Native",{"map":["Native",{"counter":true}]}]}});
    plan.circuit.inputs = serde_json::from_value(json!([
        {"name":"outer","type":"Native","visibility":"private"},
        {"name":"inner","type":"Native","visibility":"private"},
        {"name":"threshold","type":"UIntRange<18446744073709551616>","visibility":"private"}
    ]))
    .unwrap();
    let comparison = serde_json::from_value(json!({
        "op":"counterLessThan","slot":0,"destination":"below",
        "keys":[
            {"alignment":"field","expression":reference("outer")},
            {"alignment":"field","expression":reference("inner")}
        ],
        "threshold":reference("threshold")
    }))
    .unwrap();
    env.clear();
    for (name, value) in [
        ("outer", crate::Value::Native(Fr::from(7u64))),
        ("inner", crate::Value::Native(Fr::from(9u64))),
        (
            "threshold",
            crate::Value::UInt {
                number: 301u64.into(),
                maximum: u64::MAX.into(),
            },
        ),
    ] {
        let input = probe_instruction(&comparison, &plan, &env, &BTreeMap::new(), None)
            .unwrap()
            .unwrap();
        assert_eq!(input.name, name);
        env.insert(name.to_owned(), value);
    }
    assert!(
        probe_instruction(&comparison, &plan, &env, &BTreeMap::new(), None)
            .unwrap()
            .is_none()
    );
    assert_eq!(
        impact_field_counts(&comparison, &plan).unwrap(),
        [1, 10, 5, 1, 4]
    );
}
