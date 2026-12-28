#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde::Deserialize;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

#[derive(Deserialize)]
struct CompactOracle {
    compiler: String,
    runtime: String,
    specs: [CompactSpec; 2],
}

#[derive(Deserialize)]
struct CompactSpec {
    name: String,
    #[serde(rename = "type")]
    ty: Json,
    maximum: u64,
    value: Json,
    bound: String,
}

#[test]
#[ignore = "requires fresh NestedGenericForwarding artifacts and compact.json"]
fn nested_type_and_natural_forwarding_matches_compact() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_NESTED_GENERIC_FORWARDING_DIR")?);
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert!(oracle.compiler.starts_with("0.38.0 (d542da7d7"));
    assert_eq!(oracle.runtime, "0.23.0");
    let metadata: Json = serde_json::from_reader(File::open(directory.join("noctium.json"))?)?;
    let operations = metadata["contracts"][0]["entrypoints"]
        .as_array()
        .expect("selected native operations");
    assert_eq!(operations.len(), 2);

    for spec in oracle.specs {
        let (source_export, native_type) = match spec.name.as_str() {
            "fieldForward" => ("field", "Native"),
            "boolForward" => ("boolean", "Bool"),
            name => anyhow::bail!("unexpected Compact operation: {name}"),
        };
        let compact_type = if native_type == "Native" {
            json!({"type-name":"Field"})
        } else {
            json!({"type-name":"Boolean"})
        };
        assert_eq!(spec.ty, compact_type);
        assert_eq!(spec.maximum, if native_type == "Native" { 15 } else { 63 });
        let operation = operations
            .iter()
            .find(|op| op["name"] == spec.name)
            .expect("matching selected native operation");
        let stem = format!("NestedGenericForwarding.{}", spec.name);
        let plan: Plan =
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
        let relation = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
        assert_eq!(plan.circuit.inputs.len(), 2);
        assert_eq!(plan.circuit.inputs[0].name, "value");
        assert_eq!(plan.circuit.inputs[0].ty, native_type);
        assert_eq!(plan.circuit.inputs[1].name, "bound");
        assert_eq!(
            plan.circuit.inputs[1].ty,
            format!("UIntRange<{}>", spec.maximum + 1)
        );
        let layout = &operation["returnViews"][0]["schema"]["layout"];
        assert_eq!(layout["kind"], "tuple");
        assert_eq!(
            layout["items"][0]["leaf"]["kind"],
            if native_type == "Native" {
                "native"
            } else {
                "bool"
            }
        );
        assert_eq!(
            layout["items"][1]["leaf"],
            json!({"kind":"uint", "maximum":spec.maximum.to_string()})
        );
        assert_eq!(
            operation["returnViews"][0]["fields"],
            json!(["result_0", "result_1"])
        );

        let sidecar: Json = serde_json::from_reader(File::open(
            directory.join(format!("{}.specialization.json", spec.name)),
        )?)?;
        assert_eq!(sidecar["sourceExport"], source_export);
        let declarations = sidecar["declarations"]
            .as_array()
            .expect("specialized declarations");
        assert_eq!(declarations.len(), 2);
        let mut ordinals = declarations
            .iter()
            .map(|d| d["sourceOrdinal"].as_str().unwrap())
            .collect::<Vec<_>>();
        ordinals.sort();
        assert_eq!(ordinals, ["0", "1"]);
        for declaration in declarations {
            let source_type = if native_type == "Native" {
                json!("native")
            } else {
                json!("bool")
            };
            let concrete_type = json!({"tuple":{"items":[source_type, {"uint":{"maximum":spec.maximum.to_string()}}]}});
            assert_eq!(declaration["result"], concrete_type);
            assert_eq!(declaration["arguments"][0]["type"]["value"], source_type);
            assert_eq!(
                declaration["arguments"][1]["natural"]["value"],
                spec.maximum.to_string()
            );
            assert_eq!(declaration["parameters"][0]["name"], "value");
            assert_eq!(declaration["parameters"][1]["name"], "bound");
            assert_eq!(
                declaration["parameters"][1]["type"],
                json!({"uint":{"maximum":spec.maximum.to_string()}})
            );
        }

        let state = create_state(&plan, &BTreeMap::new())?;
        let inputs = BTreeMap::from([
            ("value".into(), spec.value.clone()),
            ("bound".into(), json!(spec.bound)),
        ]);
        let run = |selected_plan: &Plan, selected_inputs: &BTreeMap<String, Json>| {
            prepare(
                selected_plan,
                selected_inputs,
                &state,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            )
        };
        let execution = run(&plan, &inputs)?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([(
                "result".into(),
                json!({"kind":"tuple", "items":[
                    {"kind": if native_type == "Native" { "native" } else { "bool" },
                     "value":spec.value},
                    {"kind":"uint", "maximum":spec.maximum.to_string(), "value":spec.bound}
                ]})
            )])
        );
        let mut excessive = inputs.clone();
        excessive.insert("bound".into(), json!((spec.maximum + 1).to_string()));
        exact::refused(
            run(&plan, &excessive),
            "invalid input 'bound': unsigned value outside declared type",
        );

        let mut changed = plan.clone();
        changed.returns[1].expression = Expr::Constant {
            value: (spec.bound.parse::<u64>()? + 1).to_string(),
        };
        refused(
            run(&changed, &inputs)?.preimage.check(relation.as_ir()),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}
