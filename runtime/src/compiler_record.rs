//! The compiler's own record of which plan and circuit it emitted together.
use crate::{CheckedCircuit, Plan, sha256::digest, state_layout::StateLayout};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::Value as Json;

/// The only version of `noctium.json` that this runtime reads.
pub(crate) const METADATA_VERSION: u64 = 4;

/// The state layout and the digests of one entrypoint in `noctium.json`.
///
/// Each digest is the SHA-256 of the file's bytes as the compiler wrote them.
///
/// A match shows that the plan and circuit belong to the same record. It does not
/// authenticate the record: whoever supplies all three can make them agree.
#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CompilerRecord {
    pub native_plan_sha256: String,
    pub native_circuit_sha256: String,
    pub state_layout: StateLayout,
    #[serde(default)]
    pub assertion_diagnostics: Vec<AssertionDiagnostic>,
    #[serde(skip)]
    circuit_diagnostics: usize,
}

pub(crate) use crate::plan::diagnostics::AssertionSpan;
use crate::plan::diagnostics::{AssertionDiagnostic, assertions_in_expressions};

impl CompilerRecord {
    /// Select the record of one entrypoint from the bytes of `noctium.json`.
    pub fn from_metadata(metadata: &[u8], contract: &str, entrypoint: &str) -> Result<Self> {
        let metadata: Json =
            serde_json::from_slice(metadata).context("invalid compiler metadata")?;
        ensure!(
            metadata["schemaVersion"] == METADATA_VERSION,
            "unsupported compiler metadata version"
        );
        let contract = only_named(&metadata["contracts"], contract)?;
        Self::from_entrypoint(&metadata, only_named(&contract["entrypoints"], entrypoint)?)
    }

    pub(crate) fn from_entrypoint(metadata: &Json, entrypoint: &Json) -> Result<Self> {
        let digest = |name: &str| {
            entrypoint[name]
                .as_str()
                .map(str::to_owned)
                .with_context(|| format!("compiler metadata lacks {name}"))
        };
        let circuit = only_named(
            &metadata["circuits"],
            entrypoint["circuit"].as_str().unwrap_or_default(),
        );
        Ok(Self {
            circuit_diagnostics: circuit
                .ok()
                .and_then(|circuit| circuit["assertionDiagnostics"].as_array())
                .map_or(0, Vec::len),
            assertion_diagnostics: entrypoint
                .get("assertionDiagnostics")
                .cloned()
                .map(serde_json::from_value)
                .transpose()?
                .unwrap_or_default(),
            native_plan_sha256: digest("nativePlanSha256")?,
            native_circuit_sha256: digest("nativeCircuitSha256")?,
            state_layout: serde_json::from_value(metadata["stateLayout"].clone())
                .context("compiler metadata lacks stateLayout")?,
        })
    }

    /// Return the plan and circuit only when both files are the ones the compiler recorded.
    pub fn load(&self, plan: &[u8], circuit: &[u8]) -> Result<(Plan, CheckedCircuit)> {
        self.verify(plan, circuit)?;
        let mut parsed: Plan = serde_json::from_slice(plan).context("invalid source plan")?;
        let json = serde_json::from_slice(plan)?;
        parsed.circuit.diagnostics =
            named_checks(&json, self.circuit_diagnostics, &self.assertion_diagnostics)?;
        if parsed.circuit.diagnostics.is_empty() {
            let (constraints, guards) = conditions(&json);
            parsed.circuit.unnamed_conditions = [constraints, guards].concat();
        }
        let circuit = crate::load_circuit(circuit).context("invalid native circuit")?;
        Ok((parsed, circuit))
    }

    pub(crate) fn verify(&self, plan: &[u8], circuit: &[u8]) -> Result<()> {
        ensure!(
            self.state_layout.is_supported(),
            "this runtime does not read the recorded state layout"
        );
        ensure!(
            digest(plan) == self.native_plan_sha256,
            "plan differs from the compiler record"
        );
        ensure!(
            digest(circuit) == self.native_circuit_sha256,
            "circuit differs from the compiler record"
        );
        Ok(())
    }
}

/// Load the bytes of `noctium.json`, a plan and a circuit that one compiler run wrote.
pub fn load_files(metadata: &[u8], plan: &[u8], circuit: &[u8]) -> Result<(Plan, CheckedCircuit)> {
    let names: Json = serde_json::from_slice(plan).context("invalid source plan")?;
    let name = |field: &str| {
        names[field]
            .as_str()
            .with_context(|| format!("source plan lacks {field}"))
    };
    CompilerRecord::from_metadata(metadata, name("contractName")?, name("entrypoint")?)?
        .load(plan, circuit)
}

fn only_named<'a>(items: &'a Json, name: &str) -> Result<&'a Json> {
    let mut found = items
        .as_array()
        .context("invalid compiler metadata")?
        .iter()
        .filter(|item| item["name"] == name);
    let item = found
        .next()
        .with_context(|| format!("compiler metadata has no entry for {name}"))?;
    ensure!(
        found.next().is_none(),
        "compiler metadata names {name} twice"
    );
    Ok(item)
}

/// Returns the conditions on the arguments and the later conditions of a plan.
fn conditions(plan: &Json) -> (Vec<Json>, Vec<Json>) {
    let rows = |value: &Json| value.as_array().cloned().unwrap_or_default();
    let mut constraints = rows(&plan["circuit"]["constraints"]);
    constraints.retain(|check| !keeps_a_value(check));
    for check in &mut constraints {
        bind_shared(check, &plan["circuit"]["sharedBindings"]);
    }
    (constraints, rows(&plan["guards"]))
}

/// Changes each `sharedLets` into `lets` with the shared bindings of the plan.
fn bind_shared(expression: &mut Json, bindings: &Json) {
    match expression {
        Json::Array(values) => {
            for value in values {
                bind_shared(value, bindings);
            }
        }
        Json::Object(fields) => {
            for (_, value) in fields.iter_mut() {
                bind_shared(value, bindings);
            }
            if fields.get("tag").is_some_and(|tag| tag == "sharedLets") {
                fields.insert("tag".into(), "lets".into());
                fields.insert("bindings".into(), bindings.clone());
            }
        }
        Json::Null | Json::Bool(_) | Json::Number(_) | Json::String(_) => (),
    }
}

/// Returns each condition with its text, or nothing when a text could belong to another one.
fn named_checks(
    plan: &Json,
    in_circuit: usize,
    messages: &[AssertionDiagnostic],
) -> Result<Vec<(crate::Expr, AssertionDiagnostic)>> {
    let (mut checks, guards) = conditions(plan);
    let same_circuit = checks.len() == in_circuit
        && (in_circuit == 0 || assertions_in_expressions(&plan["circuit"]) == 0);
    checks.extend(guards);
    let mut entry = plan.clone();
    entry["constructor"] = Json::Null;
    entry["circuit"] = Json::Null;
    if !same_circuit || checks.len() != messages.len() || assertions_in_expressions(&entry) > 0 {
        return Ok(Vec::new());
    }
    let mut named = Vec::new();
    for (check, message) in checks.into_iter().zip(messages) {
        let check = serde_json::from_value(check).context("invalid assertion in the plan")?;
        named.push((check, message.clone()));
    }
    Ok(named)
}

/// Returns whether the compiler added this constraint only to keep an input in the circuit.
fn keeps_a_value(check: &Json) -> bool {
    let retained = |name: &str| name.starts_with("$byteRetain");
    match check["tag"].as_str() {
        Some("eq") => check["left"] == check["right"],
        Some("let") => check["name"].as_str().is_some_and(retained),
        Some(_) | None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        AssertionDiagnostic, AssertionSpan, CompilerRecord, METADATA_VERSION, conditions,
        named_checks,
    };
    use crate::expression::evaluate::evaluate;
    use crate::refusal::refused;
    use crate::sha256::digest;
    use crate::state_layout::{self, StateLayout};
    use crate::value::Value;
    use coin_structure::contract::ContractAddress;
    use ledger::structure::INITIAL_PARAMETERS;
    use serde_json::{Value as Json, json};
    use std::collections::BTreeMap;

    fn circuit(instructions: Json) -> Json {
        json!({
            "version": crate::profile::zkir_version(), "inputs": [], "outputs": [],
            "do_communications_commitment": true, "instructions": instructions
        })
    }

    fn plan(entrypoint: &str) -> Json {
        json!({
            "schemaVersion": 2, "entrypoint": entrypoint, "operations": [], "reads": [],
            "state": [], "circuit": {"inputs": [], "outputs": [], "sharedBindings": []}
        })
    }

    #[test]
    fn a_name_may_hold_any_character_that_the_compiler_escapes_its_own_way() {
        let circuit = circuit(json!([])).to_string();
        let compiled = plan("cl\taim").to_string().replace("\\t", "\\u0009");
        let record = record(&compiled, &circuit);
        let (loaded, _) = record
            .load(compiled.as_bytes(), circuit.as_bytes())
            .unwrap();
        assert_eq!(loaded.entrypoint, "cl\taim");
        let rewritten = plan("cl\taim").to_string();
        refused(
            record.load(rewritten.as_bytes(), circuit.as_bytes()),
            "plan differs from the compiler record",
        );
    }

    fn record(plan: &str, circuit: &str) -> CompilerRecord {
        CompilerRecord {
            assertion_diagnostics: Vec::new(),
            circuit_diagnostics: 1,
            native_plan_sha256: digest(plan.as_bytes()),
            native_circuit_sha256: digest(circuit.as_bytes()),
            state_layout: StateLayout {
                name: state_layout::NAME.into(),
                version: state_layout::VERSION,
            },
        }
    }

    #[test]
    fn a_record_admits_only_its_own_plan_and_circuit() {
        let own = circuit(json!([{"op": "assert", "cond": "0x01"}]));
        let weaker = circuit(json!([]));
        let record = record(&plan("claim").to_string(), &own.to_string());
        let refused = |record: &CompilerRecord, plan: &Json, circuit: &Json| {
            record
                .load(plan.to_string().as_bytes(), circuit.to_string().as_bytes())
                .map(|_| ())
                .unwrap_err()
                .to_string()
        };
        let refusal = |plan: &Json, circuit: &Json| refused(&record, plan, circuit);
        let (loaded, _) = record
            .load(
                plan("claim").to_string().as_bytes(),
                own.to_string().as_bytes(),
            )
            .unwrap();
        assert_eq!(loaded.entrypoint, "claim");
        assert_eq!(
            refusal(&plan("claim"), &weaker),
            "circuit differs from the compiler record"
        );
        assert_eq!(
            refusal(&plan("other"), &own),
            "plan differs from the compiler record"
        );
        for (name, version) in [
            (state_layout::NAME, state_layout::VERSION + 1),
            ("other", state_layout::VERSION),
        ] {
            let mut other = record.clone();
            other.state_layout = StateLayout {
                name: name.into(),
                version,
            };
            assert_eq!(
                refused(&other, &plan("claim"), &own),
                "this runtime does not read the recorded state layout"
            );
        }
    }

    #[test]
    fn execution_succeeds_and_names_the_first_false_assertion() {
        let circuit = circuit(json!([])).to_string();
        let reference = |name: &str| json!({"tag": "reference", "name": name});
        let input = |name: &str| json!({"name": name, "type": "Bool", "visibility": "private"});
        let plan = json!({
            "schemaVersion": 2, "target": crate::profile::NAME,
            "targetProfile": crate::profile::target_json(), "entrypoint": "claim",
            "circuit": {
                "inputs": [input("owner"), input("open")], "outputs": [], "sharedBindings": [],
                "constraints": [reference("owner")]
            },
            "state": [], "constructor": {"parameters": [], "initializers": []},
            "guards": [reference("open")], "operations": [], "reads": []
        })
        .to_string();
        let diagnostic = |line: u64, message: &str| AssertionDiagnostic {
            message: message.into(),
            span: AssertionSpan {
                file: "Claim.lean".into(),
                line,
                column: 5,
            },
        };
        let both = vec![diagnostic(3, "not the owner"), diagnostic(4, "closed")];
        let failed = |diagnostics: &[AssertionDiagnostic], owner: bool, open: bool| {
            let mut record = record(&plan, &circuit);
            record.assertion_diagnostics = diagnostics.to_vec();
            let (plan, _) = record.load(plan.as_bytes(), circuit.as_bytes()).unwrap();
            let unnamed = if diagnostics.len() == 2 { 0 } else { 2 };
            assert_eq!(plan.circuit.unnamed_conditions.len(), unnamed);
            let state = crate::create_state(&plan, &BTreeMap::new()).unwrap();
            let inputs =
                BTreeMap::from([("owner".into(), json!(owner)), ("open".into(), json!(open))]);
            let execution = crate::prepare(
                &plan,
                &inputs,
                &state,
                &INITIAL_PARAMETERS,
                ContractAddress::default(),
            )
            .unwrap();
            let located = execution.failed_assertion();
            let message = execution.failed_assertion_message();
            assert_eq!(
                message.as_deref(),
                located
                    .as_deref()
                    .map(|value| value.split_once(": ").unwrap().1)
            );
            located
        };
        let owner = Some("Claim.lean:3:5: not the owner".into());
        assert_eq!(failed(&both, true, true), None);
        assert_eq!(
            failed(&both, true, false),
            Some("Claim.lean:4:5: closed".into())
        );
        assert_eq!(failed(&both, false, true), owner);
        assert_eq!(failed(&both, false, false), owner);
        assert_eq!(failed(&both[..1], false, false), None);
        assert_eq!(failed(&[], false, false), None);
    }

    #[test]
    fn a_condition_reads_the_shared_values_of_the_plan() {
        let reference = |name: &str| json!({"tag": "reference", "name": name});
        let shared = json!([["$helper0", reference("open")]]);
        let used = json!({"tag": "sharedLets", "body": reference("$helper0")});
        let plan = json!({"circuit": {"sharedBindings": shared, "constraints": [
            {"tag": "eq", "left": used, "right": {"tag": "bool", "value": true}}]}});
        let (constraints, _) = conditions(&plan);
        let condition: crate::Expr = serde_json::from_value(constraints[0].clone()).unwrap();
        for open in [true, false] {
            let env = crate::Environment::from_iter([("open".into(), Value::Bool(open))]);
            let value = evaluate(&condition, &env).unwrap();
            assert_eq!(value.boolean().unwrap(), open);
        }
    }

    #[test]
    fn a_text_stays_with_its_own_condition() {
        let reference = |name: &str| json!({"tag": "reference", "name": name});
        let kept = json!({"tag": "eq", "left": reference("n"), "right": reference("n")});
        let bytes = json!({"tag": "let", "name": "$byteRetain0", "value": reference("n"),
            "body": {"tag": "bool", "value": true}});
        let unnamed = json!({"tag": "eq", "left": reference("n"), "right": reference("m")});
        let inline = json!([{"name": "r", "expression": {
            "tag": "assertThen", "condition": reference("inline"), "body": reference("n")}}]);
        let named = |circuit: Json, own: usize, constructor: Json, texts: &[&str]| {
            let plan = json!({"circuit": circuit, "guards": [reference("open")],
                "constructor": constructor});
            let mut messages = Vec::new();
            for text in texts {
                messages.push(AssertionDiagnostic {
                    message: (*text).into(),
                    span: AssertionSpan {
                        file: "Claim.lean".into(),
                        line: 1,
                        column: 1,
                    },
                });
            }
            let mut rows = Vec::new();
            for (check, message) in named_checks(&plan, own, &messages).unwrap() {
                rows.push(format!("{check:?} {}", message.message));
            }
            rows
        };
        let owner = reference("owner");
        let expected = |name: &str, text: &str| {
            let check: crate::Expr = serde_json::from_value(reference(name)).unwrap();
            format!("{check:?} {text}")
        };
        let both = [
            expected("owner", "not the owner"),
            expected("open", "closed"),
        ];
        let texts = ["not the owner", "closed"];
        for constraints in [
            json!([owner]),
            json!([kept, owner]),
            json!([owner, bytes, kept]),
        ] {
            let circuit = json!({"constraints": constraints});
            assert_eq!(named(circuit, 1, inline.clone(), &texts), both);
        }
        let unknown = json!({"constraints": [owner, unnamed]});
        assert!(named(unknown, 1, json!(null), &texts).is_empty());
        for constraints in [json!([kept, owner]), json!([owner, unnamed])] {
            let circuit = json!({"constraints": constraints, "outputs": inline});
            let texts = ["not the owner", "inline", "closed"];
            assert!(named(circuit, 2, json!(null), &texts).is_empty());
        }
        let witness = json!({"constraints": [kept], "outputs": inline});
        assert_eq!(
            named(witness.clone(), 0, json!(null), &["closed"]),
            both[1..]
        );
        assert!(named(witness, 1, json!(null), &["inline"]).is_empty());
    }

    #[test]
    fn equal_totals_alone_do_not_name_a_condition() {
        let reference = |name: &str| json!({"tag": "reference", "name": name});
        let unnamed = json!({"tag": "eq", "left": reference("n"), "right": reference("m")});
        let inline = json!([{"tag": "assertThen", "condition": reference("inline"),
            "body": reference("n")}]);
        let mut messages = Vec::new();
        for text in ["not the owner", "second", "third"] {
            messages.push(AssertionDiagnostic {
                message: text.into(),
                span: AssertionSpan {
                    file: "Claim.lean".into(),
                    line: 1,
                    column: 1,
                },
            });
        }
        let names = |constraints: Json, guards: Json, operations: Json| {
            let plan = json!({"circuit": {"constraints": constraints}, "guards": guards,
                "operations": operations});
            named_checks(&plan, 1, &messages).unwrap().len()
        };
        let (owner, open) = (reference("owner"), reference("open"));
        assert_eq!(names(json!([owner]), json!([open, open]), json!([])), 3);
        assert_eq!(names(json!([owner]), json!([unnamed, open]), inline), 0);
        assert_eq!(names(json!([owner, unnamed]), json!([open]), json!([])), 0);
    }

    #[test]
    fn the_record_counts_the_texts_of_its_own_circuit() {
        let entry = json!({"name": "claim", "circuit": "circuit2", "nativePlanSha256": "p",
            "nativeCircuitSha256": "c"});
        let metadata = json!({
            "schemaVersion": METADATA_VERSION, "stateLayout": state_layout::supported_json(),
            "contracts": [{"name": "Claim", "entrypoints": [entry]}],
            "circuits": [{"name": "circuit1", "assertionDiagnostics": [{}]},
                {"name": "circuit2", "assertionDiagnostics": [{}, {}]}]
        });
        let record =
            CompilerRecord::from_metadata(metadata.to_string().as_bytes(), "Claim", "claim");
        assert_eq!(record.unwrap().circuit_diagnostics, 2);
    }

    #[test]
    fn the_metadata_names_the_entrypoint_once_with_both_digests() {
        let entry = json!({"name": "claim", "nativePlanSha256": "p", "nativeCircuitSha256": "c"});
        let read = |entries: Json| {
            let metadata = json!({
                "schemaVersion": METADATA_VERSION, "stateLayout": state_layout::supported_json(),
                "contracts": [{"name": "Claim", "entrypoints": entries}]
            });
            CompilerRecord::from_metadata(metadata.to_string().as_bytes(), "Claim", "claim")
                .map(|record| (record.native_plan_sha256, record.native_circuit_sha256))
                .map_err(|error| error.to_string())
        };
        assert_eq!(read(json!([entry])), Ok(("p".into(), "c".into())));
        assert_eq!(
            read(json!([])),
            Err("compiler metadata has no entry for claim".into())
        );
        assert_eq!(
            read(json!([entry, entry])),
            Err("compiler metadata names claim twice".into())
        );
        for name in ["nativePlanSha256", "nativeCircuitSha256"] {
            let mut missing = entry.clone();
            missing.as_object_mut().unwrap().remove(name);
            assert_eq!(
                read(json!([missing])),
                Err(format!("compiler metadata lacks {name}"))
            );
        }
    }

    #[test]
    fn the_metadata_has_the_current_version_and_a_state_layout() {
        let entry = json!({"name": "claim", "nativePlanSha256": "p", "nativeCircuitSha256": "c"});
        let metadata = json!({
            "schemaVersion": METADATA_VERSION, "stateLayout": state_layout::supported_json(),
            "contracts": [{"name": "Claim", "entrypoints": [entry]}]
        });
        let refusal = |field: &str, value: Json| {
            let mut changed = metadata.clone();
            changed[field] = value;
            CompilerRecord::from_metadata(changed.to_string().as_bytes(), "Claim", "claim")
                .unwrap_err()
                .to_string()
        };
        for version in [
            json!(METADATA_VERSION - 1),
            json!(METADATA_VERSION + 1),
            Json::Null,
        ] {
            assert_eq!(
                refusal("schemaVersion", version),
                "unsupported compiler metadata version"
            );
        }
        for layout in [Json::Null, json!({"name": state_layout::NAME})] {
            assert_eq!(
                refusal("stateLayout", layout),
                "compiler metadata lacks stateLayout"
            );
        }
    }
}
