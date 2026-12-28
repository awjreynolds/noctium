//! The compiler's own record of which plan and circuit it emitted together.
use crate::{CheckedCircuit, Plan, artifacts::digest, state_layout::StateLayout};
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
}

#[derive(Clone, Debug, Deserialize)]
pub struct AssertionDiagnostic {
    pub message: String,
    pub span: AssertionSpan,
}

#[derive(Clone, Debug, Deserialize, serde::Serialize)]
pub struct AssertionSpan {
    pub file: String,
    pub line: u64,
    pub column: u64,
}

impl AssertionDiagnostic {
    pub(crate) fn describe(&self) -> String {
        format!(
            "{}:{}:{}: {}",
            self.span.file, self.span.line, self.span.column, self.message
        )
    }
}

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
        Ok(Self {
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
        if !self.assertion_diagnostics.is_empty() {
            let json: Json = serde_json::from_slice(plan)?;
            let checks: Vec<_> = json["circuit"]["constraints"]
                .as_array()
                .into_iter()
                .flatten()
                .chain(json["guards"].as_array().into_iter().flatten())
                .collect();
            if checks.len() == self.assertion_diagnostics.len() {
                parsed.circuit.diagnostics = checks
                    .into_iter()
                    .zip(&self.assertion_diagnostics)
                    .map(|(expr, diagnostic)| {
                        serde_json::from_value(expr.clone()).map(|expr| (expr, diagnostic.clone()))
                    })
                    .collect::<serde_json::Result<_>>()
                    .unwrap_or_default();
            }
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

#[cfg(test)]
mod tests {
    use super::{AssertionDiagnostic, AssertionSpan, CompilerRecord, METADATA_VERSION};
    use crate::ContractAddress;
    use crate::artifacts::digest;
    use crate::refusal::refused;
    use crate::state_layout::{self, StateLayout};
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
            let state = crate::create_state(&plan, &BTreeMap::new()).unwrap();
            let inputs =
                BTreeMap::from([("owner".into(), json!(owner)), ("open".into(), json!(open))]);
            crate::prepare(
                &plan,
                &inputs,
                &state,
                &INITIAL_PARAMETERS,
                ContractAddress::default(),
            )
            .unwrap()
            .failed_assertion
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
