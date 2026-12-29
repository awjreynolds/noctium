use super::descriptor::{field, text};
use super::native::{expected_ledger_inputs, validate_native_ledger_boundaries};
use super::plan::Plan;
use anyhow::{Result, anyhow, ensure};
use serde_json::Value as Json;
use sha2::{Digest, Sha256};

#[expect(
    clippy::too_many_arguments,
    reason = "Check each supplied invocation field against its independent binding"
)]
pub(crate) fn validate_witness_artifacts(
    control_plan: &Json,
    binding_bytes: &[u8],
    relation: &Json,
    impact_plan: &Json,
    contract: &str,
    entrypoint: &str,
    circuit_file: &str,
    profile: &str,
) -> Result<()> {
    ensure!(
        binding_bytes.len() <= 524_288,
        "typed witness binding byte limit"
    );
    let binding_text = std::str::from_utf8(binding_bytes)
        .map_err(|_| anyhow!("typed witness binding is not UTF-8"))?;
    ensure!(
        field(control_plan, "binding")?.as_str() == Some(binding_text),
        "typed witness binding bytes differ from control plan"
    );
    let digest = hex::encode(Sha256::digest(binding_bytes));
    let parsed = Plan::parse(control_plan, Some(&digest))?;
    ensure!(
        parsed.schema_version == 2
            && parsed.mode.as_deref() == Some("native")
            && parsed.native_relation.as_ref() == Some(relation),
        "typed witness relation mismatch"
    );
    let binding = parsed
        .binding
        .as_ref()
        .ok_or_else(|| anyhow!("missing typed witness binding"))?;
    ensure!(
        text(impact_plan, "contractName")? == contract
            && text(impact_plan, "entrypoint")? == entrypoint
            && text(impact_plan, "nativeCircuitFile")? == circuit_file
            && impact_plan
                .get("target")
                .is_none_or(|target| target.as_str() == Some(profile)),
        "selected Impact plan identity mismatch"
    );
    ensure!(
        field(binding, "circuitInputs")? == field(field(impact_plan, "circuit")?, "inputs")?,
        "selected Impact plan source input mismatch"
    );
    ensure!(
        crate::call_inputs::call_input_names(binding)?
            == crate::call_inputs::call_input_names(impact_plan)?,
        "selected Impact plan call input order mismatch"
    );
    let actual_ledger_inputs: &[Json] = match binding.get("ledgerInputs") {
        Some(value) => value
            .as_array()
            .map(Vec::as_slice)
            .ok_or_else(|| anyhow!("invalid native ledger input list"))?,
        None => &[],
    };
    let expected_ledger_descriptors = expected_ledger_inputs(impact_plan)?;
    ensure!(
        actual_ledger_inputs == expected_ledger_descriptors.as_slice(),
        "selected Impact plan ledger input mismatch"
    );
    validate_native_ledger_boundaries(binding, impact_plan)?;
    ensure!(
        field(binding, "nativeRelation")? == relation,
        "typed witness relation mismatch"
    );
    let target = field(binding, "target")?;
    ensure!(
        text(target, "kind")? == "entrypoint"
            && text(target, "contractName")? == contract
            && text(target, "entrypoint")? == entrypoint
            && text(target, "nativeCircuitFile")? == circuit_file
            && text(target, "targetProfile")? == profile,
        "typed witness native target mismatch"
    );
    Ok(())
}
