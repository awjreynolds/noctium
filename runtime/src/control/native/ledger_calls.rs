use super::super::descriptor::{canonical_index, field, list, name, shape, text};
use super::super::limits::MAX_WITNESSES;
use super::super::types::{Type, parse_type};
use super::guard::native_binding_version;
use crate::witness;
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::Value as Json;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LedgerCall {
    pub ordinal: usize,
    pub operation_end: usize,
    pub read: Option<String>,
}

pub(in crate::control) fn validate_native_ledger_calls(
    binding: &Json,
    target_kind: &str,
    signatures: &BTreeMap<String, witness::WitnessSignature>,
    calls: &[Json],
    registry: &witness::Registry,
) -> Result<BTreeMap<usize, LedgerCall>> {
    let Some(rows) = binding.get("ledgerCalls") else {
        ensure!(
            calls.iter().all(|call| {
                text(call, "name")
                    .ok()
                    .and_then(|name| signatures.get(name))
                    .is_none_or(|signature| signature.capability != "noctium.ledger")
            }),
            "native ledger witness call has no ledger binding"
        );
        return Ok(BTreeMap::new());
    };
    ensure!(
        native_binding_version(binding)? == 2 && target_kind == "entrypoint",
        "native ledger calls require a bound entrypoint"
    );
    let rows = rows
        .as_array()
        .ok_or_else(|| anyhow!("invalid native ledger call list"))?;
    ensure!(rows.len() <= MAX_WITNESSES, "native ledger call limit");
    let mut result = BTreeMap::new();
    let mut previous_ordinal = None;
    let mut previous_end = 0usize;
    for row in rows {
        shape(row, &["ordinal", "operationEnd", "read"], false)?;
        let ordinal = canonical_index(text(row, "ordinal")?)?;
        let operation_end = field(row, "operationEnd")?
            .as_u64()
            .and_then(|value| usize::try_from(value).ok())
            .ok_or_else(|| anyhow!("invalid native ledger operation boundary"))?;
        let read = match field(row, "read")? {
            Json::Null => None,
            Json::String(value) => Some(name(value)?),
            _ => bail!("invalid native ledger read name"),
        };
        ensure!(
            previous_ordinal.is_none_or(|previous| previous < ordinal)
                && operation_end > previous_end
                && ordinal < calls.len()
                && operation_end > 0,
            "native ledger call order or boundary mismatch"
        );
        previous_ordinal = Some(ordinal);
        previous_end = operation_end;
        let call = &calls[ordinal];
        let signature = signatures
            .get(text(call, "name")?)
            .ok_or_else(|| anyhow!("unknown native ledger witness signature"))?;
        ensure!(
            signature.capability == "noctium.ledger" && signature.private_key.is_none(),
            "invalid native ledger witness authority"
        );
        let output_slots = list(call, "inputs")?;
        match (signature.operation.as_str(), read.as_ref()) {
            ("noctium.ledger.read.v1", Some(_)) => {
                let ty = parse_type(&signature.result_type, registry)?;
                ensure!(
                    matches!(ty, Type::Scalar(_))
                        && output_slots.len() == 1
                        && signature.parameters.len() <= 1,
                    "invalid native ledger read binding"
                );
            }
            ("noctium.ledger.write.v1", None) => ensure!(
                signature.result_type == "Unit"
                    && output_slots.is_empty()
                    && (1..=2).contains(&signature.parameters.len()),
                "invalid native ledger write binding"
            ),
            _ => bail!("native ledger call kind does not match its binding"),
        }
        ensure!(
            result
                .insert(
                    ordinal,
                    LedgerCall {
                        ordinal,
                        operation_end,
                        read,
                    },
                )
                .is_none(),
            "duplicate native ledger call ordinal"
        );
    }
    for (ordinal, call) in calls.iter().enumerate() {
        let signature = signatures
            .get(text(call, "name")?)
            .ok_or_else(|| anyhow!("unknown native witness signature"))?;
        ensure!(
            (signature.capability == "noctium.ledger") == result.contains_key(&ordinal),
            "native ledger call binding is incomplete"
        );
    }
    Ok(result)
}
