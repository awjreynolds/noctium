mod cursor;
pub(crate) mod ops;
mod probe;
pub(crate) mod reads;

use crate::CheckedCircuit;
use crate::call_inputs::validate_call_input_header_json;
use crate::plan::Plan;
use crate::primitives::Db;
use anyhow::{Context, Result, anyhow, ensure};
use coin_structure::contract::ContractAddress;
pub(crate) use cursor::driver::finish_preparation;
pub use cursor::{Execution, PreparationCursor, PreparationStep};
use ledger::structure::LedgerParameters;
use onchain_runtime::context::QueryContext;
use onchain_runtime::state::ChargedState;
use serde_json::Value as Json;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum PreparationRefusal {
    DuplicateKey,
    MissingKey,
    EmptyList,
    CounterUnderflow,
    WrongCaller,
}

impl std::fmt::Display for PreparationRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::DuplicateKey => "map key already present",
            Self::MissingKey => "missing map path key",
            Self::EmptyList => "head of empty List",
            Self::CounterUnderflow => "counter subtraction underflow",
            Self::WrongCaller => "required contract caller mismatch",
        })
    }
}

impl std::error::Error for PreparationRefusal {}

#[derive(Debug)]
pub enum PreparationOperation {
    Setup,
    Step(usize),
    Finalization,
}

impl std::fmt::Display for PreparationOperation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Setup => f.write_str("operation setup"),
            Self::Step(index) => write!(f, "operation {}", index + 1),
            Self::Finalization => f.write_str("operation finalization"),
        }
    }
}

pub fn prepare_replay(
    plan: &Plan,
    inputs: &BTreeMap<String, Json>,
    context: QueryContext<Db>,
    params: &LedgerParameters,
    has_block_time: bool,
) -> Result<Execution> {
    let mut cursor = PreparationCursor::from_context(plan, inputs, context, params, has_block_time)
        .context(PreparationOperation::Setup)?;
    cursor.replay = true;
    finish_preparation(cursor)
}

pub fn prepare(
    plan: &Plan,
    inputs: &BTreeMap<String, Json>,
    state: &ChargedState<Db>,
    params: &LedgerParameters,
    address: ContractAddress,
) -> Result<Execution> {
    finish_preparation(PreparationCursor::from_context(
        plan,
        inputs,
        QueryContext::new(state.clone(), address),
        params,
        false,
    )?)
}

/// Prepare a call using its prospective ledger query context. Composition assembly
/// checks the supplied contract parent against the call forest before returning an intent.
pub fn prepare_with_context(
    plan: &Plan,
    inputs: &BTreeMap<String, Json>,
    context: QueryContext<Db>,
    params: &LedgerParameters,
) -> Result<Execution> {
    finish_preparation(PreparationCursor::from_context(
        plan, inputs, context, params, true,
    )?)
}

fn direct_assertion(error: &anyhow::Error) -> bool {
    error
        .chain()
        .any(|cause| cause.to_string() == "Failed direct assertion")
}

impl Execution {
    pub fn circuit_refused(&self, circuit: &CheckedCircuit) -> Result<bool> {
        match self.preimage.check(circuit.as_ir()) {
            Ok(_) => Ok(false),
            Err(error) if direct_assertion(&error) => Ok(true),
            Err(error) => Err(error),
        }
    }

    pub fn assertion_site(&self) -> Option<(&str, u64, u64)> {
        let span = &self.failed_assertion.as_ref()?.span;
        Some((&span.file, span.line, span.column))
    }
}

/// Check one execution against one circuit and return its activity schedule.
///
/// This does not show that the circuit belongs to the execution's plan. A host obtains
/// both from [`CompilerRecord::load`] or a verified bundle, which compare them first.
pub fn check(execution: &Execution, circuit: &CheckedCircuit) -> Result<Vec<Option<usize>>> {
    let (commitment, randomness) = execution
        .preimage
        .communications_commitment
        .ok_or_else(|| anyhow!("missing call output commitment"))?;
    let circuit_json = serde_json::to_value(circuit)?;
    validate_call_input_header_json(&execution.call_input_header, &circuit_json)?;
    ensure!(
        onchain_runtime::communication_commitment(
            execution.call_input()?,
            execution.call_output()?,
            randomness
        ) == commitment,
        "call arguments or returns differ from the committed communication"
    );
    let active = execution.preimage.check(circuit.as_ir()).map_err(|error| {
        let reason = "native circuit assertion or preimage check failed";
        if direct_assertion(&error)
            && let Some(diagnostic) = &execution.failed_assertion
        {
            return anyhow!(diagnostic.describe()).context(reason);
        }
        anyhow!(reason)
    })?;
    ensure!(
        active == execution.activity_schedule,
        "activity metadata does not match source operation guards"
    );
    ensure!(
        active.iter().filter(|skip| skip.is_none()).count() == execution.program.len(),
        "active activity groups do not match native operations"
    );
    Ok(active)
}
