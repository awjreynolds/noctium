mod advance;
mod context;
mod counters;
pub(super) mod driver;
mod finish;
mod inactive;
mod lists;
mod maps;
mod merkle;
mod reads;
#[cfg(test)]
mod records;
#[cfg(test)]
mod refused_tests;
mod stack;
mod tokens;

use crate::expression::{Environment, Expr};
use crate::plan::{Input, Plan};
use crate::preparation::ops::advance_native_state_prefix;
use crate::preparation::reads::PreparationRead;
use crate::primitives::{Db, Program};
use crate::value::Value;
use crate::value::encoding::aligned_call_returns;
use crate::{CallCoins, CheckedCircuit, ShieldedAction, transaction_shape};
use anyhow::Result;
use base_crypto::fab::AlignedValue;
use ledger::structure::LedgerParameters;
use onchain_runtime::context::QueryContext;
use onchain_runtime::cost_model::CostModel;
use onchain_runtime::ops::{Op, VersionedLogItem};
use onchain_runtime::result_mode::ResultModeVerify;
use onchain_runtime::transcript::Transcript;
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};
use transient_crypto::proofs::ProofPreimage;

pub struct Execution {
    pub(super) failed_assertion: Option<crate::plan::diagnostics::AssertionDiagnostic>,
    shielded_actions: Vec<ShieldedAction>,
    pub program: Program,
    /// Exact source schedule returned by the checked native Impact groups.
    pub activity_schedule: Vec<Option<usize>>,
    pub after: QueryContext<Db>,
    /// Public logs produced during local simulation, in execution order.
    pub logs: Vec<VersionedLogItem<Db>>,
    pub guaranteed: Option<Transcript<Db>>,
    pub fallible: Option<Transcript<Db>>,
    pub preimage: ProofPreimage,
    call_input: AlignedValue,
    pub(super) call_input_header: Vec<(String, Json)>,
    return_values: Vec<(String, Value)>,
    logical_return_views: Vec<(String, Json)>,
    grouped_return_fields: BTreeSet<String>,
}

impl Execution {
    pub fn assertion_message(&self) -> Option<&str> {
        self.failed_assertion.as_ref().map(|d| d.message.as_str())
    }

    #[cfg(any(test, feature = "localnet"))]
    pub(crate) fn failed_assertion_message(self) -> Option<String> {
        self.failed_assertion.map(|diagnostic| diagnostic.message)
    }

    #[cfg(test)]
    pub(crate) fn failed_assertion(&self) -> Option<String> {
        self.failed_assertion
            .as_ref()
            .map(|diagnostic| diagnostic.describe())
    }

    /// Coins that the call spends and creates, in execution order.
    /// Check the execution before using them. Claims alone do not imply settlement.
    pub fn shielded_actions(&self) -> &[ShieldedAction] {
        &self.shielded_actions
    }

    /// The coins of the call and the part of the call that claims each, for `shielded_offers`.
    pub fn coins(&self) -> CallCoins<'_> {
        CallCoins {
            address: self.after.address,
            actions: &self.shielded_actions,
            guaranteed: self.guaranteed.as_ref().map(|part| &part.effects),
            fallible: self.fallible.as_ref().map(|part| &part.effects),
        }
    }

    /// Typed source-declared results. Call `check` before treating them as checked.
    pub fn returns(&self) -> &[(String, Value)] {
        &self.return_values
    }
    pub fn returns_json(&self) -> BTreeMap<String, Json> {
        let mut values: BTreeMap<_, _> = self
            .return_values
            .iter()
            .filter(|(name, _)| !self.grouped_return_fields.contains(name))
            .map(|(name, value)| (name.clone(), value.public_json()))
            .collect();
        values.extend(self.logical_return_views.iter().cloned());
        values
    }
    /// Returns the result as the field elements that the call commitment holds.
    pub fn call_output(&self) -> Result<AlignedValue> {
        aligned_call_returns(&self.return_values)
    }
    pub(crate) fn call_input(&self) -> Result<AlignedValue> {
        Ok(self.call_input.clone())
    }
}

pub struct RefusedCall {
    ledger_refusal: Option<usize>,
    preimage: ProofPreimage,
    failed_assertions: Vec<crate::plan::diagnostics::AssertionDiagnostic>,
    fails_unnamed: bool,
    replaced_like_an_assertion: bool,
}

impl RefusedCall {
    /// Returns the plan step where the VM refused an overflowing addition or an absent map parent.
    pub fn ledger_refusal(&self) -> Option<usize> {
        self.ledger_refusal
    }

    /// Returns an error if a constraint of the circuit refuses the call.
    pub fn judge(&self, circuit: &CheckedCircuit) -> Result<()> {
        self.preimage.check(circuit.as_ir()).map(|_| ())
    }

    /// Returns how many ledger and private field values the circuit can read.
    pub fn values(&self) -> (usize, usize) {
        (
            self.preimage.public_transcript_outputs.len(),
            self.preimage.private_transcript.len(),
        )
    }

    /// Returns the text of the first false assertion.
    pub fn assertion_message(&self) -> Option<&str> {
        self.failed_assertions.first().map(|d| d.message.as_str())
    }

    /// Returns whether an assertion of the compiled plan is false.
    pub fn fails_an_assertion(&self) -> bool {
        self.fails_unnamed || !self.failed_assertions.is_empty()
    }

    /// Returns whether all false assertions come from one place in the source.
    pub fn fails_one_assertion(&self) -> bool {
        let mut sites = self.failed_assertions.iter().map(|d| d.site());
        let first = sites.next();
        first.is_some() && sites.all(|site| Some(site) == first)
    }

    /// Returns whether a cast failed that the circuit refuses like a false assertion.
    pub fn replaced_like_an_assertion(&self) -> bool {
        self.replaced_like_an_assertion
    }

    /// Returns the source position of the first false assertion.
    pub fn assertion_site(&self) -> Option<(&str, u64, u64)> {
        self.failed_assertions.first().map(|d| d.site())
    }
}

#[derive(Clone, Debug)]
pub enum PreparationStep {
    PendingInputs(Vec<Input>),
    Operation {
        index: usize,
        read: Option<PreparationRead>,
    },
    Complete,
}

/// Incremental owner of the same native preparation state used by `prepare`.
///
/// A cursor freezes its plan, parameters, address, and starting state. Missing private inputs
/// pause the next operation before its native state preparation starts.
pub struct PreparationCursor {
    pub(super) replay: bool,
    shielded_actions: Vec<ShieldedAction>,
    plan: Plan,
    pub(crate) env: Environment,
    supplied_inputs: BTreeSet<String>,
    deferred_outputs: BTreeMap<String, Vec<Input>>,
    context: QueryContext<Db>,
    has_block_time: bool,
    params: LedgerParameters,
    user_offer: Option<transaction_shape::UserOffer>,
    prefix_context: QueryContext<Db>,
    materialized_prefix: usize,
    mutation_boundary: usize,
    program: Program,
    read_index: usize,
    previous_index: Option<StateIndex>,
    member_result_pending: bool,
    has_written: bool,
    activity_schedule: Vec<Option<usize>>,
    pub(crate) next_operation: usize,
    poisoned: bool,
    completed: bool,
}

type NativeOp = Op<ResultModeVerify, Db>;
type StateIndex = (u32, Vec<AlignedValue>);

struct Operation<'a> {
    replay: bool,
    plan: &'a Plan,
    env: &'a mut Environment,
    context: &'a QueryContext<Db>,
    prefix_context: &'a mut QueryContext<Db>,
    cost: &'a CostModel,
    program: &'a mut Program,
    shielded_actions: &'a mut Vec<ShieldedAction>,
    guard: Option<&'a Expr>,
    previous_index: Option<&'a StateIndex>,
    current_index: Option<StateIndex>,
    event: Option<PreparationRead>,
    index: usize,
    root_depth: usize,
    read_index: usize,
    materialized_prefix: usize,
    mutation_boundary: usize,
    member_result_pending: bool,
    has_written: bool,
    has_block_time: bool,
    writes: bool,
    absent: bool,
}

impl Operation<'_> {
    fn read_context(&self) -> &QueryContext<Db> {
        if self.has_written {
            self.prefix_context
        } else {
            self.context
        }
    }

    fn materialize(&mut self) -> Result<()> {
        if self.has_written {
            let advanced = advance_native_state_prefix(
                self.prefix_context,
                self.program,
                &mut self.materialized_prefix,
                self.mutation_boundary,
                self.cost,
            );
            self.env.or_harmless(advanced, || Ok(()))?;
            self.materialized_prefix = self.mutation_boundary;
        }
        Ok(())
    }

    /// Returns the value read, or the harmless value at an absent key of a refused call.
    fn present_or<T>(
        &mut self,
        read: Result<T>,
        harmless: impl FnOnce() -> Result<T>,
    ) -> Result<T> {
        self.env.or_harmless(read, || {
            self.absent = true;
            harmless()
        })
    }
}
