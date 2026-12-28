#[cfg(test)]
mod completed_invocation_tests;
mod completion;
mod constant_flow;
mod native_inputs;
mod start;
mod task;
mod tracked;

use super::LedgerCall;
use super::assertion::AuthoredAssertionFailure;
use super::budget::{
    AGGREGATE_MATERIALIZATION_ENTRY_OVERHEAD, AccountedJson, AggregateBudget, AggregatePayload,
    AggregateReservation, json_map_materialization_charge,
};
use super::descriptor::{canonical_u64, field, list, text};
use super::limits::MAX_BYTES;
use super::native::native_binding_version;
use super::operations::{
    BooleanOperation, FabArgumentKind, aggregate_bytes_value, boolean_operation, bytes_operation,
    curve_operation, evaluate_operation,
};
use super::plan::Plan;
use super::response::{Response, TypedResponse};
use super::syntax::{Expr, ExprKind, Stmt};
use super::target::InvocationTarget;
use super::types::{Type, parse_type, scalar_type};
use crate::host::private_json::wipe_json;
use crate::{ScalarType, Value, canonical_field, host, input_value, scalars};
use anyhow::{Result, anyhow, bail, ensure};
pub(crate) use completion::CompletedInvocation;
use constant_flow::{Abstractor, Known, known_bool};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use task::Task;
use tracked::{Env, Tracked, known_environment, reserve_witness_arguments, tracked_from_json};
use zeroize::Zeroize;

struct Pending {
    id: u64,
    name: String,
    ty: String,
    request: Json,
    typed: Option<TypedInvocation>,
}
#[derive(Clone)]
struct TypedInvocation {
    ordinal: usize,
    name: String,
    site: String,
    path: Vec<String>,
    argument_charge: usize,
}
enum WitnessValue {
    PublicScalarOrUnit(Json),
    Aggregate(Arc<AggregatePayload>),
}
impl WitnessValue {
    fn as_json(&self) -> &Json {
        match self {
            Self::PublicScalarOrUnit(value) => value,
            Self::Aggregate(payload) => &payload.value,
        }
    }
}
impl Drop for WitnessValue {
    fn drop(&mut self) {
        if let Self::PublicScalarOrUnit(value) = self {
            wipe_json(value);
        }
    }
}
struct WitnessRecord {
    invocation: TypedInvocation,
    result_type: String,
    value: WitnessValue,
}
struct SecretInputs(BTreeMap<String, Json>, Arc<AggregateBudget>, usize);
impl Drop for SecretInputs {
    fn drop(&mut self) {
        for value in self.0.values_mut() {
            wipe_json(value);
        }
        self.1.release(self.2);
    }
}
enum Phase {
    Ready,
    Waiting,
    Complete(Json),
    Failed(Option<AuthoredAssertionFailure>),
    Cancelled,
}

/// A source-only invocation. No acceptance/commit notices or native proof API is exposed.
pub struct Session {
    plan: Plan,
    source_plan: Json,
    invocation_target: Option<InvocationTarget>,
    native_target_context_id: Option<u64>,
    host: Option<host::Runtime>,
    tasks: Vec<Task>,
    values: Vec<Tracked>,
    pending: Option<Pending>,
    phase: Phase,
    next_id: u64,
    remaining: usize,
    trace: Vec<String>,
    invocation_writes: BTreeMap<String, Json>,
    completed_phase_reservation: Option<AggregateReservation>,
    continuation_taint: bool,
    function_path: Vec<String>,
    witness_records: Vec<WitnessRecord>,
    bound_call_cursor: usize,
    native_guard_values: Option<BTreeMap<String, Json>>,
    native_guard_reservations: Vec<AggregateReservation>,
    source_inputs: SecretInputs,
    aggregate_budget: Arc<AggregateBudget>,
    invocation_write_reservations: BTreeMap<String, AggregateReservation>,
    completed_result_charge: Option<usize>,
    runtime_consumed: bool,
}

impl Session {
    pub(crate) fn validate_public_witness_artifacts(
        &self,
        control_plan: &Json,
        binding_bytes: &[u8],
        actual_relation: &Json,
    ) -> Result<()> {
        ensure!(
            self.plan.schema_version == 2 && self.plan.mode.as_deref() == Some("native"),
            "native witness handoff requires a bound v2 plan"
        );
        ensure!(
            self.source_plan == *control_plan,
            "control plan differs from authenticated bundle"
        );
        let embedded_binding = self.source_plan["binding"]
            .as_str()
            .ok_or_else(|| anyhow!("missing native witness binding"))?;
        ensure!(
            embedded_binding.as_bytes() == binding_bytes,
            "witness binding bytes differ from authenticated bundle"
        );
        ensure!(
            self.plan.native_relation.as_ref() == Some(actual_relation),
            "native witness relation mismatch"
        );
        let invocation_target = self
            .invocation_target
            .as_ref()
            .ok_or_else(|| anyhow!("missing frozen native invocation target"))?;
        let binding_target = field(
            self.plan
                .binding
                .as_ref()
                .ok_or_else(|| anyhow!("missing native witness binding"))?,
            "target",
        )?;
        if text(binding_target, "kind")? == "entrypoint" {
            ensure!(
                text(binding_target, "entrypoint")? == invocation_target.entrypoint,
                "frozen invocation entrypoint differs from source binding"
            );
        }
        Ok(())
    }
    pub(crate) fn has_ledger_calls(&self) -> bool {
        !self.plan.ledger_calls.is_empty()
    }
    pub(crate) fn pending_ledger_call(&self) -> Result<Option<LedgerCall>> {
        if !matches!(self.phase, Phase::Waiting) {
            return Ok(None);
        }
        let pending = self
            .pending
            .as_ref()
            .ok_or_else(|| anyhow!("invalid control pending state"))?;
        let Some(invocation) = pending.typed.as_ref() else {
            return Ok(None);
        };
        let Some(call) = self.plan.ledger_calls.get(&invocation.ordinal) else {
            return Ok(None);
        };
        ensure!(
            self.native_target_context_id.is_some()
                && pending.name == invocation.name
                && self
                    .plan
                    .bound_calls
                    .get(invocation.ordinal)
                    .is_some_and(|bound| {
                        text(bound, "name").ok() == Some(invocation.name.as_str())
                            && text(bound, "site").ok() == Some(invocation.site.as_str())
                    }),
            "native ledger callback lacks its authenticated source binding"
        );
        Ok(Some(call.clone()))
    }

    fn pop(&mut self) -> Result<Tracked> {
        self.values
            .pop()
            .ok_or_else(|| anyhow!("invalid control machine state"))
    }
    fn clear_writes(&mut self) {
        for (mut key, mut value) in std::mem::take(&mut self.invocation_writes) {
            key.zeroize();
            wipe_json(&mut value);
        }
        self.invocation_write_reservations.clear();
    }
    fn guarded_native_binding(&self) -> bool {
        self.plan
            .binding
            .as_ref()
            .is_some_and(|binding| native_binding_version(binding).ok() == Some(2))
    }

    fn clear_native_guard_values(&mut self) {
        if let Some(values) = &mut self.native_guard_values {
            for value in values.values_mut() {
                wipe_json(value);
            }
        }
        self.native_guard_values = None;
        self.native_guard_reservations.clear();
    }
    fn reject(&mut self) {
        self.reject_with_message(None);
    }
    fn reject_with_message(&mut self, message: Option<AuthoredAssertionFailure>) {
        self.clear_writes();
        self.clear_native_guard_values();
        self.tasks.clear();
        self.values.clear();
        self.pending = None;
        for value in self.source_inputs.0.values_mut() {
            wipe_json(value);
        }
        self.witness_records.clear();
        if let Some(mut host) = self.host.take() {
            let _ = host.cancel();
        }
        self.phase = Phase::Failed(message);
    }
    pub fn private_trace(&self) -> Json {
        json!({"protocolVersion":1,"events":self.trace})
    }

    pub fn stage(&mut self, stage: host::Stage) -> Result<()> {
        ensure!(
            self.plan.schema_version == 1,
            "manual writes are disabled for source-bound v2 plans"
        );
        self.stage_from_source(stage, None)
    }
    fn stage_from_source(
        &mut self,
        stage: host::Stage,
        reservation: Option<AggregateReservation>,
    ) -> Result<()> {
        ensure!(
            matches!(self.phase, Phase::Ready | Phase::Waiting),
            "invalid control lifecycle state"
        );
        let key = stage.key.clone();
        let reservation_key = key.clone();
        let mut value = json!({"type":stage.ty,"value":stage.value});
        let staged = if self.plan.schema_version == 1 {
            self.host
                .as_mut()
                .ok_or_else(|| anyhow!("invalid control lifecycle state"))?
                .stage(stage)
        } else {
            self.host
                .as_mut()
                .ok_or_else(|| anyhow!("invalid control lifecycle state"))?
                .stage_typed(stage, &self.plan.registry)
        };
        if let Err(error) = staged {
            wipe_json(&mut value);
            return Err(error.into());
        }
        if let Some(mut old) = self.invocation_writes.insert(key, value) {
            wipe_json(&mut old);
        }
        if let Some(reservation) = reservation {
            self.invocation_write_reservations
                .insert(reservation_key, reservation);
        }
        self.trace.push("stage".into());
        Ok(())
    }
    pub fn cancel(&mut self) -> Result<Json> {
        if !matches!(self.phase, Phase::Cancelled) {
            self.clear_writes();
            self.tasks.clear();
            self.values.clear();
            self.pending = None;
            if let Some(mut host) = self.host.take() {
                host.cancel()?;
            }
            for value in self.source_inputs.0.values_mut() {
                wipe_json(value);
            }
            self.witness_records.clear();
            self.clear_native_guard_values();
            self.phase = Phase::Cancelled;
        }
        Ok(json!({"abiVersion":1,"status":"cancelled"}))
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        self.clear_writes();
        self.clear_native_guard_values();
    }
}

static NEXT_TYPED_REQUEST_ID: AtomicU64 = AtomicU64::new(1);

impl Session {
    fn known_expression(&mut self, expression: &Expr, env: &Env) -> Result<Known> {
        Abstractor {
            functions: &self.plan.functions,
            fuel: &mut self.remaining,
        }
        .expression(expression, &known_environment(env))
    }
    fn coerce_aggregate_cast(&self, target: &str, value: Tracked) -> Result<Tracked> {
        ensure!(
            value.value.is_none(),
            "control aggregate cast requires aggregate"
        );
        let source = value
            .aggregate
            .as_ref()
            .ok_or_else(|| anyhow!("control aggregate cast requires aggregate"))?;
        if source.token == target {
            return Type::Aggregate(target.to_owned()).coerce(value);
        }
        let widened = self.plan.registry.widen_aggregate_value(
            &source.token,
            target,
            &source.payload.value,
        )?;
        ensure!(
            value.leaf_taints.len() == self.plan.registry.leaf_types(target)?.len(),
            "aggregate widening changed leaf taint shape"
        );
        let payload = AggregatePayload::from_owned(widened, &self.aggregate_budget)?;
        Ok(Tracked::aggregate(
            target.to_owned(),
            payload,
            value.leaf_taints.as_ref().clone(),
            value.control_taint,
        ))
    }
    fn step(&mut self, task: Task) -> Result<()> {
        match task {
            Task::Eval(expr, env) => match &expr.kind {
                ExprKind::Unit => self.values.push(Tracked::unit()),
                ExprKind::Literal(v) => self.values.push(Tracked::scalar(v.clone(), false)),
                ExprKind::Ref(n) => self.values.push(
                    env.get(n)
                        .ok_or_else(|| anyhow!("unbound control value"))?
                        .clone(),
                ),
                ExprKind::Cast(x) | ExprKind::Disclose(x) => {
                    self.tasks.push(Task::Unary(
                        expr.ty.clone(),
                        matches!(expr.kind, ExprKind::Disclose(_)),
                    ));
                    self.tasks.push(Task::Eval(x.clone(), env));
                }
                ExprKind::Binary(op, a, b) => {
                    self.tasks.push(Task::Binary(op.clone(), expr.ty.clone()));
                    self.tasks.push(Task::Eval(b.clone(), env.clone()));
                    self.tasks.push(Task::Eval(a.clone(), env));
                }
                ExprKind::BoolAnd(a, b) | ExprKind::BoolOr(a, b) | ExprKind::BoolXor(a, b) => {
                    let operation = match &expr.kind {
                        ExprKind::BoolAnd(_, _) => BooleanOperation::And,
                        ExprKind::BoolOr(_, _) => BooleanOperation::Or,
                        ExprKind::BoolXor(_, _) => BooleanOperation::Xor,
                        _ => return Err(anyhow!("invalid eager Boolean operation")),
                    };
                    self.tasks.push(Task::Boolean(operation));
                    self.tasks.push(Task::Eval(b.clone(), env.clone()));
                    self.tasks.push(Task::Eval(a.clone(), env));
                }
                ExprKind::Ult(a, b) => {
                    self.tasks.push(Task::Ult);
                    self.tasks.push(Task::Eval(b.clone(), env.clone()));
                    self.tasks.push(Task::Eval(a.clone(), env));
                }
                ExprKind::Eq(t, a, b) => {
                    self.tasks.push(Task::Eq(t.clone()));
                    self.tasks.push(Task::Eval(b.clone(), env.clone()));
                    self.tasks.push(Task::Eval(a.clone(), env));
                }
                ExprKind::Hash(d, a, b) => {
                    self.tasks.push(Task::Hash(d.clone()));
                    self.tasks.push(Task::Eval(b.clone(), env.clone()));
                    self.tasks.push(Task::Eval(a.clone(), env));
                }
                ExprKind::Curve(operation, arguments) => {
                    self.tasks
                        .push(Task::Curve(operation.clone(), arguments.len()));
                    for argument in arguments.iter().rev() {
                        self.tasks.push(Task::Eval(argument.clone(), env.clone()));
                    }
                }
                ExprKind::ForeignEncodedField(value, index) => {
                    self.tasks.push(Task::ForeignEncodedField(*index));
                    self.tasks.push(Task::Eval(value.clone(), env));
                }
                ExprKind::Bytes(operation, arguments) => {
                    self.tasks
                        .push(Task::Bytes(operation.clone(), arguments.len()));
                    for argument in arguments.iter().rev() {
                        self.tasks.push(Task::Eval(argument.clone(), env.clone()));
                    }
                }
                ExprKind::FabOperation {
                    parameters,
                    result,
                    expression,
                    argument_kinds,
                    arguments,
                } => {
                    self.tasks.push(Task::FabOperation(
                        parameters.clone(),
                        result.clone(),
                        expression.clone(),
                        argument_kinds.clone(),
                    ));
                    for argument in arguments.iter().rev() {
                        self.tasks.push(Task::Eval(argument.clone(), env.clone()));
                    }
                }
                ExprKind::Select(c, a, b) => {
                    self.tasks.push(Task::EagerSelect(expr.ty.clone()));
                    self.tasks.push(Task::Eval(b.clone(), env.clone()));
                    self.tasks.push(Task::Eval(a.clone(), env.clone()));
                    self.tasks.push(Task::Eval(c.clone(), env));
                }
                ExprKind::If(c, a, b) => {
                    self.tasks.push(Task::Choose(
                        a.clone(),
                        b.clone(),
                        expr.ty.clone(),
                        env.clone(),
                        c.clone(),
                    ));
                    self.tasks.push(Task::Eval(c.clone(), env));
                }
                ExprKind::And(a, b) | ExprKind::Or(a, b) => {
                    self.tasks.push(Task::Short(
                        matches!(expr.kind, ExprKind::Or(_, _)),
                        b.clone(),
                        env.clone(),
                    ));
                    self.tasks.push(Task::Eval(a.clone(), env));
                }
                ExprKind::Call(id, args) => {
                    self.tasks
                        .push(Task::Args(id.clone(), args.clone(), 0, vec![], env))
                }
                ExprKind::Witness(n) => {
                    self.next_id = self
                        .next_id
                        .checked_add(1)
                        .ok_or_else(|| anyhow!("control request limit"))?;
                    let request = self
                        .host
                        .as_mut()
                        .ok_or_else(|| anyhow!("invalid control host state"))?
                        .begin_input(n, self.next_id)?
                        .ok_or_else(|| anyhow!("control witness requires provider"))?;
                    self.pending = Some(Pending {
                        id: self.next_id,
                        name: n.clone(),
                        ty: self.plan.witnesses[n].clone(),
                        request,
                        typed: None,
                    });
                    self.trace.push(format!("witness:{n}"));
                    self.phase = Phase::Waiting;
                }
                ExprKind::WitnessCall {
                    name,
                    site,
                    arguments,
                } => {
                    self.tasks.push(Task::WitnessArgs(
                        name.clone(),
                        site.clone(),
                        arguments.clone(),
                        0,
                        vec![],
                        env,
                    ));
                }
                ExprKind::Composite { token, leaves } => {
                    self.tasks.push(Task::Composite(
                        token.clone(),
                        leaves.clone(),
                        0,
                        vec![],
                        env,
                    ));
                }
                ExprKind::Project { value, projection } => {
                    self.tasks
                        .push(Task::Project(projection.clone(), expr.ty.token()));
                    self.tasks.push(Task::Eval(value.clone(), env));
                }
                ExprKind::Index { value, index } => {
                    self.tasks.push(Task::Index(expr.ty.token()));
                    self.tasks.push(Task::Eval(index.clone(), env.clone()));
                    self.tasks.push(Task::Eval(value.clone(), env));
                }
            },
            Task::Unary(ty, disclose) => {
                let value = self.pop()?;
                let mut value = match &ty {
                    Type::Aggregate(target) => self.coerce_aggregate_cast(target, value)?,
                    _ => ty.coerce(value)?,
                };
                if disclose {
                    value.disclose();
                }
                self.values.push(value);
            }
            Task::Merge(ty, taint) => {
                let value = self.pop()?;
                let mut value = ty.coerce(value)?;
                value.add_control_taint(taint);
                self.values.push(value);
            }
            Task::Boolean(operation) => {
                let right = self.pop()?;
                let left = self.pop()?;
                let taint = left.is_tainted() || right.is_tainted();
                let values = vec![Value::Bool(left.boolean()?), Value::Bool(right.boolean()?)];
                self.values.push(Tracked::scalar(
                    evaluate_operation(boolean_operation(operation), values)?,
                    taint,
                ));
            }
            Task::Binary(op, ty) => {
                let b = self.pop()?;
                let a = self.pop()?;
                let taint = a.is_tainted() || b.is_tainted();
                let a = a
                    .value
                    .clone()
                    .ok_or_else(|| anyhow!("control scalar required"))?;
                let b = b
                    .value
                    .clone()
                    .ok_or_else(|| anyhow!("control scalar required"))?;
                let value = match scalar_type(&ty)? {
                    ScalarType::Native => {
                        let a = a.cast(&ScalarType::Native)?.field_encoding()?;
                        let b = b.cast(&ScalarType::Native)?.field_encoding()?;
                        Value::Native(match op.as_str() {
                            "add" => a + b,
                            "sub" => a - b,
                            _ => a * b,
                        })
                    }
                    ScalarType::UInt(m) => scalars::unsigned_arithmetic(
                        match op.as_str() {
                            "add" => scalars::UnsignedOp::Add,
                            "sub" => scalars::UnsignedOp::Sub,
                            _ => scalars::UnsignedOp::Mul,
                        },
                        a,
                        b,
                        &m.to_str_radix(10),
                    )?,
                    _ => bail!("control arithmetic type"),
                };
                self.values.push(Tracked::scalar(value, taint));
            }
            Task::Ult => {
                let b = self.pop()?;
                let a = self.pop()?;
                let taint = a.is_tainted() || b.is_tainted();
                let (Some(left), Some(right)) = (&a.value, &b.value) else {
                    bail!("order comparison requires UInt operands")
                };
                self.values.push(Tracked::scalar(
                    crate::unsigned_less_than(left, right)?,
                    taint,
                ));
            }
            Task::Eq(ty) => {
                let b = self.pop()?;
                let a = self.pop()?;
                let taint = a.is_tainted() || b.is_tainted();
                let a = ty.coerce(a)?;
                let b = ty.coerce(b)?;
                let equal = match &ty {
                    Type::Scalar(_) => a.value == b.value,
                    Type::Aggregate(token) => {
                        let left = &a
                            .aggregate
                            .as_ref()
                            .ok_or_else(|| anyhow!("control aggregate required"))?
                            .payload
                            .value;
                        let right = &b
                            .aggregate
                            .as_ref()
                            .ok_or_else(|| anyhow!("control aggregate required"))?
                            .payload
                            .value;
                        self.plan.registry.validate(token, left)?;
                        self.plan.registry.validate(token, right)?;
                        left == right
                    }
                    Type::Unit => bail!("control equality requires scalar or flat record operands"),
                };
                self.values.push(Tracked::scalar(Value::Bool(equal), taint));
            }
            Task::Curve(operation, count) => {
                ensure!(self.values.len() >= count, "control curve argument stack");
                let arguments = self.values.split_off(self.values.len() - count);
                let taint = arguments.iter().any(Tracked::is_tainted);
                let values = arguments
                    .into_iter()
                    .map(|argument| {
                        argument
                            .value
                            .ok_or_else(|| anyhow!("control curve scalar required"))
                    })
                    .collect::<Result<Vec<_>>>()?;
                self.values.push(Tracked::scalar(
                    evaluate_operation(curve_operation(&operation)?, values)?,
                    taint,
                ));
            }
            Task::ForeignEncodedField(index) => {
                let value = self.pop()?;
                let taint = value.is_tainted();
                let Some(Value::Foreign(value)) = value.value else {
                    bail!("foreign encoded field projection requires a foreign value")
                };
                let encoding = value.encode()?;
                let field = encoding
                    .get(index)
                    .copied()
                    .ok_or_else(|| anyhow!("foreign encoded field index out of range"))?;
                self.values
                    .push(Tracked::scalar(Value::Native(field), taint));
            }
            Task::Bytes(operation, count) => {
                ensure!(self.values.len() >= count, "control byte argument stack");
                let arguments = self.values.split_off(self.values.len() - count);
                let taint = arguments.iter().any(Tracked::is_tainted);
                let values = arguments
                    .into_iter()
                    .map(|argument| {
                        argument
                            .value
                            .ok_or_else(|| anyhow!("control byte scalar required"))
                    })
                    .collect::<Result<Vec<_>>>()?;
                self.values.push(Tracked::scalar(
                    evaluate_operation(bytes_operation(&operation, count)?, values)?,
                    taint,
                ));
            }
            Task::FabOperation(parameters, result, expression, argument_kinds) => {
                let count = argument_kinds.len();
                ensure!(
                    self.values.len() >= count,
                    "control FAB digest argument stack"
                );
                let arguments = self.values.split_off(self.values.len() - count);
                let mut taint = false;
                let values = arguments
                    .into_iter()
                    .zip(argument_kinds)
                    .map(|(argument, kind)| {
                        taint |= argument.is_tainted();
                        match kind {
                            FabArgumentKind::Scalar => argument
                                .value
                                .ok_or_else(|| anyhow!("control FAB scalar required")),
                            FabArgumentKind::AggregateBytes { token, length } => {
                                let aggregate = argument
                                    .aggregate
                                    .as_ref()
                                    .ok_or_else(|| anyhow!("control FAB aggregate required"))?;
                                ensure!(
                                    aggregate.token == token,
                                    "control FAB aggregate type mismatch"
                                );
                                aggregate_bytes_value(&aggregate.payload.value, length)
                            }
                        }
                    })
                    .collect::<Result<Vec<_>>>()?;
                let value = evaluate_operation((parameters, result, expression), values)?;
                self.values.push(Tracked::scalar(value, taint));
            }
            Task::Hash(domain) => {
                let b = self.pop()?;
                let a = self.pop()?;
                let taint = a.is_tainted() || b.is_tainted();
                let a = a
                    .value
                    .clone()
                    .ok_or_else(|| anyhow!("control hash scalar"))?
                    .field_encoding()?;
                let b = b
                    .value
                    .clone()
                    .ok_or_else(|| anyhow!("control hash scalar"))?
                    .field_encoding()?;
                let value =
                    transient_crypto::hash::transient_hash(&[canonical_field(&domain)?, a, b]);
                self.values
                    .push(Tracked::scalar(Value::Native(value), taint));
            }
            Task::EagerSelect(ty) => {
                let no = self.pop()?;
                let yes = self.pop()?;
                let c = self.pop()?;
                let bit = c.boolean()?;
                let taint = c.is_tainted() || yes.is_tainted() || no.is_tainted();
                let mut value = ty.coerce(if bit { yes } else { no })?;
                value.add_control_taint(taint);
                self.values.push(value);
            }
            Task::Choose(yes, no, ty, env, condition) => {
                let c = self.pop()?;
                let known = self.known_expression(&condition, &env)?;
                self.tasks.push(Task::Merge(
                    ty,
                    c.is_tainted() && known_bool(&known).is_none(),
                ));
                self.tasks
                    .push(Task::Eval(if c.boolean()? { yes } else { no }, env));
            }
            Task::Short(or, right, env) => {
                let left = self.pop()?;
                if left.boolean()? == or {
                    self.values.push(left);
                } else {
                    self.tasks.push(Task::Merge(
                        Type::Scalar(ScalarType::Bool),
                        left.is_tainted(),
                    ));
                    self.tasks.push(Task::Eval(right, env));
                }
            }
            Task::Args(id, args, index, values, env) => {
                if index < args.len() {
                    self.tasks
                        .push(Task::ArgValue(id, args.clone(), index, values, env.clone()));
                    self.tasks.push(Task::Eval(args[index].clone(), env));
                } else {
                    let function = self
                        .plan
                        .functions
                        .get(&id)
                        .ok_or_else(|| anyhow!("unknown control function"))?;
                    let mut local = BTreeMap::new();
                    for ((n, t), v) in function.signature.parameters.iter().zip(values) {
                        local.insert(n.clone(), t.coerce(v)?);
                    }
                    self.function_path.push(id.clone());
                    self.tasks.push(Task::Boundary(
                        function.signature.result.clone(),
                        self.continuation_taint,
                        Some(id.clone()),
                    ));
                    self.continuation_taint = false;
                    self.tasks.push(Task::Body(
                        function.body.clone(),
                        0,
                        Arc::new(local),
                        false,
                        function.signature.result.clone(),
                    ));
                }
            }
            Task::ArgValue(id, args, index, mut values, env) => {
                let mut value = self.pop()?;
                value.known = self.known_expression(&args[index], &env)?;
                values.push(value);
                self.tasks
                    .push(Task::Args(id, args, index + 1, values, env));
            }
            Task::WitnessArgs(name, site, arguments, index, values, env) => {
                if index < arguments.len() {
                    self.tasks.push(Task::WitnessArgValue(
                        name,
                        site,
                        arguments.clone(),
                        index,
                        values,
                        env.clone(),
                    ));
                    self.tasks.push(Task::Eval(arguments[index].clone(), env));
                } else {
                    let ordinal = if self.plan.mode.as_deref() == Some("native") {
                        self.next_native_active_call()?
                            .ok_or_else(|| anyhow!("unexpected native witness call"))?
                    } else {
                        self.bound_call_cursor
                    };
                    let signature = self
                        .plan
                        .signatures
                        .get(&name)
                        .ok_or_else(|| anyhow!("unknown typed witness signature"))?;
                    ensure!(
                        values.len() == signature.parameters.len(),
                        "typed witness argument count"
                    );
                    let _argument_reservation = reserve_witness_arguments(
                        &self.aggregate_budget,
                        &values,
                        &signature.parameters,
                    )?;
                    let mut arguments_json = serde_json::Map::new();
                    for (value, parameter) in values.iter().zip(&signature.parameters) {
                        let expected = parse_type(&parameter.type_token, &self.plan.registry)?;
                        let value = expected.coerce(value.clone())?;
                        arguments_json
                            .insert(parameter.name.clone(), value.canonical_json(&expected)?);
                    }
                    let path = self.function_path.clone();
                    let invocation = TypedInvocation {
                        ordinal,
                        name: name.clone(),
                        site: site.clone(),
                        path: path.clone(),
                        argument_charge: _argument_reservation.charge,
                    };
                    if self.plan.mode.as_deref() == Some("native") {
                        let expected = self
                            .plan
                            .bound_calls
                            .get(ordinal)
                            .ok_or_else(|| anyhow!("unexpected native witness call"))?;
                        ensure!(
                            text(expected, "ordinal")? == ordinal.to_string()
                                && text(expected, "site")? == site
                                && text(expected, "name")? == name
                                && list(expected, "path")?
                                    == &path.iter().cloned().map(Json::String).collect::<Vec<_>>()
                                && text(expected, "resultType")? == signature.result_type,
                            "native witness call order or source path mismatch"
                        );
                    }
                    let request_id = NEXT_TYPED_REQUEST_ID
                        .try_update(Ordering::Relaxed, Ordering::Relaxed, |current| {
                            current.checked_add(1)
                        })
                        .map_err(|_| anyhow!("control request id exhausted"))?;
                    let mut arguments_value = Json::Object(arguments_json);
                    let request = if self.plan.ledger_calls.contains_key(&ordinal) {
                        ensure!(
                            self.native_target_context_id.is_some(),
                            "native ledger callback requires an authenticated contract target"
                        );
                        Json::Null
                    } else {
                        let request_result = self
                            .host
                            .as_mut()
                            .ok_or_else(|| anyhow!("invalid control host state"))?
                            .begin_typed_input(
                                &name,
                                request_id,
                                signature,
                                &arguments_value,
                                &self.plan.registry,
                            );
                        request_result?.ok_or_else(|| anyhow!("typed witness requires provider"))?
                    };
                    wipe_json(&mut arguments_value);
                    self.bound_call_cursor += 1;
                    self.pending = Some(Pending {
                        id: request_id,
                        name: name.clone(),
                        ty: signature.result_type.clone(),
                        request,
                        typed: Some(invocation),
                    });
                    self.trace.push(format!("witness:{name}"));
                    self.phase = Phase::Waiting;
                }
            }
            Task::WitnessArgValue(name, site, arguments, index, mut values, env) => {
                let value = self.pop()?;
                values.push(value);
                self.tasks.push(Task::WitnessArgs(
                    name,
                    site,
                    arguments,
                    index + 1,
                    values,
                    env,
                ));
            }
            Task::Composite(token, leaves, index, values, env) => {
                if index < leaves.len() {
                    self.tasks.push(Task::CompositeValue(
                        token,
                        leaves.clone(),
                        index,
                        values,
                        env.clone(),
                    ));
                    self.tasks.push(Task::Eval(leaves[index].clone(), env));
                } else {
                    let leaf_types = self.plan.registry.source_leaf_types(&token)?;
                    let leaf_json = values
                        .iter()
                        .zip(&leaf_types)
                        .map(|(value, expected)| {
                            ensure!(
                                value.aggregate.is_none(),
                                "nested aggregate leaf unsupported by control composite"
                            );
                            let ty = parse_type(expected, &self.plan.registry)?;
                            value.canonical_json(&ty)
                        })
                        .collect::<Result<Vec<_>>>()?;
                    let value = self.plan.registry.from_source_leaves(&token, &leaf_json)?;
                    let widths = self.plan.registry.source_leaf_widths(&token)?;
                    ensure!(
                        widths.len() == values.len(),
                        "control aggregate source leaf width mismatch"
                    );
                    let taints = values
                        .iter()
                        .zip(widths)
                        .flat_map(|(value, width)| std::iter::repeat_n(value.is_tainted(), width))
                        .collect::<Vec<_>>();
                    let control_taint = values.is_empty() && self.continuation_taint;
                    let payload = AggregatePayload::from_owned(value, &self.aggregate_budget)?;
                    self.values
                        .push(Tracked::aggregate(token, payload, taints, control_taint));
                }
            }
            Task::CompositeValue(token, leaves, index, mut values, env) => {
                values.push(self.pop()?);
                self.tasks
                    .push(Task::Composite(token, leaves, index + 1, values, env));
            }
            Task::Project(projection, expected_type) => {
                let aggregate = self.pop()?;
                let source = aggregate
                    .aggregate
                    .as_ref()
                    .ok_or_else(|| anyhow!("control projection aggregate required"))?;
                let (actual_type, value, range) = self.plan.registry.project_with_range(
                    &source.token,
                    &source.payload.value,
                    &projection,
                )?;
                ensure!(
                    actual_type == expected_type,
                    "control projection type changed"
                );
                let projected = parse_type(&actual_type, &self.plan.registry)?;
                let enum_taint = projection.kind == "enumField"
                    && aggregate.leaf_taints.first().copied().unwrap_or(false);
                match projected {
                    Type::Unit => {
                        let mut result = tracked_from_json(
                            &self.plan.registry,
                            &actual_type,
                            &value,
                            false,
                            &self.aggregate_budget,
                        )?;
                        result.control_taint = aggregate.control_taint || enum_taint;
                        self.values.push(result);
                    }
                    Type::Scalar(_) => {
                        let mut result = tracked_from_json(
                            &self.plan.registry,
                            &actual_type,
                            &value,
                            false,
                            &self.aggregate_budget,
                        )?;
                        result.taint = aggregate
                            .leaf_taints
                            .get(range.start)
                            .copied()
                            .unwrap_or(false);
                        result.control_taint = aggregate.control_taint || enum_taint;
                        if result.is_tainted() {
                            result.known = None;
                        }
                        self.values.push(result);
                    }
                    Type::Aggregate(token) => {
                        let leaf_taints = aggregate
                            .leaf_taints
                            .get(range)
                            .ok_or_else(|| anyhow!("invalid aggregate projection range"))?
                            .to_vec();
                        let payload = AggregatePayload::from_owned(value, &self.aggregate_budget)?;
                        self.values.push(Tracked::aggregate(
                            token,
                            payload,
                            leaf_taints,
                            aggregate.control_taint || enum_taint,
                        ));
                    }
                }
            }
            Task::Index(expected_type) => {
                let index_value = self.pop()?;
                let index_taint = index_value.is_tainted();
                let aggregate = self.pop()?;
                let source = aggregate
                    .aggregate
                    .as_ref()
                    .ok_or_else(|| anyhow!("control index aggregate required"))?;
                let index = match index_value.value.as_ref() {
                    Some(Value::Native(value)) => crate::field_decimal(*value),
                    Some(Value::UInt { number, .. }) => number.to_string(),
                    _ => bail!("control index requires Native or UInt"),
                };
                let index = index
                    .parse::<usize>()
                    .map_err(|_| anyhow!("control index out of range"))?;
                let (actual_type, value, range) = self.plan.registry.index_with_range(
                    &source.token,
                    &source.payload.value,
                    index,
                )?;
                ensure!(actual_type == expected_type, "control index type changed");
                let projected = parse_type(&actual_type, &self.plan.registry)?;
                match projected {
                    Type::Unit => {
                        let mut result = tracked_from_json(
                            &self.plan.registry,
                            &actual_type,
                            &value,
                            false,
                            &self.aggregate_budget,
                        )?;
                        result.control_taint = aggregate.control_taint || index_taint;
                        self.values.push(result);
                    }
                    Type::Scalar(_) => {
                        let mut result = tracked_from_json(
                            &self.plan.registry,
                            &actual_type,
                            &value,
                            false,
                            &self.aggregate_budget,
                        )?;
                        result.taint = aggregate
                            .leaf_taints
                            .get(range.start)
                            .copied()
                            .unwrap_or(false);
                        result.control_taint = aggregate.control_taint || index_taint;
                        if result.is_tainted() {
                            result.known = None;
                        }
                        self.values.push(result);
                    }
                    Type::Aggregate(token) => {
                        let leaf_taints = aggregate
                            .leaf_taints
                            .get(range)
                            .ok_or_else(|| anyhow!("invalid aggregate index range"))?
                            .to_vec();
                        let payload = AggregatePayload::from_owned(value, &self.aggregate_budget)?;
                        self.values.push(Tracked::aggregate(
                            token,
                            payload,
                            leaf_taints,
                            aggregate.control_taint || index_taint,
                        ));
                    }
                }
            }
            Task::Body(body, index, env, control, result) => {
                if let Some(stmt) = body.statements.get(index) {
                    match stmt {
                        Stmt::Bind(n, t, x) => {
                            self.tasks.push(Task::Bind(
                                n.clone(),
                                t.clone(),
                                body.clone(),
                                index + 1,
                                env.clone(),
                                control,
                                result,
                                x.clone(),
                            ));
                            self.tasks.push(Task::Eval(x.clone(), env));
                        }
                        Stmt::Evaluate(x) => {
                            self.tasks.push(Task::Body(
                                body.clone(),
                                index + 1,
                                env.clone(),
                                control,
                                result,
                            ));
                            self.tasks.push(Task::Discard);
                            self.tasks.push(Task::Eval(x.clone(), env));
                        }
                        Stmt::Assert(x, message) => {
                            self.tasks.push(Task::Body(
                                body.clone(),
                                index + 1,
                                env.clone(),
                                control,
                                result,
                            ));
                            self.tasks.push(Task::Assert(message.clone()));
                            self.tasks.push(Task::Eval(x.clone(), env));
                        }
                        Stmt::Return(x) => {
                            self.tasks.push(Task::Return(result, control));
                            if let Some(x) = x {
                                self.tasks.push(Task::Eval(x.clone(), env));
                            } else {
                                self.values.push(Tracked::unit());
                            }
                        }
                        Stmt::If(c, yes, no) => {
                            self.tasks.push(Task::Branch(
                                yes.clone(),
                                no.clone(),
                                body.clone(),
                                index + 1,
                                env.clone(),
                                control,
                                result,
                                c.clone(),
                            ));
                            self.tasks.push(Task::Eval(c.clone(), env));
                        }
                        Stmt::Stage(cap, key, ty, x) => {
                            self.tasks.push(Task::Body(
                                body.clone(),
                                index + 1,
                                env.clone(),
                                control,
                                result,
                            ));
                            self.tasks
                                .push(Task::Stage(cap.clone(), key.clone(), ty.clone()));
                            self.tasks.push(Task::Eval(x.clone(), env));
                        }
                    }
                }
            }
            Task::Bind(n, ty, body, index, env, control, result, expression) => {
                let mut value = self.pop()?;
                value.known = self.known_expression(&expression, &env)?;
                let value = ty.coerce(value)?;
                let mut local = (*env).clone();
                local.insert(n, value);
                self.tasks
                    .push(Task::Body(body, index, Arc::new(local), control, result));
            }
            Task::Discard => {
                self.pop()?;
            }
            Task::Assert(message) => {
                if !self.pop()?.boolean()? {
                    if let Some(message) = message {
                        return Err(anyhow::Error::new(message));
                    }
                    bail!("control assertion failed");
                }
            }
            Task::Return(ty, control) => {
                let mut value = ty.coerce(self.pop()?)?;
                value.add_control_taint(control || self.continuation_taint);
                while let Some(task) = self.tasks.pop() {
                    if let Task::Boundary(_, outer_taint, function_id) = task {
                        if let Some(function_id) = function_id {
                            ensure!(
                                self.function_path.pop().as_deref() == Some(function_id.as_str()),
                                "invalid control call path"
                            );
                        }
                        self.continuation_taint = outer_taint;
                        self.values.push(value);
                        return Ok(());
                    }
                }
                bail!("invalid control return boundary")
            }
            Task::Boundary(ty, outer_taint, function_id) => {
                if let Some(function_id) = function_id {
                    ensure!(
                        self.function_path.pop().as_deref() == Some(function_id.as_str()),
                        "invalid control call path"
                    );
                }
                let mut value = Tracked::unit();
                value.add_control_taint(self.continuation_taint);
                self.continuation_taint = outer_taint;
                self.values.push(ty.coerce(value)?);
            }
            Task::Finish => {
                let value = self.pop()?;
                if self.plan.mode.as_deref() == Some("native") {
                    if self.guarded_native_binding() {
                        self.consume_trailing_inactive_native_calls()?;
                        ensure!(
                            self.bound_call_cursor == self.plan.bound_calls.len(),
                            "native witness call sequence is incomplete"
                        );
                        self.clear_native_guard_values();
                    } else {
                        ensure!(
                            self.bound_call_cursor == self.plan.bound_calls.len()
                                && self.witness_records.len() == self.plan.bound_calls.len(),
                            "native witness call sequence is incomplete"
                        );
                    }
                }
                let legacy_unit_result = self.plan.schema_version == 1
                    && self.plan.functions[&self.plan.entry].signature.result == Type::Unit
                    && value.value.is_none()
                    && value.aggregate.is_none();
                ensure!(
                    legacy_unit_result || !value.is_tainted(),
                    "undisclosed control output"
                );
                let actual = match (&value.value, &value.aggregate) {
                    (Some(value), None) => Type::Scalar(value.scalar_type()),
                    (None, Some(aggregate)) => Type::Aggregate(aggregate.token.clone()),
                    (None, None) => Type::Unit,
                    _ => bail!("invalid control result value"),
                };
                ensure!(
                    actual == self.plan.functions[&self.plan.entry].signature.result,
                    "control exported value type mismatch"
                );
                let result_charge = if value.aggregate.is_some() {
                    let charge = value.materialization_charge(0)?;
                    ensure!(
                        charge <= MAX_BYTES,
                        "control public result materialization limit exceeded"
                    );
                    Some(charge)
                } else {
                    None
                };
                let result_reservation = result_charge
                    .map(|charge| AggregateReservation::new(&self.aggregate_budget, charge))
                    .transpose()?;
                let result = value.public_json();
                self.phase =
                    Phase::Complete(json!({"abiVersion":1,"status":"completed","result":result}));
                self.completed_result_charge = result_charge;
                self.completed_phase_reservation = result_reservation;
                self.tasks.clear();
                self.values.clear();
            }
            Task::Branch(yes, no, rest, index, env, control, result, condition) => {
                let c = self.pop()?;
                let constants = known_environment(&env);
                let mut abstractor = Abstractor {
                    functions: &self.plan.functions,
                    fuel: &mut self.remaining,
                };
                let known = abstractor.expression(&condition, &constants)?;
                let guard = c.is_tainted() && known_bool(&known).is_none();
                let may_return = !abstractor
                    .body(&yes, &constants, &result)?
                    .returns
                    .is_empty()
                    || !abstractor
                        .body(&no, &constants, &result)?
                        .returns
                        .is_empty();
                let continuation = control || (guard && may_return);
                self.continuation_taint |= guard && may_return;
                self.tasks.push(Task::Body(
                    rest,
                    index,
                    env.clone(),
                    continuation,
                    result.clone(),
                ));
                self.tasks.push(Task::Body(
                    if c.boolean()? { yes } else { no },
                    0,
                    env,
                    control || guard,
                    result,
                ));
            }
            Task::Stage(capability, key, ty) => {
                let value = self.pop()?;
                let stage_type = parse_type(&ty, &self.plan.registry)?;
                let value = stage_type.coerce(value)?;
                let reservation = if self.plan.schema_version == 2 {
                    let charge = value
                        .materialization_charge(key.len())?
                        .checked_mul(2)
                        .ok_or_else(|| anyhow!("control stage size overflow"))?;
                    ensure!(
                        charge <= MAX_BYTES,
                        "control stage materialization limit exceeded"
                    );
                    Some(AggregateReservation::new(&self.aggregate_budget, charge)?)
                } else {
                    None
                };
                let value = value.canonical_json(&stage_type)?;
                self.stage_from_source(
                    host::Stage {
                        abi_version: if self.plan.schema_version == 1 { 1 } else { 2 },
                        operation: host::STAGE.into(),
                        capability,
                        key,
                        ty,
                        value,
                    },
                    reservation,
                )?;
            }
        }
        ensure!(
            self.tasks.len() <= 65536 && self.values.len() <= 16384,
            "control continuation limit"
        );
        Ok(())
    }
}

impl Session {
    /// Compatibility API for callers that own the returned snapshot outside the session budget.
    /// Use `advance_accounted` for bounded source-execution and C ABI paths.
    pub fn advance(&mut self) -> Result<Json> {
        Ok(self.advance_accounted()?.into_parts().0)
    }
    /// Returns the next control result with aggregate materialization charged until drop.
    pub fn advance_accounted(&mut self) -> Result<AccountedJson> {
        match &self.phase {
            Phase::Waiting => {
                if self.pending_ledger_call()?.is_some() {
                    return Ok(AccountedJson::new(
                        json!({"abiVersion":1,"status":"need_ledger"}),
                        Vec::new(),
                    ));
                }
                return Ok(AccountedJson::new(
                    json!({"abiVersion":1,"status":"need_host","request":self.pending.as_ref().ok_or_else(||anyhow!("invalid control pending state"))?.request}),
                    Vec::new(),
                ));
            }
            Phase::Complete(v) => {
                let reservations = self
                    .completed_result_charge
                    .map(|charge| AggregateReservation::new(&self.aggregate_budget, charge))
                    .transpose()?
                    .into_iter()
                    .collect();
                return Ok(AccountedJson::new(v.clone(), reservations));
            }
            Phase::Failed(message) => {
                let mut error = json!({"code":"execution_rejected"});
                if let Some(message) = message {
                    error["message"] = json!(message.message);
                    if let Some(span) = &message.span {
                        error["span"] = json!(span);
                    }
                }
                return Ok(AccountedJson::new(
                    json!({"abiVersion":1,"status":"failed","error":error}),
                    Vec::new(),
                ));
            }
            Phase::Cancelled => {
                return Ok(AccountedJson::new(
                    json!({"abiVersion":1,"status":"cancelled"}),
                    Vec::new(),
                ));
            }
            Phase::Ready => {}
        }
        while let Some(task) = self.tasks.pop() {
            if self.remaining == 0 {
                self.reject();
                return self.advance_accounted();
            }
            self.remaining -= 1;
            if let Err(error) = self.step(task) {
                let message = error.downcast_ref::<AuthoredAssertionFailure>().cloned();
                self.reject_with_message(message);
                return self.advance_accounted();
            }
            if !matches!(self.phase, Phase::Ready) {
                return self.advance_accounted();
            }
        }
        self.reject();
        self.advance_accounted()
    }
}

impl Session {
    /// Compatibility API for callers that own the returned snapshot outside the session budget.
    /// Use `private_request_accounted` when the caller needs the charge to live with the result.
    pub fn private_request(&mut self) -> Result<Json> {
        Ok(self.private_request_accounted()?.into_parts().0)
    }
    /// Returns a private request whose materialization charge follows the value until drop.
    pub fn private_request_accounted(&mut self) -> Result<AccountedJson> {
        ensure!(
            matches!(self.phase, Phase::Waiting),
            "invalid control lifecycle state"
        );
        let write_charge = json_map_materialization_charge(&self.invocation_writes)?;
        let argument_charge = self
            .pending
            .as_ref()
            .and_then(|pending| pending.typed.as_ref())
            .map(|invocation| invocation.argument_charge)
            .unwrap_or(0);
        let charge = write_charge
            .checked_add(argument_charge)
            .and_then(|total| total.checked_add(AGGREGATE_MATERIALIZATION_ENTRY_OVERHEAD * 2))
            .ok_or_else(|| anyhow!("control private request size overflow"))?;
        ensure!(
            charge <= MAX_BYTES,
            "control private request materialization limit exceeded"
        );
        let reservation = AggregateReservation::new(&self.aggregate_budget, charge)?;
        let mut request = self
            .host
            .as_ref()
            .ok_or_else(|| anyhow!("invalid control lifecycle state"))?
            .private_arguments()?;
        request["invocationWrites"] = json!(self.invocation_writes);
        Ok(AccountedJson::new(request, vec![reservation]))
    }

    pub fn resume(&mut self, response: Response) -> Result<Json> {
        ensure!(
            matches!(self.phase, Phase::Waiting),
            "invalid control lifecycle state"
        );
        let pending = self
            .pending
            .as_ref()
            .ok_or_else(|| anyhow!("invalid control lifecycle state"))?;
        ensure!(
            response.abi_version == 1 && response.request_id == pending.id,
            "invalid control host response"
        );
        let value = input_value(&pending.ty, &response.value)?;
        self.host
            .as_mut()
            .ok_or_else(|| anyhow!("invalid control lifecycle state"))?
            .finish_input(
                &pending.name,
                pending.id,
                Some(&response.operation),
                Some(&response.capability),
                Some(&response.schema),
                &response.value,
            )?;
        self.values.push(Tracked::scalar(value, true));
        self.pending = None;
        self.phase = Phase::Ready;
        Ok(json!({"abiVersion":1,"status":"ready"}))
    }
    pub fn resume_typed(&mut self, response: TypedResponse) -> Result<Json> {
        ensure!(
            matches!(self.phase, Phase::Waiting),
            "invalid control lifecycle state"
        );
        ensure!(
            self.pending_ledger_call()?.is_none(),
            "native ledger callback cannot be resumed by a host provider"
        );
        let (pending_id, invocation, expected_attempt) = {
            let pending = self
                .pending
                .as_ref()
                .ok_or_else(|| anyhow!("invalid control lifecycle state"))?;
            let invocation = pending
                .typed
                .as_ref()
                .ok_or_else(|| anyhow!("typed response for legacy control request"))?;
            (
                pending.id,
                invocation.clone(),
                text(&pending.request, "attemptId")?.to_owned(),
            )
        };
        let signature = self
            .plan
            .signatures
            .get(&invocation.name)
            .cloned()
            .ok_or_else(|| anyhow!("unknown pending typed witness"))?;
        let request_id = canonical_u64(&response.request_id)?;
        ensure!(
            request_id.to_string() == response.request_id
                && response.protocol_version == 2
                && request_id == pending_id
                && response.attempt_id == expected_attempt
                && response.operation == signature.operation
                && response.capability == signature.capability
                && response.schema == signature.result_type,
            "invalid typed control host response"
        );
        match response.outcome.as_str() {
            "error" => {
                ensure!(response.value.is_none(), "invalid typed provider failure");
                let error = response
                    .error
                    .as_ref()
                    .ok_or_else(|| anyhow!("missing typed provider error"))?;
                ensure!(
                    error.code == "provider_failed",
                    "invalid typed provider error"
                );
                self.reject();
                Ok(self.advance()?)
            }
            "value" => {
                ensure!(response.error.is_none(), "invalid typed provider result");
                let raw = response
                    .value
                    .as_ref()
                    .ok_or_else(|| anyhow!("missing typed provider value"))?;
                self.resume_typed_value(invocation, pending_id, raw, Some(&response))
            }
            _ => bail!("invalid typed control host outcome"),
        }
    }
    pub(crate) fn resume_ledger(&mut self, value: Json) -> Result<Json> {
        let call = self
            .pending_ledger_call()?
            .ok_or_else(|| anyhow!("no authenticated native ledger callback is pending"))?;
        let pending = self
            .pending
            .as_ref()
            .ok_or_else(|| anyhow!("invalid control pending state"))?;
        let invocation = pending
            .typed
            .as_ref()
            .ok_or_else(|| anyhow!("invalid native ledger callback state"))?
            .clone();
        ensure!(
            call.ordinal == invocation.ordinal,
            "native ledger callback order mismatch"
        );
        let pending_id = pending.id;
        let mut value = value;
        let result = self.resume_typed_value(invocation, pending_id, &value, None);
        wipe_json(&mut value);
        result
    }
    fn resume_typed_value(
        &mut self,
        invocation: TypedInvocation,
        pending_id: u64,
        raw: &Json,
        host_response: Option<&TypedResponse>,
    ) -> Result<Json> {
        if host_response.is_none() {
            let ledger_call = self
                .pending_ledger_call()?
                .ok_or_else(|| anyhow!("native ledger callback binding mismatch"))?;
            ensure!(
                ledger_call.ordinal == invocation.ordinal,
                "native ledger callback order mismatch"
            );
        }
        let signature = self
            .plan
            .signatures
            .get(&invocation.name)
            .cloned()
            .ok_or_else(|| anyhow!("unknown pending typed witness"))?;
        let result = tracked_from_json(
            &self.plan.registry,
            &signature.result_type,
            raw,
            true,
            &self.aggregate_budget,
        )?;
        if self.plan.mode.as_deref() == Some("native") {
            let bound = self
                .plan
                .bound_calls
                .get(invocation.ordinal)
                .ok_or_else(|| anyhow!("missing native witness call binding"))?;
            let leaf_values = self
                .plan
                .registry
                .flatten_leaves(&signature.result_type, raw)?;
            ensure!(
                list(bound, "inputs")?.len() == leaf_values.len(),
                "native witness response shape mismatch"
            );
        }
        let record_value = match parse_type(&signature.result_type, &self.plan.registry)? {
            Type::Aggregate(_) => WitnessValue::Aggregate(AggregatePayload::from_borrowed(
                raw,
                &self.aggregate_budget,
            )?),
            Type::Unit | Type::Scalar(_) => WitnessValue::PublicScalarOrUnit(raw.clone()),
        };
        let native_guard_additions = if self.guarded_native_binding() {
            Some(self.prepare_native_guard_additions(invocation.ordinal, Some(raw))?)
        } else {
            None
        };
        if let Some(response) = host_response {
            let completed = self
                .host
                .as_mut()
                .ok_or_else(|| anyhow!("invalid control host state"))?
                .finish_typed_input(
                    &invocation.name,
                    pending_id,
                    Some(&response.attempt_id),
                    Some(&response.operation),
                    Some(&response.capability),
                    Some(&response.schema),
                    raw,
                    &self.plan.registry,
                )?;
            let mut completed = completed;
            ensure!(
                completed == *raw,
                "typed host returned a different canonical witness value"
            );
            wipe_json(&mut completed);
        }
        self.witness_records.push(WitnessRecord {
            invocation,
            result_type: signature.result_type,
            value: record_value,
        });
        if let Some((additions, reservation)) = native_guard_additions {
            self.commit_native_guard_additions(additions, reservation);
        }
        self.values.push(result);
        self.pending = None;
        self.phase = Phase::Ready;
        Ok(json!({"abiVersion":2,"status":"ready"}))
    }
}
