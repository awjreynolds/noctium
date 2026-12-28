//! Version 1 plans use host policy. Version 2 plans bind typed source execution to retained artifacts.
//! This interpreter enforces source disclosure and control checks. Native proof verification remains in the proof module.
mod assertion;
mod budget;
mod descriptor;
mod limits;
mod native;
mod operations;
mod plan;
mod response;
mod syntax;
mod target;
mod types;
mod value_wire;
mod witness_artifacts;

use crate::host::private_json::wipe_json;
use crate::{ScalarType, Value, canonical_field, host, input_value, scalars, witness};
use anyhow::{Result, anyhow, bail, ensure};
use assertion::AuthoredAssertionFailure;
pub use budget::AccountedJson;
use budget::{
    AGGREGATE_MATERIALIZATION_ENTRY_OVERHEAD, AggregateBudget, AggregatePayload,
    MAX_COMPLETED_INPUT_BYTES, MAX_SESSION_AGGREGATE_BYTES, aggregate_json_charge,
    json_map_materialization_charge,
};
pub(crate) use budget::{AggregateReservation, CompletedInputMap};
use descriptor::{canonical_u64, field, list, raw_preflight, text};
pub use limits::{MAX_BYTES, MAX_STEPS};
pub(crate) use native::LedgerCall;
use native::{evaluate_native_guard, native_binding_version};
use operations::{
    BooleanOperation, FabArgumentKind, aggregate_bytes_value, boolean_operation, bytes_operation,
    curve_operation, evaluate_operation,
};
use plan::Plan;
pub use response::{Response, TypedProviderError, TypedResponse};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use syntax::{Block, Expr, ExprKind, Function, Stmt};
pub(crate) use target::AuthenticatedNativeTarget;
pub use target::InvocationTarget;
use types::{Type, parse_type, scalar_type};
pub use value_wire::contract_value_wire;
pub(crate) use witness_artifacts::validate_witness_artifacts;
use zeroize::Zeroize;

static NEXT_TYPED_REQUEST_ID: AtomicU64 = AtomicU64::new(1);

impl Type {
    fn coerce(&self, mut value: Tracked) -> Result<Tracked> {
        match self {
            Self::Unit => {
                ensure!(
                    value.value.is_none() && value.aggregate.is_none(),
                    "control value type mismatch"
                );
                value.known = Some(None);
            }
            Self::Scalar(ty) => {
                ensure!(value.aggregate.is_none(), "control value type mismatch");
                value.value = Some(
                    value
                        .value
                        .take()
                        .ok_or_else(|| anyhow!("control scalar required"))?
                        .cast(ty)?,
                );
                value.known = known_cast(self, value.known.take());
            }
            Self::Aggregate(token) => {
                ensure!(value.value.is_none(), "control value type mismatch");
                let aggregate = value
                    .aggregate
                    .as_mut()
                    .ok_or_else(|| anyhow!("control aggregate required"))?;
                ensure!(&aggregate.token == token, "control aggregate type mismatch");
                value.known = None;
            }
        }
        Ok(value)
    }
}

fn native_leaf(input_types: &BTreeMap<String, String>, name: &str, value: Json) -> Result<Json> {
    let input_type = input_types
        .get(name)
        .ok_or_else(|| anyhow!("unknown native circuit input"))?;
    if input_type == "Native" {
        match value {
            Json::Bool(value) => Ok(Json::String(if value { "1" } else { "0" }.into())),
            Json::String(_) => Ok(value),
            _ => bail!("native circuit input is not a canonical field value"),
        }
    } else {
        Ok(value)
    }
}

// Unknown is distinct from known unit. Constants never invoke host effects.
type Known = Option<Option<Value>>;
type Constants = BTreeMap<String, Known>;
fn known_bool(value: &Known) -> Option<bool> {
    match value {
        Some(Some(Value::Bool(v))) => Some(*v),
        _ => None,
    }
}
fn known_cast(ty: &Type, value: Known) -> Known {
    match (ty, value) {
        (_, None) => None,
        (Type::Unit, Some(None)) => Some(None),
        (Type::Scalar(ty), Some(Some(value))) => value.cast(ty).ok().map(Some),
        _ => None,
    }
}
fn known_merge(values: Vec<Known>) -> Known {
    let mut it = values.into_iter();
    let first = it.next()?;
    if it.all(|v| v == first) { first } else { None }
}
fn known_environment(env: &Env) -> Constants {
    env.iter()
        .map(|(n, v)| (n.clone(), v.known.clone()))
        .collect()
}
fn arithmetic(op: &str, ty: &Type, a: Value, b: Value) -> Result<Value> {
    match scalar_type(ty)? {
        ScalarType::Native => {
            let a = a.cast(&ScalarType::Native)?.field_encoding()?;
            let b = b.cast(&ScalarType::Native)?.field_encoding()?;
            Ok(Value::Native(match op {
                "add" => a + b,
                "sub" => a - b,
                _ => a * b,
            }))
        }
        ScalarType::UInt(m) => scalars::unsigned_arithmetic(
            match op {
                "add" => scalars::UnsignedOp::Add,
                "sub" => scalars::UnsignedOp::Sub,
                _ => scalars::UnsignedOp::Mul,
            },
            a,
            b,
            &m.to_str_radix(10),
        ),
        _ => bail!("control arithmetic type"),
    }
}
struct AbstractFlow {
    returns: Vec<Known>,
    falls: bool,
}
struct Abstractor<'a> {
    functions: &'a BTreeMap<String, Arc<Function>>,
    fuel: &'a mut usize,
}
impl Abstractor<'_> {
    fn tick(&mut self) -> Result<()> {
        ensure!(*self.fuel > 0, "control abstract analysis fuel");
        *self.fuel -= 1;
        Ok(())
    }
    fn expression(&mut self, expr: &Expr, env: &Constants) -> Result<Known> {
        self.tick()?;
        Ok(match &expr.kind {
            ExprKind::Unit => Some(None),
            ExprKind::Literal(v) => Some(Some(v.clone())),
            ExprKind::Ref(n) => env.get(n).cloned().unwrap_or(None),
            ExprKind::Cast(x) => known_cast(&expr.ty, self.expression(x, env)?),
            ExprKind::Disclose(x) => self.expression(x, env)?,
            ExprKind::Binary(op, a, b) => {
                let a = self.expression(a, env)?;
                let b = self.expression(b, env)?;
                match (a, b) {
                    (Some(Some(a)), Some(Some(b))) => arithmetic(op, &expr.ty, a, b).ok().map(Some),
                    _ => None,
                }
            }
            ExprKind::BoolAnd(a, b) | ExprKind::BoolOr(a, b) | ExprKind::BoolXor(a, b) => {
                let a = self.expression(a, env)?;
                let b = self.expression(b, env)?;
                match (known_bool(&a), known_bool(&b)) {
                    (Some(a), Some(b)) => Some(Some(Value::Bool(match &expr.kind {
                        ExprKind::BoolAnd(_, _) => a && b,
                        ExprKind::BoolOr(_, _) => a || b,
                        ExprKind::BoolXor(_, _) => a != b,
                        _ => false,
                    }))),
                    _ => None,
                }
            }
            ExprKind::Ult(a, b) => match (self.expression(a, env)?, self.expression(b, env)?) {
                (Some(Some(a)), Some(Some(b))) => Some(Some(crate::unsigned_less_than(&a, &b)?)),
                _ => None,
            },
            ExprKind::Eq(ty, a, b) => {
                let a = known_cast(ty, self.expression(a, env)?);
                let b = known_cast(ty, self.expression(b, env)?);
                match (a, b) {
                    (Some(a), Some(b)) => Some(Some(Value::Bool(a == b))),
                    _ => None,
                }
            }
            ExprKind::And(a, b) | ExprKind::Or(a, b) => {
                let or = matches!(expr.kind, ExprKind::Or(_, _));
                let a = self.expression(a, env)?;
                match known_bool(&a) {
                    Some(v) if v == or => Some(Some(Value::Bool(or))),
                    Some(_) => self.expression(b, env)?,
                    None => {
                        let b = self.expression(b, env)?;
                        if known_bool(&b) == Some(or) {
                            Some(Some(Value::Bool(or)))
                        } else {
                            None
                        }
                    }
                }
            }
            ExprKind::If(c, a, b) | ExprKind::Select(c, a, b) => {
                let c = self.expression(c, env)?;
                match known_bool(&c) {
                    Some(v) => known_cast(&expr.ty, self.expression(if v { a } else { b }, env)?),
                    None => known_merge(vec![
                        known_cast(&expr.ty, self.expression(a, env)?),
                        known_cast(&expr.ty, self.expression(b, env)?),
                    ]),
                }
            }
            ExprKind::Call(id, args) => {
                let f = self.functions[id].clone();
                let mut local = BTreeMap::new();
                for ((n, t), a) in f.signature.parameters.iter().zip(args) {
                    local.insert(n.clone(), known_cast(t, self.expression(a, env)?));
                }
                let mut flow = self.body(&f.body, &local, &f.signature.result)?;
                if flow.falls {
                    flow.returns.push(Some(None));
                }
                known_merge(flow.returns)
            }
            ExprKind::Witness(_)
            | ExprKind::WitnessCall { .. }
            | ExprKind::Composite { .. }
            | ExprKind::Project { .. }
            | ExprKind::Index { .. }
            | ExprKind::Hash(_, _, _)
            | ExprKind::Curve(_, _)
            | ExprKind::Bytes(_, _)
            | ExprKind::FabOperation { .. } => None,
            ExprKind::ForeignEncodedField(value, _) => {
                let _ = self.expression(value, env)?;
                None
            }
        })
    }
    fn body(&mut self, body: &Block, initial: &Constants, result: &Type) -> Result<AbstractFlow> {
        let mut env = initial.clone();
        let mut flow = AbstractFlow {
            returns: vec![],
            falls: true,
        };
        for stmt in &body.statements {
            if !flow.falls {
                break;
            }
            self.tick()?;
            match stmt {
                Stmt::Bind(n, t, x) => {
                    let value = known_cast(t, self.expression(x, &env)?);
                    env.insert(n.clone(), value);
                }
                Stmt::Return(x) => {
                    let value = match x {
                        Some(x) => self.expression(x, &env)?,
                        None => Some(None),
                    };
                    flow.returns.push(known_cast(result, value));
                    flow.falls = false;
                }
                Stmt::If(c, yes, no) => {
                    let condition = self.expression(c, &env)?;
                    let branches = match known_bool(&condition) {
                        Some(true) => vec![yes],
                        Some(false) => vec![no],
                        None => vec![yes, no],
                    };
                    let mut falls = false;
                    for branch in branches {
                        let inner = self.body(branch, &env, result)?;
                        falls |= inner.falls;
                        flow.returns.extend(inner.returns);
                    }
                    flow.falls = falls;
                }
                Stmt::Evaluate(_) | Stmt::Assert(_, _) | Stmt::Stage(_, _, _, _) => {}
            }
        }
        Ok(flow)
    }
}

#[derive(Clone)]
struct Tracked {
    value: Option<Value>,
    aggregate: Option<AggregateValue>,
    taint: bool,
    control_taint: bool,
    leaf_taints: Arc<Vec<bool>>,
    known: Known,
}
#[derive(Clone)]
struct AggregateValue {
    token: String,
    payload: Arc<AggregatePayload>,
}
impl Tracked {
    fn unit() -> Self {
        Self {
            value: None,
            aggregate: None,
            taint: false,
            control_taint: false,
            leaf_taints: Arc::new(vec![]),
            known: Some(None),
        }
    }
    fn scalar(value: Value, taint: bool) -> Self {
        let known = if taint {
            None
        } else {
            Some(Some(value.clone()))
        };
        Self {
            value: Some(value),
            aggregate: None,
            taint,
            control_taint: false,
            leaf_taints: Arc::new(vec![]),
            known,
        }
    }
    fn aggregate(
        token: String,
        payload: Arc<AggregatePayload>,
        leaf_taints: Vec<bool>,
        control_taint: bool,
    ) -> Self {
        Self {
            value: None,
            aggregate: Some(AggregateValue { token, payload }),
            taint: false,
            control_taint,
            leaf_taints: Arc::new(leaf_taints),
            known: None,
        }
    }
    fn is_tainted(&self) -> bool {
        self.taint || self.control_taint || self.leaf_taints.iter().any(|taint| *taint)
    }
    fn add_control_taint(&mut self, taint: bool) {
        self.control_taint |= taint;
        if taint {
            self.known = None;
        }
    }
    fn disclose(&mut self) {
        self.taint = false;
        self.control_taint = false;
        Arc::make_mut(&mut self.leaf_taints).fill(false);
        self.known = if self.aggregate.is_some() {
            None
        } else {
            Some(self.value.clone())
        };
    }
    fn public_json(&self) -> Json {
        self.value
            .as_ref()
            .map(Value::public_json)
            .or_else(|| {
                self.aggregate
                    .as_ref()
                    .map(|value| value.payload.value.clone())
            })
            .unwrap_or(Json::Null)
    }
    fn canonical_json(&self, ty: &Type) -> Result<Json> {
        match ty {
            Type::Unit => Ok(json!({"kind":"unit"})),
            Type::Scalar(_) => self
                .value
                .as_ref()
                .map(Value::public_json)
                .ok_or_else(|| anyhow!("control scalar required")),
            Type::Aggregate(token) => {
                let aggregate = self
                    .aggregate
                    .as_ref()
                    .ok_or_else(|| anyhow!("control aggregate required"))?;
                ensure!(&aggregate.token == token, "control aggregate type mismatch");
                Ok(aggregate.payload.value.clone())
            }
        }
    }
    fn materialization_charge(&self, key_bytes: usize) -> Result<usize> {
        let value_charge = self
            .aggregate
            .as_ref()
            .map(|value| value.payload.charge)
            .unwrap_or(0);
        value_charge
            .checked_add(
                key_bytes
                    .checked_mul(2)
                    .ok_or_else(|| anyhow!("control materialization size overflow"))?,
            )
            .and_then(|charge| charge.checked_add(AGGREGATE_MATERIALIZATION_ENTRY_OVERHEAD))
            .ok_or_else(|| anyhow!("control materialization size overflow"))
    }
    fn boolean(&self) -> Result<bool> {
        match self.value {
            Some(Value::Bool(b)) => Ok(b),
            _ => bail!("control Boolean required"),
        }
    }
}
fn reserve_witness_arguments(
    budget: &Arc<AggregateBudget>,
    values: &[Tracked],
    parameters: &[witness::Parameter],
) -> Result<AggregateReservation> {
    ensure!(
        values.len() == parameters.len(),
        "typed witness argument count"
    );
    let mut charge = 0usize;
    for (value, parameter) in values.iter().zip(parameters) {
        charge = charge
            .checked_add(value.materialization_charge(parameter.name.len())?)
            .ok_or_else(|| anyhow!("typed witness argument size overflow"))?;
        ensure!(
            charge <= MAX_BYTES,
            "typed witness argument materialization limit exceeded"
        );
    }
    AggregateReservation::new(budget, charge)
}
fn tracked_from_json(
    registry: &witness::Registry,
    token: &str,
    value: &Json,
    private: bool,
    aggregate_budget: &Arc<AggregateBudget>,
) -> Result<Tracked> {
    match parse_type(token, registry)? {
        Type::Unit => {
            registry.validate(token, value)?;
            let mut tracked = Tracked::unit();
            tracked.control_taint = private;
            Ok(tracked)
        }
        Type::Scalar(_) => {
            registry.validate(token, value)?;
            Ok(Tracked::scalar(input_value(token, value)?, private))
        }
        Type::Aggregate(aggregate_token) => {
            let payload = AggregatePayload::from_borrowed(value, aggregate_budget)?;
            let leaves = registry.flatten_leaves(token, &payload.value)?;
            Ok(Tracked::aggregate(
                aggregate_token,
                payload,
                vec![private; leaves.len()],
                private && leaves.is_empty(),
            ))
        }
    }
}
type Env = Arc<BTreeMap<String, Tracked>>;
enum Task {
    Eval(Arc<Expr>, Env),
    Unary(Type, bool),
    Merge(Type, bool),
    Binary(String, Type),
    Boolean(BooleanOperation),
    Ult,
    Eq(Type),
    Hash(String),
    Curve(String, usize),
    ForeignEncodedField(usize),
    Bytes(String, usize),
    FabOperation(
        Vec<ScalarType>,
        ScalarType,
        crate::Expr,
        Vec<FabArgumentKind>,
    ),
    EagerSelect(Type),
    Choose(Arc<Expr>, Arc<Expr>, Type, Env, Arc<Expr>),
    Short(bool, Arc<Expr>, Env),
    Args(String, Vec<Arc<Expr>>, usize, Vec<Tracked>, Env),
    ArgValue(String, Vec<Arc<Expr>>, usize, Vec<Tracked>, Env),
    Body(Arc<Block>, usize, Env, bool, Type),
    Bind(String, Type, Arc<Block>, usize, Env, bool, Type, Arc<Expr>),
    Discard,
    Assert(Option<AuthoredAssertionFailure>),
    Return(Type, bool),
    Boundary(Type, bool, Option<String>),
    Finish,
    Branch(
        Arc<Block>,
        Arc<Block>,
        Arc<Block>,
        usize,
        Env,
        bool,
        Type,
        Arc<Expr>,
    ),
    Stage(String, String, String),
    WitnessArgs(String, String, Vec<Arc<Expr>>, usize, Vec<Tracked>, Env),
    WitnessArgValue(String, String, Vec<Arc<Expr>>, usize, Vec<Tracked>, Env),
    Composite(String, Vec<Arc<Expr>>, usize, Vec<Tracked>, Env),
    CompositeValue(String, Vec<Arc<Expr>>, usize, Vec<Tracked>, Env),
    Project(witness::Projection, String),
    Index(String),
}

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
pub(crate) struct CompletedInvocation {
    pub context_id: u64,
    pub inputs: CompletedInputMap,
    pub runtime: host::Runtime,
}
impl Session {
    pub fn from_json(
        plan: Json,
        inputs: BTreeMap<String, Json>,
        context: host::Context,
    ) -> Result<Self> {
        Self::from_json_with_binding_sha256(plan, inputs, context, None)
    }
    pub fn from_json_with_binding_sha256(
        plan: Json,
        inputs: BTreeMap<String, Json>,
        context: host::Context,
        expected_binding_sha256: Option<&str>,
    ) -> Result<Self> {
        Self::from_json_with_invocation_target(plan, inputs, context, expected_binding_sha256, None)
    }
    pub fn from_json_with_invocation_target(
        plan: Json,
        inputs: BTreeMap<String, Json>,
        context: host::Context,
        expected_binding_sha256: Option<&str>,
        invocation_target: Option<InvocationTarget>,
    ) -> Result<Self> {
        raw_preflight(&plan)?;
        ensure!(
            serde_json::to_vec(&plan)?.len() <= MAX_BYTES,
            "control plan byte limit"
        );
        let source_plan = plan.clone();
        let plan = Plan::parse(&plan, expected_binding_sha256)?;
        let host_target = if plan.schema_version == 2 && plan.mode.as_deref() == Some("native") {
            let target = invocation_target
                .as_ref()
                .ok_or_else(|| anyhow!("native witness invocation target required"))?;
            target.validate()?;
            let binding_target = field(
                plan.binding
                    .as_ref()
                    .ok_or_else(|| anyhow!("missing native witness binding"))?,
                "target",
            )?;
            if text(binding_target, "kind")? == "entrypoint" {
                ensure!(
                    text(binding_target, "entrypoint")? == target.entrypoint,
                    "native witness invocation entrypoint mismatch"
                );
            } else {
                ensure!(
                    text(binding_target, "kind")? == "standalone",
                    "invalid native witness target"
                );
                ensure!(
                    target.entrypoint == plan.name,
                    "standalone witness source identity mismatch"
                );
            }
            (target.contract_address.clone(), target.entrypoint.clone())
        } else {
            ensure!(
                invocation_target.is_none(),
                "invocation target is restricted to native witness plans"
            );
            (plan.name.clone(), plan.entry.clone())
        };
        let aggregate_budget = AggregateBudget::new(MAX_SESSION_AGGREGATE_BYTES);
        let mut source_inputs = SecretInputs(inputs, Arc::clone(&aggregate_budget), 0);
        let source_input_charge = plan
            .inputs
            .iter()
            .try_fold(0usize, |total, (name, ty, _)| {
                let Type::Aggregate(_) = parse_type(ty, &plan.registry)? else {
                    return Ok(total);
                };
                let value = source_inputs
                    .0
                    .get(name)
                    .ok_or_else(|| anyhow!("missing control input"))?;
                let charge = aggregate_json_charge(
                    value,
                    aggregate_budget.node_limit,
                    aggregate_budget.per_value_limit,
                )?;
                total
                    .checked_add(charge)
                    .ok_or_else(|| anyhow!("control aggregate input size overflow"))
            })?;
        aggregate_budget.reserve(source_input_charge)?;
        source_inputs.2 = source_input_charge;
        ensure!(
            source_inputs.0.len() == plan.inputs.len(),
            "control input schema mismatch"
        );
        let host = if plan.schema_version == 1 {
            ensure!(
                plan.witnesses
                    .keys()
                    .all(|n| context.providers.iter().any(|p| &p.input == n)),
                "control witness requires registered provider"
            );
            host::Runtime::new(
                context,
                &plan.witnesses,
                plan.name.clone(),
                plan.entry.clone(),
            )?
        } else {
            let ledger_witnesses = plan
                .ledger_calls
                .keys()
                .map(|ordinal| {
                    plan.bound_calls
                        .get(*ordinal)
                        .and_then(|call| call.get("name"))
                        .and_then(Json::as_str)
                        .map(str::to_owned)
                        .ok_or_else(|| anyhow!("missing bound native ledger witness"))
                })
                .collect::<Result<BTreeSet<_>>>()?;
            let private_inputs = plan
                .signatures
                .keys()
                .filter(|name| !ledger_witnesses.contains(*name))
                .cloned()
                .collect::<Vec<_>>();
            let mut context = context;
            // Ledger witness slots come from the authenticated native cursor, never a host provider.
            context
                .providers
                .retain(|provider| !ledger_witnesses.contains(&provider.input));
            host::Runtime::new_typed(
                context,
                &private_inputs,
                host_target.0.clone(),
                host_target.1.clone(),
                &plan.registry,
            )?
        };
        let signature = &plan.functions[&plan.entry].signature;
        let mut env = BTreeMap::new();
        for ((input, ty, private), (parameter, target)) in
            plan.inputs.iter().zip(&signature.parameters)
        {
            let raw = source_inputs
                .0
                .get(input)
                .ok_or_else(|| anyhow!("missing control input"))?;
            let parsed = parse_type(ty, &plan.registry)?;
            let value = match parsed {
                Type::Unit => {
                    plan.registry.validate(ty, raw)?;
                    let mut value = Tracked::unit();
                    value.control_taint = *private;
                    value
                }
                Type::Scalar(_) => Tracked::scalar(input_value(ty, raw)?, *private),
                Type::Aggregate(token) => {
                    plan.registry.validate(ty, raw)?;
                    let leaf_values = plan.registry.flatten_leaves(ty, raw)?;
                    Tracked::aggregate(
                        token,
                        AggregatePayload::from_borrowed(raw, &aggregate_budget)?,
                        vec![*private; leaf_values.len()],
                        *private && leaf_values.is_empty(),
                    )
                }
            };
            env.insert(parameter.clone(), target.coerce(value)?);
        }
        let function = &plan.functions[&plan.entry];
        let function_path = vec![plan.entry.clone()];
        let tasks = vec![
            Task::Finish,
            Task::Boundary(signature.result.clone(), false, None),
            Task::Body(
                function.body.clone(),
                0,
                Arc::new(env),
                false,
                signature.result.clone(),
            ),
        ];
        let remaining = plan.max_steps;
        Ok(Self {
            plan,
            source_plan,
            invocation_target,
            native_target_context_id: None,
            host: Some(host),
            tasks,
            values: vec![],
            pending: None,
            phase: Phase::Ready,
            next_id: 0,
            remaining,
            trace: vec![],
            invocation_writes: BTreeMap::new(),
            completed_phase_reservation: None,
            continuation_taint: false,
            function_path,
            witness_records: Vec::new(),
            bound_call_cursor: 0,
            native_guard_values: None,
            native_guard_reservations: Vec::new(),
            source_inputs,
            aggregate_budget,
            invocation_write_reservations: BTreeMap::new(),
            completed_result_charge: None,
            runtime_consumed: false,
        })
    }
    pub(crate) fn from_authenticated_native_target(
        control_plan_bytes: &[u8],
        inputs: BTreeMap<String, Json>,
        context: host::Context,
        target: AuthenticatedNativeTarget,
    ) -> Result<Self> {
        ensure!(target.context_id != 0, "invalid native target context id");
        ensure!(
            control_plan_bytes == target.control_plan_bytes,
            "control plan bytes differ from authenticated bundle"
        );
        let control_plan: Json = serde_json::from_slice(control_plan_bytes)?;
        ensure!(
            control_plan == target.control_plan,
            "control plan differs from authenticated bundle"
        );
        let binding_sha256 = hex::encode(Sha256::digest(&target.binding_bytes));
        let invocation_target = InvocationTarget {
            contract_address: target.contract_address,
            entrypoint: target.entrypoint,
        };
        let mut session = Self::from_json_with_invocation_target(
            control_plan,
            inputs,
            context,
            Some(&binding_sha256),
            Some(invocation_target),
        )?;
        session.validate_public_witness_artifacts(
            &target.control_plan,
            &target.binding_bytes,
            &target.relation,
        )?;
        session.native_target_context_id = Some(target.context_id);
        Ok(session)
    }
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
    pub(crate) fn peek_completed_invocation(
        &self,
        context_id: u64,
        target: &str,
        entrypoint: &str,
        control_plan: &Json,
        binding_bytes: &[u8],
        actual_relation: &Json,
    ) -> Result<CompletedInputMap> {
        self.validate_frozen_target(context_id, target, entrypoint)?;
        self.validate_public_witness_artifacts(control_plan, binding_bytes, actual_relation)?;
        self.completed_native_inputs(actual_relation)
    }
    #[expect(
        clippy::too_many_arguments,
        reason = "Check each supplied invocation field against its independent binding"
    )]
    pub(crate) fn take_completed_invocation(
        &mut self,
        context_id: u64,
        control_plan: &Json,
        binding_bytes: &[u8],
        actual_relation: &Json,
        expected_inputs: &CompletedInputMap,
        target: &str,
        entrypoint: &str,
    ) -> Result<CompletedInvocation> {
        self.validate_frozen_target(context_id, target, entrypoint)?;
        self.validate_public_witness_artifacts(control_plan, binding_bytes, actual_relation)?;
        let inputs = self.completed_native_inputs(actual_relation)?;
        ensure!(
            inputs.values == expected_inputs.values,
            "native witness input map changed after proof preparation"
        );
        let runtime = self.take_completed_host_runtime(actual_relation, target, entrypoint)?;
        Ok(CompletedInvocation {
            context_id,
            inputs,
            runtime,
        })
    }
    fn validate_frozen_target(
        &self,
        context_id: u64,
        target: &str,
        entrypoint: &str,
    ) -> Result<()> {
        ensure!(
            self.native_target_context_id == Some(context_id),
            "native target context mismatch"
        );
        let frozen = self
            .invocation_target
            .as_ref()
            .ok_or_else(|| anyhow!("missing frozen native invocation target"))?;
        ensure!(
            target == frozen.contract_address && entrypoint == frozen.entrypoint,
            "native witness invocation target changed"
        );
        Ok(())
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
    fn native_source_values(&self, binding: &Json) -> Result<BTreeMap<String, Json>> {
        let mut circuit_values = BTreeMap::new();
        for input_binding in list(binding, "inputBindings")? {
            let source_name = text(input_binding, "name")?;
            let source_type = text(input_binding, "type")?;
            let source_value = self
                .source_inputs
                .0
                .get(source_name)
                .ok_or_else(|| anyhow!("missing native source input"))?;
            let leaves = self
                .plan
                .registry
                .flatten_leaves(source_type, source_value)?;
            let output_names = list(input_binding, "inputs")?;
            ensure!(
                leaves.len() == output_names.len(),
                "native source input binding mismatch"
            );
            for (name, value) in output_names.iter().zip(leaves) {
                let name = name
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid native source input name"))?;
                ensure!(
                    circuit_values
                        .insert(
                            name.to_owned(),
                            native_leaf(&self.plan.native_input_types, name, value)?,
                        )
                        .is_none(),
                    "duplicate native circuit input value"
                );
            }
        }
        Ok(circuit_values)
    }
    fn ensure_native_guard_values(&mut self) -> Result<()> {
        if self.native_guard_values.is_some() {
            return Ok(());
        }
        let binding = self
            .plan
            .binding
            .as_ref()
            .ok_or_else(|| anyhow!("missing native witness binding"))?;
        let circuit_values = self.native_source_values(binding)?;
        let reservation = AggregateReservation::new(
            &self.aggregate_budget,
            json_map_materialization_charge(&circuit_values)?,
        )?;
        self.native_guard_reservations.push(reservation);
        self.native_guard_values = Some(circuit_values);
        Ok(())
    }
    pub(crate) fn partial_native_inputs(&mut self) -> Result<CompletedInputMap> {
        ensure!(
            self.native_target_context_id.is_some()
                && self.has_ledger_calls()
                && self.guarded_native_binding()
                && !matches!(self.phase, Phase::Failed(_) | Phase::Cancelled),
            "partial native inputs require an authenticated ledger witness invocation"
        );
        self.ensure_native_guard_values()?;
        let values = self
            .native_guard_values
            .as_ref()
            .ok_or_else(|| anyhow!("missing partial native input prefix"))?;
        let reservation = AggregateReservation::new(
            &self.aggregate_budget,
            json_map_materialization_charge(values)?,
        )?;
        Ok(CompletedInputMap {
            values: values.clone(),
            reservation,
        })
    }
    fn native_call_values(
        &self,
        ordinal: usize,
        value: Option<&Json>,
    ) -> Result<BTreeMap<String, Json>> {
        let call = self
            .plan
            .bound_calls
            .get(ordinal)
            .ok_or_else(|| anyhow!("missing native witness call binding"))?;
        let result_type = text(call, "resultType")?;
        let ty = parse_type(result_type, &self.plan.registry)?;
        let leaf_types = match &ty {
            Type::Unit => Vec::new(),
            Type::Scalar(_) => vec![result_type.to_owned()],
            Type::Aggregate(token) => self.plan.registry.leaf_types(token)?,
        };
        let leaves = match value {
            Some(value) => self.plan.registry.flatten_leaves(result_type, value)?,
            None => leaf_types
                .iter()
                .map(|ty| crate::inactive_read_value(ty).map(|value| value.public_json()))
                .collect::<Result<Vec<_>>>()?,
        };
        let output_names = list(call, "inputs")?;
        ensure!(
            leaves.len() == output_names.len() && leaves.len() == leaf_types.len(),
            "native witness result binding mismatch"
        );
        output_names
            .iter()
            .zip(leaves)
            .map(|(name, value)| {
                let name = name
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid native witness input name"))?;
                Ok((
                    name.to_owned(),
                    native_leaf(&self.plan.native_input_types, name, value)?,
                ))
            })
            .collect()
    }
    fn prepare_native_guard_additions(
        &self,
        ordinal: usize,
        value: Option<&Json>,
    ) -> Result<(BTreeMap<String, Json>, Option<AggregateReservation>)> {
        let additions = self.native_call_values(ordinal, value)?;
        let current = self
            .native_guard_values
            .as_ref()
            .ok_or_else(|| anyhow!("missing native guard input prefix"))?;
        ensure!(
            additions.keys().all(|name| !current.contains_key(name)),
            "duplicate native circuit input value"
        );
        let reservation = if additions.is_empty() {
            None
        } else {
            Some(AggregateReservation::new(
                &self.aggregate_budget,
                json_map_materialization_charge(&additions)?,
            )?)
        };
        Ok((additions, reservation))
    }
    fn commit_native_guard_additions(
        &mut self,
        additions: BTreeMap<String, Json>,
        reservation: Option<AggregateReservation>,
    ) {
        if !additions.is_empty() {
            self.native_guard_values
                .as_mut()
                .expect("native guard prefix initialized")
                .extend(additions);
            self.native_guard_reservations
                .push(reservation.expect("native guard additions are charged"));
        }
    }
    fn next_native_active_call(&mut self) -> Result<Option<usize>> {
        if !self.guarded_native_binding() {
            return Ok((self.bound_call_cursor < self.plan.bound_calls.len())
                .then_some(self.bound_call_cursor));
        }
        self.ensure_native_guard_values()?;
        while self.bound_call_cursor < self.plan.bound_calls.len() {
            let ordinal = self.bound_call_cursor;
            let call = &self.plan.bound_calls[ordinal];
            let active = evaluate_native_guard(
                call,
                &self.plan.native_input_types,
                self.native_guard_values.as_ref().unwrap(),
            )?;
            if active {
                return Ok(Some(ordinal));
            }
            let (additions, reservation) = self.prepare_native_guard_additions(ordinal, None)?;
            self.commit_native_guard_additions(additions, reservation);
            self.bound_call_cursor += 1;
        }
        Ok(None)
    }
    fn consume_trailing_inactive_native_calls(&mut self) -> Result<()> {
        if self.next_native_active_call()?.is_some() {
            bail!("required native witness call was not executed");
        }
        Ok(())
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
    pub(crate) fn completed_native_inputs(
        &self,
        actual_relation: &Json,
    ) -> Result<CompletedInputMap> {
        ensure!(
            matches!(self.phase, Phase::Complete(_))
                && self.plan.schema_version == 2
                && self.plan.mode.as_deref() == Some("native")
                && !self.runtime_consumed,
            "native witness inputs require a completed bound execution"
        );
        ensure!(
            self.plan.native_relation.as_ref() == Some(actual_relation),
            "native witness relation mismatch"
        );
        ensure!(
            self.bound_call_cursor == self.plan.bound_calls.len()
                && (self.guarded_native_binding()
                    || self.witness_records.len() == self.plan.bound_calls.len()),
            "native witness call sequence is incomplete"
        );
        let binding = self
            .plan
            .binding
            .as_ref()
            .ok_or_else(|| anyhow!("missing native witness binding"))?;
        let input_descriptors = list(binding, "circuitInputs")?;
        let mut output_bytes = 0usize;
        for input in input_descriptors {
            let name = text(input, "name")?;
            let ty = text(input, "type")?;
            let input_charge = name
                .len()
                .checked_mul(2)
                .and_then(|bytes| bytes.checked_add(ty.len()))
                .and_then(|bytes| bytes.checked_add(256))
                .ok_or_else(|| anyhow!("native witness input map size overflow"))?;
            output_bytes = output_bytes
                .checked_add(input_charge)
                .ok_or_else(|| anyhow!("native witness input map size overflow"))?;
            ensure!(
                output_bytes <= MAX_COMPLETED_INPUT_BYTES,
                "native witness input map size limit exceeded"
            );
        }
        let transient_charge = output_bytes
            .checked_mul(2)
            .ok_or_else(|| anyhow!("native witness input map size overflow"))?;
        let transient_reservation =
            AggregateReservation::new(&self.aggregate_budget, transient_charge)?;
        let retained_reservation = AggregateReservation::new(&self.aggregate_budget, output_bytes)?;
        let circuit_input_types = &self.plan.native_input_types;
        let mut circuit_values = self.native_source_values(binding)?;
        let guarded_binding = self.guarded_native_binding();
        let mut previous_record_ordinal = None;
        for record in &self.witness_records {
            ensure!(
                record.invocation.ordinal < self.plan.bound_calls.len()
                    && previous_record_ordinal
                        .is_none_or(|previous| previous < record.invocation.ordinal),
                "native witness records are duplicated or reordered"
            );
            previous_record_ordinal = Some(record.invocation.ordinal);
        }
        let mut record_index = 0;
        for (index, call) in self.plan.bound_calls.iter().enumerate() {
            let record = self.witness_records.get(record_index);
            let active = if guarded_binding {
                evaluate_native_guard(call, circuit_input_types, &circuit_values)?
            } else {
                true
            };
            if !active {
                ensure!(
                    !record.is_some_and(|record| record.invocation.ordinal == index),
                    "native witness record exists for an inactive call"
                );
                for (name, value) in self.native_call_values(index, None)? {
                    ensure!(
                        circuit_values.insert(name, value).is_none(),
                        "duplicate native circuit input value"
                    );
                }
                continue;
            }
            let record = record.ok_or_else(|| anyhow!("required native witness record missing"))?;
            ensure!(
                record.invocation.ordinal == index
                    && text(call, "ordinal")? == index.to_string()
                    && text(call, "site")? == record.invocation.site
                    && text(call, "name")? == record.invocation.name
                    && list(call, "path")?
                        == &record
                            .invocation
                            .path
                            .iter()
                            .cloned()
                            .map(Json::String)
                            .collect::<Vec<_>>()
                    && text(call, "resultType")? == record.result_type,
                "native witness call binding mismatch"
            );
            for (name, value) in self.native_call_values(index, Some(record.value.as_json()))? {
                ensure!(
                    circuit_values.insert(name, value).is_none(),
                    "duplicate native circuit input value"
                );
            }
            record_index += 1;
        }
        ensure!(
            record_index == self.witness_records.len(),
            "native witness record ordinal is unknown"
        );
        let circuit_names = list(binding, "circuitInputs")?
            .iter()
            .map(|input| text(input, "name").map(str::to_owned))
            .collect::<Result<BTreeSet<_>>>()?;
        ensure!(
            circuit_values.len() == circuit_names.len()
                && circuit_values
                    .keys()
                    .all(|name| circuit_names.contains(name)),
            "native circuit input map is incomplete"
        );
        drop(transient_reservation);
        Ok(CompletedInputMap {
            values: circuit_values,
            reservation: retained_reservation,
        })
    }
    /// Private host handoff data. The caller must treat the returned circuit inputs and writes as secret.
    /// Compatibility API for callers that own the returned snapshot outside the session budget.
    /// Use `private_completion_accounted` when the caller needs the materialization charge to live
    /// with the returned private value.
    pub fn private_completion(&mut self, actual_relation: &Json) -> Result<Json> {
        Ok(self
            .private_completion_accounted(actual_relation)?
            .into_parts()
            .0)
    }
    /// Returns private completion data with both copy charges held until drop.
    pub fn private_completion_accounted(
        &mut self,
        actual_relation: &Json,
    ) -> Result<AccountedJson> {
        let inputs = self.completed_native_inputs(actual_relation)?;
        let input_reservation =
            AggregateReservation::new(&self.aggregate_budget, inputs.reservation.charge)?;
        let write_charge = json_map_materialization_charge(&self.invocation_writes)?;
        let write_reservation = AggregateReservation::new(&self.aggregate_budget, write_charge)?;
        let completion = json!({
            "protocolVersion": 2,
            "kind": "typed-witness-inputs",
            "circuitName": field(self.plan.binding.as_ref().unwrap(), "circuitName")?,
            "target": field(self.plan.binding.as_ref().unwrap(), "target")?,
            "inputs": inputs.values,
            "hostWrites": self.invocation_writes,
        });
        Ok(AccountedJson::new(
            completion,
            vec![input_reservation, write_reservation],
        ))
    }
    pub(crate) fn validate_constructor(&self, result: ScalarType) -> Result<()> {
        ensure!(
            self.plan
                .binding
                .as_ref()
                .is_some_and(|binding| binding["target"]["kind"] == "standalone")
                && self.plan.functions[&self.plan.entry].signature.result == Type::Scalar(result),
            "constructor requires a standalone scalar witness with matching result type"
        );
        Ok(())
    }

    /// The deployment address first exists after the constructor has run. Never
    /// rebind an entrypoint session or a session with incomplete source execution.
    pub(crate) fn finish_constructor(mut self, address: String) -> Result<host::Runtime> {
        let binding = self
            .plan
            .binding
            .as_ref()
            .ok_or_else(|| anyhow!("missing constructor binding"))?;
        ensure!(
            binding["target"]["kind"] == "standalone",
            "invalid constructor target"
        );
        self.completed_native_inputs(&binding["nativeRelation"])?;
        let mut runtime = self
            .host
            .take()
            .ok_or_else(|| anyhow!("missing constructor host"))?;
        runtime.finish_constructor(address)?;
        Ok(runtime)
    }

    pub(crate) fn take_completed_host_runtime(
        &mut self,
        actual_relation: &Json,
        target: &str,
        entrypoint: &str,
    ) -> Result<host::Runtime> {
        ensure!(
            self.plan.native_relation.as_ref() == Some(actual_relation),
            "native witness relation mismatch"
        );
        let binding = self
            .plan
            .binding
            .as_ref()
            .ok_or_else(|| anyhow!("missing native witness binding"))?;
        let frozen = self
            .invocation_target
            .as_ref()
            .ok_or_else(|| anyhow!("missing frozen native invocation target"))?;
        ensure!(
            target == frozen.contract_address && entrypoint == frozen.entrypoint,
            "native witness invocation target changed"
        );
        ensure!(
            text(field(binding, "target")?, "kind")? == "entrypoint"
                && text(field(binding, "target")?, "entrypoint")? == entrypoint,
            "native witness entrypoint mismatch"
        );
        let runtime = self
            .host
            .as_mut()
            .ok_or_else(|| anyhow!("native witness runtime already consumed"))?;
        ensure!(
            runtime.has_target(target, entrypoint),
            "native witness runtime target changed"
        );
        runtime.execution_finished(true)?;
        let runtime = self
            .host
            .take()
            .ok_or_else(|| anyhow!("native witness runtime already consumed"))?;
        self.runtime_consumed = true;
        for value in self.source_inputs.0.values_mut() {
            wipe_json(value);
        }
        self.witness_records.clear();
        self.clear_native_guard_values();
        Ok(runtime)
    }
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

impl Drop for Session {
    fn drop(&mut self) {
        self.clear_writes();
        self.clear_native_guard_values();
    }
}

#[cfg(test)]
mod aggregate_budget_tests {
    use super::{AggregateBudget, AggregatePayload, Tracked, reserve_witness_arguments};
    use serde_json::json;
    use std::sync::Arc;

    #[test]
    fn aggregate_aliases_share_one_retained_payload_charge() {
        let budget = AggregateBudget::with_limits(512, 512, 16);
        let value = json!({"kind":"struct","fields":{"secret":"987654321"}});
        let payload = AggregatePayload::from_borrowed(&value, &budget).unwrap();
        let charged = budget.used.load(std::sync::atomic::Ordering::Acquire);
        assert!(charged > 0);
        let alias = Arc::clone(&payload);
        drop(payload);
        assert_eq!(
            budget.used.load(std::sync::atomic::Ordering::Acquire),
            charged
        );
        drop(alias);
        assert_eq!(budget.used.load(std::sync::atomic::Ordering::Acquire), 0);
    }

    #[test]
    fn aggregate_node_and_storage_caps_reject_before_retaining_values() {
        let node_budget = AggregateBudget::with_limits(4096, 4096, 2);
        let too_many_nodes = json!([{"value":0}]);
        crate::refusal::refused(
            AggregatePayload::from_borrowed(&too_many_nodes, &node_budget),
            "control aggregate JSON node limit exceeded",
        );
        assert_eq!(
            node_budget.used.load(std::sync::atomic::Ordering::Acquire),
            0
        );

        let storage_budget = AggregateBudget::with_limits(4096, 96, 16);
        let too_large = json!({"value":"a string larger than the configured test storage bound"});
        crate::refusal::refused(
            AggregatePayload::from_borrowed(&too_large, &storage_budget),
            "control aggregate value limit exceeded",
        );
        assert_eq!(
            storage_budget
                .used
                .load(std::sync::atomic::Ordering::Acquire),
            0
        );
    }

    #[test]
    fn aliased_witness_arguments_reserve_total_copy_charge_before_materialization() {
        let budget = AggregateBudget::with_limits(512, 512, 16);
        let value = json!({"kind":"struct","fields":{"secret":"123456789"}});
        let payload = AggregatePayload::from_borrowed(&value, &budget).unwrap();
        let tracked = Tracked::aggregate("Aggregate:Claim".into(), payload, vec![false], false);
        let values = vec![tracked.clone(), tracked];
        let parameters = vec![
            crate::witness::Parameter {
                name: "left".into(),
                type_token: "Aggregate:Claim".into(),
            },
            crate::witness::Parameter {
                name: "right".into(),
                type_token: "Aggregate:Claim".into(),
            },
        ];
        let before = budget.used.load(std::sync::atomic::Ordering::Acquire);
        crate::refusal::refused(
            reserve_witness_arguments(&budget, &values, &parameters),
            "control aggregate value budget exceeded",
        );
        assert_eq!(
            budget.used.load(std::sync::atomic::Ordering::Acquire),
            before
        );
    }
}

#[cfg(test)]
mod completed_invocation_tests {
    use crate::refusal::refused;
    mod guarded_journal;

    use super::{AuthenticatedNativeTarget, InvocationTarget, ScalarType, Session, TypedResponse};
    use crate::{control::Plan, host};
    use serde_json::{Value as Json, json};
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::atomic::Ordering;

    const SOURCE_PLAN: &str = include_str!(
        "../tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim.witness.control.json"
    );
    const PAIR_PLAN: &str = include_str!(
        "../tests/fixtures/witness/321/TypedWitness.PairWitness.claim.witness.control.json"
    );

    fn source_context(plan: &Plan, attempt_id: &str) -> host::Context {
        let mut operations = BTreeMap::<String, host::Operation>::new();
        let mut providers = Vec::new();
        let mut capability_map = BTreeMap::<String, (String, BTreeSet<String>)>::new();
        for signature in plan.signatures.values() {
            let mut argument_schema = signature
                .parameters
                .iter()
                .map(|parameter| (parameter.name.clone(), parameter.type_token.clone()))
                .collect::<BTreeMap<_, _>>();
            if signature.operation == host::READ {
                argument_schema.insert("key".into(), "Key".into());
            }
            operations.insert(
                signature.operation.clone(),
                host::Operation {
                    operation: signature.operation.clone(),
                    argument_schema,
                    result_schema: signature.result_type.clone(),
                },
            );
            let prefix = signature
                .private_key
                .as_deref()
                .map(|key| {
                    format!(
                        "{}/",
                        key.rsplit_once('/').map(|(root, _)| root).unwrap_or(key)
                    )
                })
                .unwrap_or_else(|| "lookup/".into());
            let entry = capability_map
                .entry(signature.capability.clone())
                .or_insert_with(|| (prefix.clone(), BTreeSet::new()));
            assert_eq!(entry.0, prefix);
            entry.1.insert(signature.operation.clone());
            if signature.private_key.is_some() {
                entry.1.insert(host::STAGE.into());
            }
            providers.push(host::Provider {
                input: signature.name.clone(),
                operation: signature.operation.clone(),
                capability: signature.capability.clone(),
                arguments: signature
                    .private_key
                    .as_ref()
                    .map(|key| BTreeMap::from([("key".into(), json!(key))]))
                    .unwrap_or_default(),
            });
        }
        capability_map
            .entry("commit".into())
            .or_insert_with(|| ("cache/".into(), BTreeSet::new()))
            .1
            .insert(host::CAS.into());
        capability_map
            .entry("private".into())
            .or_insert_with(|| ("cache/".into(), BTreeSet::new()))
            .1
            .insert(host::STAGE.into());
        let capabilities = capability_map
            .into_iter()
            .map(|(id, (key_prefix, operations))| host::Capability {
                id,
                namespace: "noctium".into(),
                key_prefix,
                operations: operations.into_iter().collect(),
            })
            .collect();
        host::Context {
            protocol_version: 1,
            namespace: "noctium".into(),
            base_revision: "fixture-r0".into(),
            attempt_id: attempt_id.into(),
            capabilities,
            operations: operations.into_values().collect(),
            providers,
            commit_capability: "commit".into(),
            limits: host::Limits::default(),
        }
    }

    fn complete_source(session: &mut Session, attempt_id: &str) {
        for _ in 0..64 {
            let status = session.advance().unwrap();
            if status["status"] == "completed" {
                return;
            }
            assert_eq!(status["status"], "need_host");
            let request = &status["request"];
            let value = match request["name"].as_str().unwrap() {
                "cache" => {
                    session.private_request().unwrap()["invocationWrites"]["cache/last"]["value"]
                        .clone()
                }
                "lookup" => json!("14"),
                other => panic!("unexpected provider {other}"),
            };
            session
                .resume_typed(scalar_response(request, attempt_id, Some(value)))
                .unwrap();
        }
        panic!("control source call sequence exceeded test bound");
    }

    fn scalar_response(request: &Json, attempt: &str, value: Option<Json>) -> TypedResponse {
        let mut response = json!({
            "protocolVersion": 2,
            "requestId": request["requestId"],
            "attemptId": attempt,
            "operation": request["operation"],
            "capability": request["capability"],
            "schema": request["schema"],
        });
        if let Some(value) = value {
            response["outcome"] = json!("value");
            response["value"] = value;
        } else {
            response["outcome"] = json!("error");
            response["error"] = json!({"code": "provider_failed"});
        }
        serde_json::from_value(response).unwrap()
    }

    fn host_plan(result_type: &str, value: Json) -> Json {
        json!({
            "schemaVersion": 2,
            "kind": "host-control",
            "name": "genericSourceControlTest",
            "types": [],
            "mode": "host",
            "binding": null,
            "inputs": [],
            "witnesses": [],
            "functions": [{
                "id": "main",
                "name": "main",
                "parameters": [],
                "resultType": result_type,
                "body": [{"tag": "return", "value": value}]
            }],
            "entry": "main",
            "limits": {"maxSteps": 256}
        })
    }

    fn source_map_session() -> Session {
        let mut plan = host_plan("Bool", json!({"tag":"bool","value":true}));
        plan["types"] = serde_json::from_str::<Json>(PAIR_PLAN).unwrap()["types"].clone();
        let parsed = Plan::parse(&plan, None).unwrap();
        let mut session = Session::from_json(
            plan,
            BTreeMap::new(),
            source_context(&parsed, &"a".repeat(64)),
        )
        .unwrap();
        assert_eq!(session.advance().unwrap()["status"], "completed");
        session.source_inputs.0.insert(
            "pair".into(),
            json!({
                "kind":"struct","id":"TypedWitness.Pair","fields":[
                    {"name":"amount","value":{"kind":"uint","maximum":"255","value":"7"}},
                    {"name":"okay","value":{"kind":"bool","value":true}}
                ]
            }),
        );
        session.plan.mode = Some("native".into());
        session.plan.native_relation = Some(json!({}));
        session.plan.binding = Some(json!({
            "schemaVersion":2,
            "inputBindings":[{"name":"pair","type":"Aggregate:t0","inputs":["z","a"]}],
            "circuitInputs":[{"name":"z","type":"Native"},{"name":"a","type":"Native"}]
        }));
        session.plan.native_input_types =
            BTreeMap::from([("z".into(), "Native".into()), ("a".into(), "Native".into())]);
        session.native_target_context_id = Some(1);
        session.plan.ledger_calls.insert(
            0,
            super::LedgerCall {
                ordinal: 0,
                operation_end: 1,
                read: None,
            },
        );
        session
    }

    #[test]
    fn native_source_maps_agree_on_binding_order_and_refusals() {
        let mut session = source_map_session();
        let baseline = session.aggregate_budget.used.load(Ordering::Acquire);
        let partial = session.partial_native_inputs().unwrap();
        let complete = session.completed_native_inputs(&json!({})).unwrap();
        assert_eq!(partial.values, complete.values);
        assert_eq!(
            partial.values,
            BTreeMap::from([("z".into(), json!("7")), ("a".into(), json!("1"))])
        );
        let retained = session.aggregate_budget.used.load(Ordering::Acquire);
        let charges = partial.reservation.charge + complete.reservation.charge;
        assert!(partial.reservation.charge > 0 && complete.reservation.charge > 0);
        drop((partial, complete));
        assert_eq!(
            session.aggregate_budget.used.load(Ordering::Acquire),
            retained - charges
        );
        assert!(retained - charges > baseline);
        session.clear_native_guard_values();
        for (names, reason) in [
            (json!(["z", "z"]), "duplicate native circuit input value"),
            (json!(["z"]), "native source input binding mismatch"),
        ] {
            session.plan.binding.as_mut().unwrap()["inputBindings"][0]["inputs"] = names;
            refused(session.partial_native_inputs(), reason);
            refused(session.completed_native_inputs(&json!({})), reason);
            assert_eq!(
                session.aggregate_budget.used.load(Ordering::Acquire),
                baseline
            );
        }
    }

    #[test]
    fn pinned_identity() {
        let pin: Json =
            serde_json::from_str(include_str!("../../tests/boundaries/identity.json")).unwrap();
        assert_eq!(crate::profile::target_json(), pin["profile"]);
        assert_eq!(crate::profile::zkir_version(), pin["zkirVersion"]);
        let versions = &pin["protocolVersions"];
        let mut session = source_map_session();
        let binding = session.plan.binding.as_mut().unwrap();
        binding["circuitName"] = json!("identity");
        binding["target"] = json!({"kind":"standalone"});
        assert_eq!(
            session.advance().unwrap()["abiVersion"],
            versions["abiVersion"]
        );
        let completion = session.private_completion(&json!({})).unwrap();
        assert_eq!(
            completion["protocolVersion"],
            versions["witnessProtocolVersion"]
        );
    }

    fn run_host_plan(plan: Json) -> Json {
        let parsed = Plan::parse(&plan, None).unwrap();
        let context = source_context(&parsed, &"d".repeat(64));
        let mut session = Session::from_json(plan, BTreeMap::new(), context).unwrap();
        session.advance().unwrap()
    }

    #[test]
    fn generic_fixed_bytes_execute_operations_and_reject_bad_bounds() {
        let source = json!({"tag":"bytesLiteral","length":4,"values":[1,2,3,4]});
        let reverse = json!({
            "tag":"bytes",
            "operation":"reverseBytes:4",
            "arguments":[source]
        });
        let slice = json!({
            "tag":"bytes",
            "operation":"sliceBytes:4:1:3",
            "arguments":[reverse]
        });
        let joined = json!({
            "tag":"bytes",
            "operation":"concatBytes:2:0",
            "arguments":[slice,{"tag":"bytesLiteral","length":0,"values":[]}]
        });
        let nonempty_plan = host_plan("Bytes<2>", joined);
        let completed = run_host_plan(nonempty_plan.clone());
        assert_eq!(completed["status"], "completed");
        assert_eq!(completed["result"], json!({"kind":"bytes","values":[3,2]}));

        let mut out_of_bounds = nonempty_plan;
        out_of_bounds["functions"][0]["body"][0]["value"]["arguments"][0]["operation"] =
            json!("sliceBytes:4:1:5");
        refused(Plan::parse(&out_of_bounds, None), "sliceBytes bounds");

        let empty = json!({
            "tag":"bytes",
            "operation":"sliceBytes:4:2:2",
            "arguments":[{"tag":"bytesLiteral","length":4,"values":[9,8,7,6]}]
        });
        let completed = run_host_plan(host_plan("Bytes<0>", empty));
        assert_eq!(completed["status"], "completed");
        assert_eq!(completed["result"], json!({"kind":"bytes","values":[]}));

        let (parameters, _, projection) = super::bytes_operation("__byteAt:1025:1024", 1).unwrap();
        assert_eq!(parameters, vec![ScalarType::Bytes(1025)]);
        assert!(matches!(
            projection,
            crate::Expr::ByteAt { index: 1024, .. }
        ));
        assert!(super::bytes_operation("__byteAt:1055:1024", 1).is_ok());
        refused(
            super::bytes_operation("__byteAt:4097:4097", 1),
            "control byte index",
        );
        assert!(super::bytes_operation("__byteAt:16777216:16777215", 1).is_ok());
        refused(
            super::bytes_operation("__byteAt:16777217:0", 1),
            "control byte index",
        );
        assert!(super::bytes_operation("sliceBytes:4097:4097:4097", 1).is_ok());
        assert!(super::bytes_operation("reverseBytes:4097", 1).is_ok());
        assert!(super::bytes_operation("concatBytes:1055:3042", 2).is_ok());
        refused(
            super::bytes_operation("sha256:1025", 1),
            "control byte length exceeds the source limit",
        );
    }

    #[test]
    fn generic_scalar_from_bytes_reduces_directly_and_checks_control_routes() {
        const JUBJUB_ORDER: &str =
            "6554484396890773809930967563523245729705921265872317281365359162392183254199";
        let native_modulus =
            num_bigint::BigUint::parse_bytes(crate::MODULUS.as_bytes(), 10).unwrap();
        let jubjub_order = num_bigint::BigUint::parse_bytes(JUBJUB_ORDER.as_bytes(), 10).unwrap();
        let raw_value = &native_modulus + &jubjub_order;
        let mut raw_bytes = raw_value.to_bytes_le();
        raw_bytes.resize(64, 0);
        let literal =
            |values: Vec<u8>| json!({"tag":"bytesLiteral","length":values.len(),"values":values});
        let direct = |ty: &str, length: usize, value: Json| json!({"tag":"fromBytes","type":ty,"length":length,"value":value});

        let native = run_host_plan(host_plan(
            "Native",
            direct("Native", raw_bytes.len(), literal(raw_bytes.clone())),
        ));
        assert_eq!(native["status"], "completed");
        assert_eq!(native["result"], json!(jubjub_order.to_str_radix(10)));

        let jubjub = run_host_plan(host_plan(
            "JubjubScalar",
            direct("JubjubScalar", raw_bytes.len(), literal(raw_bytes.clone())),
        ));
        assert_eq!(jubjub["status"], "completed");
        assert_eq!(
            jubjub["result"],
            json!({"kind":"jubjubScalar","value":(&native_modulus % &jubjub_order).to_str_radix(10)})
        );

        let helper_route = json!({
            "tag":"bytes",
            "operation":"reduceBytes:JubjubScalar:64",
            "arguments":[literal(raw_bytes)]
        });
        let helper = run_host_plan(host_plan("JubjubScalar", helper_route));
        assert_eq!(helper["status"], "completed");
        assert_eq!(helper["result"], jubjub["result"]);

        for enabled in [true, false] {
            let mut plan = host_plan("Native", direct("Native", 0, literal(Vec::new())));
            plan["functions"][0]["body"] = json!([
                {"tag":"assert","condition":{"tag":"bool","value":enabled}},
                {"tag":"return","value":direct("Native", 0, literal(Vec::new()))}
            ]);
            let result = run_host_plan(plan);
            assert_eq!(
                result["status"],
                if enabled { "completed" } else { "failed" }
            );
            if enabled {
                assert_eq!(result["result"], json!("0"));
            }
        }
        let empty_scalar = run_host_plan(host_plan(
            "JubjubScalar",
            direct("JubjubScalar", 0, literal(Vec::new())),
        ));
        assert_eq!(empty_scalar["status"], "completed");
        assert_eq!(
            empty_scalar["result"],
            json!({"kind":"jubjubScalar","value":"0"})
        );

        for (malformed, reason) in [
            (
                direct("JubjubPoint", 0, literal(Vec::new())),
                "reduceBytes requires a prime field type",
            ),
            (
                direct("Native", 1, literal(Vec::new())),
                "fromBytes operand length mismatch",
            ),
        ] {
            crate::refusal::refused(Plan::parse(&host_plan("Native", malformed), None), reason);
        }
        crate::refusal::refused(
            super::bytes_operation("reduceBytes:Native:1025", 1),
            "control byte length exceeds the source limit",
        );
    }

    #[test]
    fn from_bytes_refuses_every_encoding_but_the_canonical_one() {
        use num_bigint::BigUint;
        let decimal = |value: &str| value.parse::<BigUint>().unwrap();
        let hexadecimal = |value: &str| BigUint::parse_bytes(value.as_bytes(), 16).unwrap();
        let two = BigUint::from(2u8);
        let mut orders = vec![
            ("Native", decimal(crate::MODULUS)),
            (
                "JubjubScalar",
                decimal(
                    "6554484396890773809930967563523245729705921265872317281365359162392183254199",
                ),
            ),
        ];
        orders.extend([
            ("Curve25519Base", two.pow(255) - 19u8),
            (
                "Curve25519Scalar",
                two.pow(252) + decimal("27742317777372353535851937790883648493"),
            ),
            (
                "Secp256k1Scalar",
                hexadecimal("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141"),
            ),
            (
                "Secp256r1Base",
                hexadecimal("ffffffff00000001000000000000000000000000ffffffffffffffffffffffff"),
            ),
        ]);
        let run = |ty: &str, operation: String, length: usize, value: &BigUint| {
            let mut bytes = value.to_bytes_le();
            bytes.resize(length, 0);
            run_host_plan(host_plan(
                ty,
                json!({"tag":"bytes", "operation":operation, "arguments":[
                    {"tag":"bytesLiteral", "length":length, "values":bytes}]}),
            ))
        };
        for (ty, order) in orders {
            for operation in [format!("fromBytes:{ty}:32"), format!("fromBytes:{ty}:33")] {
                let length = if operation.ends_with("33") { 33 } else { 32 };
                let accepted = run(ty, operation.clone(), length, &(&order - 1u8));
                assert_eq!(accepted["status"], "completed", "{operation}");
                for refused in [order.clone(), &order + 7u8, two.pow(256) - 1u8] {
                    let result = run(ty, operation.clone(), length, &refused);
                    assert_eq!(result["status"], "failed", "{operation} {refused}");
                }
            }
            let tail = run(ty, format!("fromBytes:{ty}:33"), 33, &two.pow(256));
            assert_eq!(tail["status"], "failed", "{ty}");
            let reduced = run(ty, format!("reduceBytes:{ty}:32"), 32, &(&order + 7u8));
            let seven = run(ty, format!("fromBytes:{ty}:1"), 1, &BigUint::from(7u8));
            assert_eq!(reduced["status"], "completed", "{ty}");
            assert_eq!(reduced["result"], seven["result"], "{ty}");
        }
        let limit = |value: u32| {
            let ty = "UIntRange<1000>";
            run(ty, format!("fromBytes:{ty}:2"), 2, &value.into())["status"].clone()
        };
        assert_eq!(limit(999), "completed");
        assert_eq!(limit(1000), "failed");
        for (refused, reason) in [
            ("fromBytes:Native:0", "fromBytes requires at least one byte"),
            (
                "fromBytes:Bool:1",
                "reduceBytes requires a prime field type",
            ),
            (
                "fromBytes:JubjubPoint:31",
                "fromBytes requires 32 bytes for JubjubPoint",
            ),
            (
                "reduceBytes:JubjubPoint:32",
                "reduceBytes requires a prime field type",
            ),
            (
                "reduceBytes:UIntRange<1000>:2",
                "reduceBytes requires a prime field type",
            ),
        ] {
            crate::refusal::refused_in(refused, super::bytes_operation(refused, 1), reason);
        }
    }

    #[test]
    fn generic_bytes_hashes_match_sha256_sha512_and_keccak256_vectors() {
        fn run_hash(
            operation: &str,
            input_length: usize,
            values: Vec<u8>,
            result_type: &str,
        ) -> Json {
            let plan = host_plan(
                result_type,
                json!({
                        "tag":"bytes",
                        "operation":operation,
                        "arguments":[{"tag":"bytesLiteral","length":input_length,"values":values}]
                }),
            );
            run_host_plan(plan)
        }

        let abc = b"abc".to_vec();
        let sha256_abc = run_hash("sha256:3", 3, abc.clone(), "Bytes<32>");
        assert_eq!(sha256_abc["status"], "completed");
        assert_eq!(
            sha256_abc["result"]["values"],
            json!(
                hex::decode("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
                    .unwrap()
            )
        );

        let sha512_abc = run_hash("sha512:3", 3, abc.clone(), "Bytes<64>");
        assert_eq!(sha512_abc["status"], "completed");
        assert_eq!(
            sha512_abc["result"]["values"],
            json!(hex::decode(
                "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
            ).unwrap())
        );

        let keccak_abc = run_hash("keccak256:3", 3, abc, "Bytes<32>");
        assert_eq!(keccak_abc["status"], "completed");
        assert_eq!(
            keccak_abc["result"]["values"],
            json!(
                hex::decode("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45")
                    .unwrap()
            )
        );

        let sha512_empty = run_hash("sha512:0", 0, Vec::new(), "Bytes<64>");
        assert_eq!(sha512_empty["status"], "completed");
        assert_eq!(
            sha512_empty["result"]["values"],
            json!(hex::decode(
                "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
            ).unwrap())
        );

        let keccak_empty = run_hash("keccak256:0", 0, Vec::new(), "Bytes<32>");
        assert_eq!(keccak_empty["status"], "completed");
        assert_eq!(
            keccak_empty["result"]["values"],
            json!(
                hex::decode("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
                    .unwrap()
            )
        );

        crate::refusal::refused(
            super::bytes_operation("sha256:03", 1),
            "noncanonical control index",
        );
        crate::refusal::refused(
            super::bytes_operation("sha512:3", 0),
            "sha512 argument count",
        );
        crate::refusal::refused(
            super::bytes_operation("sha512:1025", 1),
            "control byte length exceeds the source limit",
        );
        crate::refusal::refused(
            super::bytes_operation("keccak256:03", 1),
            "noncanonical control index",
        );
        crate::refusal::refused(
            super::bytes_operation("keccak256:0", 2),
            "keccak256 argument count",
        );
    }

    #[test]
    fn hash_to_curve_control_session_preserves_order_and_checks_arity() {
        use transient_crypto::curve::{EmbeddedFr, EmbeddedGroupAffine, Fr};
        use transient_crypto::hash::hash_to_curve;

        fn native(value: u64) -> Json {
            json!({"tag":"constant","value":value.to_string()})
        }

        fn hash(operation: &str, arguments: Vec<Json>) -> Json {
            run_host_plan(host_plan(
                "JubjubPoint",
                json!({"tag":"curve","operation":operation,"arguments":arguments}),
            ))
        }

        let empty = hash("hashToCurve:0", vec![]);
        assert_eq!(empty["status"], "completed");
        assert_eq!(
            empty["result"],
            crate::Value::JubjubPoint(hash_to_curve(&[] as &[Fr])).public_json()
        );

        let one = hash("hashToCurve:1", vec![native(3)]);
        assert_eq!(one["status"], "completed");
        assert_eq!(
            one["result"],
            crate::Value::JubjubPoint(hash_to_curve(&[Fr::from(3u64)][..])).public_json()
        );

        let left = 3u64;
        let right = 5u64;
        let fields = vec![native(left), native(right)];
        let multiple = hash("hashToCurve:2", fields.clone());
        assert_eq!(multiple["status"], "completed");
        let point = hash_to_curve(&[Fr::from(left), Fr::from(right)][..]);
        assert_eq!(
            multiple["result"],
            crate::Value::JubjubPoint(point).public_json()
        );

        let composed = run_host_plan(host_plan(
            "JubjubPoint",
            json!({
                "tag":"curve",
                "operation":"jubjubAdd",
                "arguments":[
                    {"tag":"curve","operation":"hashToCurve:2","arguments":fields},
                    {"tag":"curve","operation":"jubjubMulGenerator","arguments":[
                        {"tag":"curve","operation":"jubjubScalarFromNative","arguments":[native(right)]}
                    ]}
                ]
            }),
        ));
        let expected = point + EmbeddedGroupAffine::generator() * EmbeddedFr::from(right);
        assert_eq!(composed["status"], "completed");
        assert_eq!(
            composed["result"],
            crate::Value::JubjubPoint(expected).public_json()
        );

        for (operation, arguments, reason) in [
            (
                "hashToCurve:01",
                vec![native(3)],
                "noncanonical control hashToCurve arity",
            ),
            (
                "hashToCurve:1025",
                vec![],
                "control hashToCurve field limit",
            ),
            (
                "hashToCurve:2",
                vec![native(3)],
                "control curve argument count",
            ),
            (
                "hashToCurve:1",
                vec![json!({"tag":"bool","value":true})],
                "control curve argument type",
            ),
        ] {
            let plan = host_plan(
                "JubjubPoint",
                json!({"tag":"curve","operation":operation,"arguments":arguments}),
            );
            crate::refusal::refused_in(operation, Plan::parse(&plan, None), reason);
        }
    }

    #[test]
    fn schnorr_challenge_reserves_exactly_two_affine_points() {
        let challenge = |count| super::bytes_operation("jubjubSchnorrChallenge", count);
        crate::refusal::refused(challenge(1), "invalid Jubjub Schnorr challenge arity");
        assert!(challenge(2).is_ok());
        let bound = crate::MAX_SCHNORR_MESSAGE_FIELDS;
        refused(
            challenge(bound + 3),
            "invalid Jubjub Schnorr challenge arity",
        );
        let (_, _, crate::Expr::TransientHash { mut values }) = challenge(bound + 2).unwrap()
        else {
            panic!("expected a single transient hash");
        };
        assert_eq!(values.len(), bound + 4);
        assert!(crate::valid_transient_hash_size(&values));
        values.swap(1, 3);
        assert!(!crate::valid_transient_hash_size(&values));
        values.swap(1, 3);
        values.push(values[4].clone());
        assert!(!crate::valid_transient_hash_size(&values));
    }

    #[test]
    fn transient_hash_native_vectors_preserve_native_order_and_bounds() {
        use transient_crypto::curve::Fr;
        use transient_crypto::hash::transient_hash;

        fn native(value: usize) -> Json {
            json!({"tag":"constant","value":value.to_string()})
        }
        fn run(value: Json, max_steps: usize) -> Json {
            let mut plan = host_plan("Native", value);
            plan["limits"]["maxSteps"] = json!(max_steps);
            run_host_plan(plan)
        }

        for count in [0usize, 1, 3, 1024] {
            let fields = (0..count)
                .map(|value| Fr::from(value as u64))
                .collect::<Vec<_>>();
            let expected = json!(crate::field_decimal(transient_hash(&fields)));
            let values = (0..count).map(native).collect::<Vec<_>>();
            let direct = run(json!({"tag":"transientHash","values":values}), 4096);
            let typed = run(
                json!({
                    "tag":"curve",
                    "operation":format!("transientHashNativeVector:{count}"),
                    "arguments":(0..count).map(native).collect::<Vec<_>>()
                }),
                4096,
            );
            assert_eq!(direct["status"], "completed");
            assert_eq!(direct["result"], expected);
            assert_eq!(typed["status"], "completed");
            assert_eq!(typed["result"], expected);
            let bytes_operation = run(
                json!({
                    "tag":"bytes",
                    "operation":"transientHashNativeVector",
                    "arguments":(0..count).map(native).collect::<Vec<_>>()
                }),
                4096,
            );
            assert_eq!(bytes_operation["status"], "completed");
            assert_eq!(bytes_operation["result"], expected);
            if count == 0 {
                assert_eq!(direct["result"], "0");
            }
        }

        let direct = run(
            json!({
                "tag":"transientHash",
                "values":[native(3),native(5),native(8)]
            }),
            256,
        );
        let typed = run(
            json!({
                "tag":"curve",
                "operation":"transientHashNativeVector:3",
                "arguments":[native(3),native(5),native(8)]
            }),
            256,
        );
        let legacy = run(
            json!({
                "tag":"poseidon2",
                "domain":"3",
                "left":native(5),
                "right":native(8)
            }),
            256,
        );
        assert_eq!(direct["result"], legacy["result"]);
        assert_eq!(typed["result"], legacy["result"]);

        for value in [
            json!({"tag":"bool","value":true}),
            json!({"tag":"uint","maximum":"1","value":"1"}),
            json!({
                "tag":"curve",
                "operation":"jubjubScalarFromNative",
                "arguments":[native(1)]
            }),
        ] {
            refused(
                Plan::parse(
                    &host_plan(
                        "Native",
                        json!({"tag":"transientHash","values":[value.clone()]}),
                    ),
                    None,
                ),
                "control transientHashNativeVector argument type",
            );
            refused(
                Plan::parse(
                    &host_plan(
                        "Native",
                        json!({
                            "tag":"curve",
                            "operation":"transientHashNativeVector:1",
                            "arguments":[value]
                        }),
                    ),
                    None,
                ),
                "control curve argument type",
            );
        }

        let oversized_values = (0..=crate::MAX_TRANSIENT_HASH_FIELDS)
            .map(native)
            .collect::<Vec<_>>();
        refused(
            Plan::parse(
                &host_plan(
                    "Native",
                    json!({"tag":"transientHash","values":oversized_values}),
                ),
                None,
            ),
            "control transientHashNativeVector field limit",
        );
        refused(
            super::curve_operation(&format!(
                "transientHashNativeVector:{}",
                crate::MAX_TRANSIENT_HASH_FIELDS + 1
            )),
            "control transientHashNativeVector field limit",
        );
        refused(
            super::curve_operation("transientHashNativeVector:01"),
            "noncanonical control transientHashNativeVector arity",
        );
    }

    #[test]
    fn typed_foreign_values_preserve_type_through_inputs_equality_and_select() {
        use crate::foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue};

        let foreign_type = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Base);
        let zero = ForeignValue::from_bytes(foreign_type, &[0; 32]).unwrap();
        let one = ForeignValue::from_bytes(
            foreign_type,
            &[
                1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                0, 0, 0, 0,
            ],
        )
        .unwrap();
        let encoded = |value: &ForeignValue| {
            value
                .encode()
                .unwrap()
                .iter()
                .map(|field| crate::field_decimal(*field))
                .collect::<Vec<_>>()
        };
        let literal = |value: &ForeignValue| {
            json!({
                "tag":"foreignConstant",
                "type":foreign_type.source_name(),
                "encoding":encoded(value)
            })
        };
        let zero_literal = literal(&zero);
        let one_literal = literal(&one);
        let expression = json!({
            "tag":"select",
            "condition":{
                "tag":"eq",
                "left":{"tag":"reference","name":"candidate"},
                "right":zero_literal
            },
            "yes":one_literal,
            "no":literal(&zero)
        });
        let mut plan = host_plan(foreign_type.source_name(), expression);
        plan["inputs"] = json!([{
            "name":"candidate",
            "type":foreign_type.source_name(),
            "visibility":"public"
        }]);
        plan["functions"][0]["parameters"] = json!([{
            "name":"candidate",
            "type":foreign_type.source_name()
        }]);

        let parsed = Plan::parse(&plan, None).unwrap();
        let context = source_context(&parsed, &"d".repeat(64));
        let inputs = BTreeMap::from([(
            "candidate".to_owned(),
            crate::Value::Foreign(zero).public_json(),
        )]);
        let mut session = Session::from_json(plan, inputs, context).unwrap();
        let completed = session.advance().unwrap();
        assert_eq!(completed["status"], "completed");
        assert_eq!(
            completed["result"],
            crate::Value::Foreign(one.clone()).public_json()
        );

        let projected = run_host_plan(host_plan(
            "Native",
            json!({"tag":"foreignEncodedField","value":literal(&one),"index":0}),
        ));
        let expected_native = crate::Value::Native(one.encode().unwrap()[0]).public_json();
        assert_eq!(projected["status"], "completed");
        assert_eq!(projected["result"], expected_native);

        for (malformed, reason) in [
            (
                json!({"tag":"foreignConstant","type":"Native","encoding":["0"]}),
                "foreign constant requires a foreign source type",
            ),
            (
                json!({"tag":"foreignConstant","type":foreign_type.source_name(),"encoding":["0"]}),
                "wrong native field count for foreign constant",
            ),
            (
                json!({"tag":"foreignConstant","type":foreign_type.source_name(),"encoding":["00","0"]}),
                "Native input must be a canonical decimal string",
            ),
        ] {
            crate::refusal::refused(
                Plan::parse(&host_plan(foreign_type.source_name(), malformed), None),
                reason,
            );
        }
    }

    #[test]
    fn foreign_curve_and_byte_operations_execute_through_control_session() {
        use crate::foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue};

        let base_type = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Base);
        let point_type = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Point);
        let other_family = ForeignType::new(ForeignFamily::Secp256r1, ForeignRole::Base);
        let base = |value: u8| ForeignValue::from_bytes_reducing(base_type, &[value]).unwrap();
        let literal = |value: &ForeignValue| {
            json!({
                "tag":"foreignConstant",
                "type":value.foreign_type().source_name(),
                "encoding":value.encode().unwrap().iter().map(|field| crate::field_decimal(*field)).collect::<Vec<_>>()
            })
        };
        let three = base(3);
        let five = base(5);
        let eight = base(8);

        // The direct expression tags carry their own types. The nested byte
        // decoder accepts a short little-endian input and the outer encoder
        // returns the typed canonical result.
        let direct = json!({
            "tag":"foreignToBytes",
            "value":{
                "tag":"foreignBinary",
                "operation":"add",
                "left":literal(&three),
                "right":{
                    "tag":"foreignFromBytes",
                    "type":base_type.source_name(),
                    "length":1,
                    "value":{"tag":"bytesLiteral","length":1,"values":[5]}
                }
            }
        });
        let completed = run_host_plan(host_plan("Bytes<32>", direct));
        assert_eq!(completed["status"], "completed");
        assert_eq!(
            completed["result"],
            json!({"kind":"bytes","values":eight.to_bytes().unwrap()})
        );

        // The helper operation-name route must share the same checked SDK
        // evaluator as the direct source expression tags.
        let helper_route = json!({
            "tag":"bytes",
            "operation":format!("foreignToBytes:{}", base_type.source_name()),
            "arguments":[{
                "tag":"curve",
                "operation":format!(
                    "foreignBinary:add:{}:{}",
                    base_type.source_name(),
                    base_type.source_name()
                ),
                "arguments":[literal(&three), literal(&five)]
            }]
        });
        let completed = run_host_plan(host_plan("Bytes<32>", helper_route));
        assert_eq!(completed["status"], "completed");
        assert_eq!(
            completed["result"],
            json!({"kind":"bytes","values":eight.to_bytes().unwrap()})
        );

        let identity = ForeignValue::from_bytes_reducing(point_type, &[0; 33]).unwrap();
        let identity_bytes = json!({
            "tag":"bytes",
            "operation":format!("foreignToBytes:{}", point_type.source_name()),
            "arguments":[literal(&identity)]
        });
        let point_roundtrip = json!({
            "tag":"foreignFromBytes",
            "type":point_type.source_name(),
            "length":33,
            "value":identity_bytes
        });
        let completed = run_host_plan(host_plan(point_type.source_name(), point_roundtrip));
        assert_eq!(completed["status"], "completed");
        assert_eq!(
            completed["result"],
            crate::Value::Foreign(identity).public_json()
        );

        let scalar_type = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Scalar);
        let one_scalar = ForeignValue::from_bytes_reducing(scalar_type, &[1]).unwrap();
        let generator = ForeignValue::from_bytes(
            point_type,
            &hex::decode("0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")
                .unwrap(),
        )
        .unwrap();
        let generated_point = json!({
            "tag":"curve",
            "operation":format!("foreignUnary:mulGenerator:{}", scalar_type.source_name()),
            "arguments":[literal(&one_scalar)]
        });
        let completed = run_host_plan(host_plan(point_type.source_name(), generated_point));
        assert_eq!(completed["status"], "completed");
        assert_eq!(
            completed["result"],
            crate::Value::Foreign(generator.clone()).public_json()
        );
        let extracted_x = json!({
            "tag":"foreignUnary",
            "operation":"x",
            "value":literal(&generator)
        });
        let completed = run_host_plan(host_plan(base_type.source_name(), extracted_x));
        assert_eq!(completed["status"], "completed");
        assert_eq!(
            completed["result"],
            crate::Value::Foreign(generator.unary(crate::foreign::ForeignUnaryOp::X).unwrap())
                .public_json()
        );

        let empty_decode = json!({
            "tag":"foreignFromBytes",
            "type":base_type.source_name(),
            "length":0,
            "value":{"tag":"bytesLiteral","length":0,"values":[]}
        });
        let completed = run_host_plan(host_plan(base_type.source_name(), empty_decode));
        assert_eq!(completed["status"], "completed");
        assert_eq!(
            completed["result"],
            crate::Value::Foreign(base(0)).public_json()
        );

        let zero_inverse = json!({
            "tag":"foreignUnary",
            "operation":"inv",
            "value":literal(&base(0))
        });
        assert_eq!(
            run_host_plan(host_plan(base_type.source_name(), zero_inverse))["status"],
            "failed"
        );

        let mismatched_curve = json!({
            "tag":"foreignBinary",
            "operation":"add",
            "left":literal(&three),
            "right":literal(&ForeignValue::from_bytes_reducing(other_family, &[5]).unwrap())
        });
        crate::refusal::refused(
            Plan::parse(&host_plan(base_type.source_name(), mismatched_curve), None),
            "foreign curve family mismatch",
        );
        let wrong_point_length = json!({
            "tag":"foreignFromBytes",
            "type":point_type.source_name(),
            "length":32,
            "value":{"tag":"bytesLiteral","length":32,"values":vec![0;32]}
        });
        crate::refusal::refused(
            Plan::parse(
                &host_plan(point_type.source_name(), wrong_point_length),
                None,
            ),
            "foreign point decoding requires exactly 33 bytes",
        );
        crate::refusal::refused(
            super::curve_operation(&format!("foreignUnary:inv:{}", point_type.source_name())),
            "cannot invert a foreign point",
        );
    }

    #[test]
    fn curve25519_field_point_and_byte_operations_execute_through_control_session() {
        use crate::foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue};

        let base_type = ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Base);
        let scalar_type = ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Scalar);
        let point_type = ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Point);
        let base = |value: u8| ForeignValue::from_bytes_reducing(base_type, &[value]).unwrap();
        let scalar = |value: u8| ForeignValue::from_bytes_reducing(scalar_type, &[value]).unwrap();
        let literal = |value: &ForeignValue| {
            json!({
                "tag":"foreignConstant",
                "type":value.foreign_type().source_name(),
                "encoding":value.encode().unwrap().iter().map(|field| crate::field_decimal(*field)).collect::<Vec<_>>()
            })
        };

        let base_sum = json!({
            "tag":"bytes",
            "operation":format!("foreignToBytes:{}", base_type.source_name()),
            "arguments":[{
                "tag":"curve",
                "operation":format!("foreignBinary:add:{}:{}", base_type.source_name(), base_type.source_name()),
                "arguments":[literal(&base(3)), literal(&base(5))]
            }]
        });
        let completed = run_host_plan(host_plan("Bytes<32>", base_sum));
        assert_eq!(completed["status"], "completed");
        assert_eq!(
            completed["result"],
            json!({"kind":"bytes","values":base(8).to_bytes().unwrap()})
        );

        let scalar_product = json!({
            "tag":"bytes",
            "operation":format!("foreignToBytes:{}", scalar_type.source_name()),
            "arguments":[{
                "tag":"curve",
                "operation":format!("foreignBinary:mul:{}:{}", scalar_type.source_name(), scalar_type.source_name()),
                "arguments":[literal(&scalar(2)), literal(&scalar(3))]
            }]
        });
        let completed = run_host_plan(host_plan("Bytes<32>", scalar_product));
        assert_eq!(completed["status"], "completed");
        assert_eq!(
            completed["result"],
            json!({"kind":"bytes","values":scalar(6).to_bytes().unwrap()})
        );

        let identity_coordinates = json!({
            "tag":"curve",
            "operation":format!("foreignBinary:fromCoordinates:{}:{}", base_type.source_name(), base_type.source_name()),
            "arguments":[literal(&base(0)), literal(&base(1))]
        });
        let coordinates = ["x", "y"].map(|coordinate| {
            json!({
                "tag":"bytes",
                "operation":format!("foreignToBytes:{}", base_type.source_name()),
                "arguments":[{
                    "tag":"curve",
                    "operation":format!("foreignUnary:{}:{}", coordinate, point_type.source_name()),
                    "arguments":[identity_coordinates.clone()]
                }]
            })
        });
        let identity_coordinate_bytes = json!({
            "tag":"bytes",
            "operation":"concatBytes:32:32",
            "arguments":coordinates
        });
        let mut identity_coordinates_bytes = base(0).to_bytes().unwrap();
        identity_coordinates_bytes.extend(base(1).to_bytes().unwrap());
        let completed = run_host_plan(host_plan("Bytes<64>", identity_coordinate_bytes));
        assert_eq!(completed["status"], "completed");
        assert_eq!(
            completed["result"],
            json!({"kind":"bytes","values":identity_coordinates_bytes})
        );

        let identity_roundtrip = json!({
            "tag":"bytes",
            "operation":format!("fromBytes:{}:32", point_type.source_name()),
            "arguments":[{
                "tag":"bytes",
                "operation":format!("foreignToBytes:{}", point_type.source_name()),
                "arguments":[identity_coordinates]
            }]
        });
        let completed = run_host_plan(host_plan(point_type.source_name(), identity_roundtrip));
        assert_eq!(completed["status"], "completed");
        assert_eq!(
            completed["result"],
            crate::Value::Foreign(ForeignValue::zero(point_type).unwrap()).public_json()
        );

        let generator_mul = json!({
            "tag":"bytes",
            "operation":format!("foreignToBytes:{}", point_type.source_name()),
            "arguments":[{
                "tag":"curve",
                "operation":format!("foreignUnary:mulGenerator:{}", scalar_type.source_name()),
                "arguments":[literal(&scalar(1))]
            }]
        });
        let completed = run_host_plan(host_plan("Bytes<32>", generator_mul));
        let mut generator_bytes = [0x66; 32];
        generator_bytes[0] = 0x58;
        assert_eq!(completed["status"], "completed");
        assert_eq!(
            completed["result"],
            json!({"kind":"bytes","values":generator_bytes})
        );

        let invalid_subgroup_bytes = {
            let mut bytes = vec![0xff; 32];
            bytes[0] = 0xec;
            bytes[31] = 0x7f;
            bytes
        };
        let invalid_subgroup = json!({
            "tag":"bytes",
            "operation":format!("fromBytes:{}:32", point_type.source_name()),
            "arguments":[{"tag":"bytesLiteral","length":32,"values":invalid_subgroup_bytes}]
        });
        assert_eq!(
            run_host_plan(host_plan(point_type.source_name(), invalid_subgroup))["status"],
            "failed"
        );

        let wrong_point_length = host_plan(
            point_type.source_name(),
            json!({
                "tag":"foreignFromBytes",
                "type":point_type.source_name(),
                "length":31,
                "value":{"tag":"bytesLiteral","length":31,"values":vec![0;31]}
            }),
        );
        crate::refusal::refused(
            Plan::parse(&wrong_point_length, None),
            "foreign point decoding requires exactly 32 bytes",
        );

        let wrong_helper_point_length = host_plan(
            point_type.source_name(),
            json!({
                "tag":"bytes",
                "operation":format!("fromBytes:{}:31", point_type.source_name()),
                "arguments":[{"tag":"bytesLiteral","length":31,"values":vec![0;31]}]
            }),
        );
        crate::refusal::refused(
            Plan::parse(&wrong_helper_point_length, None),
            "fromBytes requires 32 bytes for Curve25519Point",
        );
    }

    #[test]
    fn failed_assertion_clears_pending_host_writes() {
        let source = json!({
            "schemaVersion":1,"kind":"host-control","name":"rollback","inputs":[],"witnesses":[],
            "functions":[{"id":"main","name":"main","parameters":[],"resultType":"Native","body":[
                {"tag":"assert","condition":{"tag":"bool","value":false},"message":"zero delta"},
                {"tag":"return","value":{"tag":"constant","value":"0"}}
            ]}],"entry":"main","limits":{"maxSteps":256}
        });
        let parsed = Plan::parse(&source, None).unwrap();
        let mut session = Session::from_json(
            source,
            BTreeMap::new(),
            source_context(&parsed, &"d".repeat(64)),
        )
        .unwrap();
        session
            .stage(
                serde_json::from_value(json!({
                    "abiVersion":1,"operation":"private_state.stage.v1","capability":"private",
                    "key":"cache/item","type":"Native","value":"9"
                }))
                .unwrap(),
            )
            .unwrap();
        assert_eq!(session.invocation_writes["cache/item"]["value"], "9");
        let result = session.advance().unwrap();
        assert_eq!(result["error"]["message"], "zero delta");
        assert!(session.invocation_writes.is_empty());
        assert!(session.invocation_write_reservations.is_empty());
        assert!(session.host.is_none());
        assert_eq!(session.advance().unwrap(), result);
    }

    #[test]
    fn unsigned_order_is_strict_across_widths_in_native_and_host_plans() {
        let uint = |maximum: u32, value: u32| json!({"tag":"uint","maximum":maximum.to_string(),"value":value.to_string()});
        let order = |left: Json, right: Json| json!({"tag":"ult","left":left,"right":right});
        let native = |v: &Json| {
            crate::evaluate(
                &serde_json::from_value(v.clone()).unwrap(),
                &crate::Environment::new(),
            )
        };
        for (a, b) in [
            (0, 0),
            (0, 65535),
            (255, 255),
            (255, 0),
            (255, 256),
            (7, 6),
            (6, 7),
        ] {
            for (left, right, expected) in [
                (uint(255, a), uint(65535, b), a < b),
                (uint(65535, b), uint(255, a), b < a),
            ] {
                let comparison = order(left, right);
                assert_eq!(native(&comparison).unwrap(), crate::Value::Bool(expected));
                let result = run_host_plan(host_plan("Bool", comparison));
                assert_eq!(result["result"], json!(expected));
            }
        }
        for invalid in [
            json!({"tag":"bool","value":true}),
            json!({"tag":"constant","value":"1"}),
        ] {
            for expr in [
                order(invalid.clone(), uint(255, 1)),
                order(uint(255, 1), invalid),
            ] {
                crate::refusal::refused(native(&expr), "order comparison requires UInt operands");
                crate::refusal::refused(
                    Plan::parse(&host_plan("Bool", expr), None),
                    "order comparison requires UInt operands",
                );
            }
        }
        let overflow = order(uint(255, 256), uint(65535, 257));
        crate::refusal::refused(native(&overflow), "unsigned value outside declared type");
        crate::refusal::refused(
            Plan::parse(&host_plan("Bool", overflow), None),
            "unsigned value outside declared type",
        );
    }

    #[test]
    fn eager_boolean_gates_match_truth_tables_and_evaluate_both_operands() {
        fn boolean(value: bool) -> Json {
            json!({"tag":"bool","value":value})
        }

        fn gate(tag: &str, left: Json, right: Json) -> Json {
            json!({"tag":tag,"left":left,"right":right})
        }

        let cases = [
            ("boolAnd", true, true, true),
            ("boolAnd", true, false, false),
            ("boolAnd", false, true, false),
            ("boolAnd", false, false, false),
            ("boolOr", true, true, true),
            ("boolOr", true, false, true),
            ("boolOr", false, true, true),
            ("boolOr", false, false, false),
            ("boolXor", true, true, false),
            ("boolXor", true, false, true),
            ("boolXor", false, true, true),
            ("boolXor", false, false, false),
        ];
        let mut checks = cases
            .into_iter()
            .map(|(operator, left, right, expected)| {
                json!({
                    "tag":"eq",
                    "left":gate(operator, boolean(left), boolean(right)),
                    "right":boolean(expected)
                })
            })
            .collect::<Vec<_>>();
        let chained_xor = gate(
            "boolXor",
            gate(
                "boolXor",
                gate("boolXor", boolean(true), boolean(false)),
                boolean(true),
            ),
            boolean(false),
        );
        checks.push(json!({
            "tag":"eq",
            "left":chained_xor,
            "right":boolean(false)
        }));
        let all = checks
            .into_iter()
            .reduce(|left, right| gate("boolAnd", left, right))
            .unwrap();
        let completed = run_host_plan(host_plan("Bool", all));
        assert_eq!(completed["status"], "completed");
        assert_eq!(completed["result"], json!(true));

        let failing_bool = json!({
            "tag":"eq",
            "left":{
                "tag":"cast",
                "type":"UIntRange<256>",
                "value":{"tag":"constant","value":"300"}
            },
            "right":{"tag":"uint","maximum":"255","value":"0"}
        });
        let failed_and = run_host_plan(host_plan(
            "Bool",
            gate("boolAnd", boolean(false), failing_bool.clone()),
        ));
        assert_eq!(failed_and["status"], "failed");
        let failed_or = run_host_plan(host_plan(
            "Bool",
            gate("boolOr", boolean(true), failing_bool),
        ));
        assert_eq!(failed_or["status"], "failed");

        let invalid_type = host_plan(
            "Bool",
            gate(
                "boolAnd",
                boolean(true),
                json!({"tag":"constant","value":"1"}),
            ),
        );
        crate::refusal::refused(
            Plan::parse(&invalid_type, None),
            "control eager Boolean operands require Bool",
        );
        let invalid_arity = host_plan(
            "Bool",
            json!({"tag":"boolXor","left":{"tag":"bool","value":true}}),
        );
        crate::refusal::refused(Plan::parse(&invalid_arity, None), "invalid control fields");
    }

    fn authenticated_scalar_session(
        context_id: u64,
        address: &str,
        attempt: &str,
    ) -> (Session, Vec<u8>, Json) {
        let control_plan: Json = serde_json::from_str(SOURCE_PLAN).unwrap();
        let plan_bytes = serde_json::to_vec(&control_plan).unwrap();
        let binding_text = control_plan["binding"].as_str().unwrap();
        let binding_bytes = binding_text.as_bytes().to_vec();
        let binding: Json = serde_json::from_str(binding_text).unwrap();
        let relation = binding["nativeRelation"].clone();
        let digest = hex::encode(Sha256::digest(binding_bytes.as_slice()));
        let parsed = Plan::parse(&control_plan, Some(&digest)).unwrap();
        let target = AuthenticatedNativeTarget {
            context_id,
            contract_address: address.to_owned(),
            entrypoint: "claim".into(),
            control_plan,
            control_plan_bytes: plan_bytes.clone(),
            binding_bytes: binding_bytes.clone(),
            relation: relation.clone(),
        };
        let session = Session::from_authenticated_native_target(
            &plan_bytes,
            BTreeMap::from([
                ("expected".into(), json!("14")),
                ("seed".into(), json!("7")),
            ]),
            source_context(&parsed, attempt),
            target,
        )
        .unwrap();
        (session, binding_bytes, relation)
    }

    #[test]
    fn scalar_provider_failure_discards_staged_writes_and_refuses_handoff() {
        let attempt = "d".repeat(64);
        let retry_attempt = "e".repeat(64);
        let address = "a".repeat(64);
        let context_id = 17;
        let (mut session, binding_bytes, relation) =
            authenticated_scalar_session(context_id, &address, &attempt);
        let control_plan = session.source_plan.clone();
        let first_lookup = |session: &mut Session, attempt: &str| {
            for _ in 0..2 {
                let pending = session.advance().unwrap();
                assert_eq!(pending["status"], "need_host");
                assert_eq!(pending["request"]["name"], "cache");
                session
                    .resume_typed(scalar_response(
                        &pending["request"],
                        attempt,
                        Some(json!("1")),
                    ))
                    .unwrap();
            }
            let pending = session.advance().unwrap();
            assert_eq!(pending["status"], "need_host");
            assert_eq!(pending["request"]["name"], "lookup");
            assert_eq!(pending["request"]["attemptId"], attempt);
            assert_eq!(
                session.private_request().unwrap()["invocationWrites"],
                json!({"cache/last": {"type": "UIntRange<256>", "value": "1"}})
            );
            pending
        };
        let pending = first_lookup(&mut session, &attempt);
        let request = &pending["request"];
        let private = session.private_request().unwrap();
        crate::refusal::refused(
            session.resume_typed(scalar_response(request, &retry_attempt, None)),
            "invalid typed control host response",
        );
        assert_eq!(session.advance().unwrap(), pending);
        assert_eq!(session.private_request().unwrap(), private);

        let failed = session
            .resume_typed(scalar_response(request, &attempt, None))
            .unwrap();
        assert_eq!(
            failed,
            json!({"abiVersion": 1, "status": "failed", "error": {"code": "execution_rejected"}})
        );
        assert!(
            session.invocation_writes.is_empty(),
            "staged writes survived failure"
        );
        assert!(session.invocation_write_reservations.is_empty());
        assert!(session.host.is_none(), "host runtime survived failure");
        refused(session.private_request(), "invalid control lifecycle state");
        refused(
            session.private_completion(&relation),
            "native witness inputs require a completed bound execution",
        );
        crate::refusal::refused(
            session.resume_typed(scalar_response(request, &attempt, Some(json!("14")))),
            "invalid control lifecycle state",
        );
        assert_eq!(session.advance().unwrap(), failed);

        // The proof and client paths both require this authenticated input handoff.
        let peek = |session: &Session| {
            session.peek_completed_invocation(
                context_id,
                &address,
                "claim",
                &control_plan,
                &binding_bytes,
                &relation,
            )
        };
        crate::refusal::refused(
            peek(&session),
            "native witness inputs require a completed bound execution",
        );

        let (mut retry, _, _) = authenticated_scalar_session(context_id, &address, &retry_attempt);
        let retry_pending = first_lookup(&mut retry, &retry_attempt);
        crate::refusal::refused(
            retry.resume_typed(scalar_response(request, &attempt, None)),
            "invalid typed control host response",
        );
        assert_eq!(retry.advance().unwrap(), retry_pending);
        complete_source(&mut retry, &retry_attempt);
        assert_eq!(retry.advance().unwrap()["result"], "14");
        assert_eq!(
            retry.private_completion(&relation).unwrap()["hostWrites"],
            json!({"cache/last": {"type": "UIntRange<256>", "value": "14"}})
        );

        let expected_inputs = peek(&retry).unwrap();
        let take = |session: &mut Session| {
            session.take_completed_invocation(
                context_id,
                &control_plan,
                &binding_bytes,
                &relation,
                &expected_inputs,
                &address,
                "claim",
            )
        };
        crate::refusal::refused(
            take(&mut session),
            "native witness inputs require a completed bound execution",
        );
        assert!(
            take(&mut retry)
                .unwrap()
                .runtime
                .has_target(&address, "claim")
        );
    }

    #[test]
    fn completed_handoff_rejects_changed_map_and_target_without_consuming_runtime() {
        let attempt = "b".repeat(64);
        let address = "a".repeat(64);
        let context_id = 17;
        let (mut session, binding_bytes, relation) =
            authenticated_scalar_session(context_id, &address, &attempt);
        let waiting = session.advance().unwrap();
        assert_eq!(waiting["status"], "need_host");
        let waiting_budget = session.aggregate_budget.used.load(Ordering::Acquire);
        for _ in 0..4 {
            let private = session.private_request_accounted().unwrap();
            assert_eq!(private.as_json()["arguments"]["key"], "cache/last");
            assert!(session.aggregate_budget.used.load(Ordering::Acquire) > waiting_budget);
            drop(private);
            assert_eq!(
                session.aggregate_budget.used.load(Ordering::Acquire),
                waiting_budget
            );
        }
        complete_source(&mut session, &attempt);
        let complete_budget = session.aggregate_budget.used.load(Ordering::Acquire);
        for _ in 0..3 {
            let private = session.private_completion_accounted(&relation).unwrap();
            assert_eq!(private.as_json()["kind"], "typed-witness-inputs");
            assert!(session.aggregate_budget.used.load(Ordering::Acquire) > complete_budget);
            drop(private);
            assert_eq!(
                session.aggregate_budget.used.load(Ordering::Acquire),
                complete_budget
            );
        }
        let budget_after_execution = session
            .aggregate_budget
            .used
            .load(std::sync::atomic::Ordering::Acquire);
        for _ in 0..3 {
            drop(
                session
                    .peek_completed_invocation(
                        context_id,
                        &address,
                        "claim",
                        &session.source_plan,
                        &binding_bytes,
                        &relation,
                    )
                    .unwrap(),
            );
        }
        assert_eq!(
            session
                .aggregate_budget
                .used
                .load(std::sync::atomic::Ordering::Acquire),
            budget_after_execution
        );
        let expected = session
            .peek_completed_invocation(
                context_id,
                &address,
                "claim",
                &session.source_plan,
                &binding_bytes,
                &relation,
            )
            .unwrap();
        let source_plan = session.source_plan.clone();

        let mut changed = expected.try_clone_accounted().unwrap();
        *changed.values_mut().next().unwrap() = json!("13");
        refused(
            session.take_completed_invocation(
                context_id,
                &source_plan,
                &binding_bytes,
                &relation,
                &changed,
                &address,
                "claim",
            ),
            "native witness input map changed after proof preparation",
        );
        refused(
            session.take_completed_invocation(
                context_id + 1,
                &source_plan,
                &binding_bytes,
                &relation,
                &expected,
                &address,
                "claim",
            ),
            "native target context mismatch",
        );
        refused(
            session.take_completed_invocation(
                context_id,
                &source_plan,
                &binding_bytes,
                &relation,
                &expected,
                &"c".repeat(64),
                "claim",
            ),
            "native witness invocation target changed",
        );
        refused(
            session.take_completed_invocation(
                context_id,
                &source_plan,
                &binding_bytes,
                &relation,
                &expected,
                &address,
                "other",
            ),
            "native witness invocation target changed",
        );
        let retried = session
            .peek_completed_invocation(
                context_id,
                &address,
                "claim",
                &session.source_plan,
                &binding_bytes,
                &relation,
            )
            .unwrap();
        assert_eq!(&retried.values, &expected.values);

        let completed = session
            .take_completed_invocation(
                context_id,
                &source_plan,
                &binding_bytes,
                &relation,
                &expected,
                &address,
                "claim",
            )
            .unwrap();
        assert!(completed.runtime.has_target(&address, "claim"));
        refused(
            session.take_completed_invocation(
                context_id,
                &source_plan,
                &binding_bytes,
                &relation,
                &expected,
                &address,
                "claim",
            ),
            "native witness inputs require a completed bound execution",
        );
    }

    // PAIR_PLAN carries a recorded 3.2 relation.
    #[test]
    fn aggregate_advance_results_hold_their_reservation_until_drop() {
        let plan: Json = serde_json::from_str(PAIR_PLAN).unwrap();
        let binding_text = plan["binding"].as_str().unwrap();
        let binding: Json = serde_json::from_str(binding_text).unwrap();
        let digest = hex::encode(Sha256::digest(binding_text.as_bytes()));
        let attempt = "c".repeat(64);
        let target = InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "claim".into(),
        };
        let mut session = Session::from_json_with_invocation_target(
            plan.clone(),
            BTreeMap::from([
                ("expected".into(), json!("14")),
                (
                    "request".into(),
                    json!({
                        "kind":"struct",
                        "id":"TypedWitness.Pair",
                        "fields":[
                            {"name":"amount","value":{"kind":"uint","maximum":"255","value":"7"}},
                            {"name":"okay","value":{"kind":"bool","value":true}}
                        ]
                    }),
                ),
            ]),
            source_context(&Plan::parse(&plan, Some(&digest)).unwrap(), &attempt),
            Some(&digest),
            Some(target),
        )
        .unwrap();

        let pending = session.advance().unwrap();
        let response: TypedResponse = serde_json::from_value(json!({
            "protocolVersion":2,
            "requestId":pending["request"]["requestId"],
            "attemptId":attempt,
            "outcome":"value",
            "operation":pending["request"]["operation"],
            "capability":pending["request"]["capability"],
            "schema":pending["request"]["schema"],
            "value":{
                "kind":"struct",
                "id":"TypedWitness.Pair",
                "fields":[
                    {"name":"amount","value":{"kind":"uint","maximum":"255","value":"14"}},
                    {"name":"okay","value":{"kind":"bool","value":true}}
                ]
            }
        }))
        .unwrap();
        session.resume_typed(response).unwrap();

        let output = session.advance_accounted().unwrap();
        assert_eq!(output["status"], "completed");
        assert_eq!(output["result"]["kind"], "struct");
        let charge = session.completed_result_charge.unwrap();
        let baseline = session.aggregate_budget.used.load(Ordering::Acquire) - charge;
        assert_eq!(
            session.aggregate_budget.used.load(Ordering::Acquire),
            baseline + charge
        );
        drop(output);
        assert_eq!(
            session.aggregate_budget.used.load(Ordering::Acquire),
            baseline
        );

        for _ in 0..3 {
            let output = session.advance_accounted().unwrap();
            assert_eq!(output["result"]["kind"], "struct");
            assert_eq!(
                session.aggregate_budget.used.load(Ordering::Acquire),
                baseline + charge
            );
            drop(output);
            assert_eq!(
                session.aggregate_budget.used.load(Ordering::Acquire),
                baseline
            );
        }
        let relation = binding["nativeRelation"].clone();
        let completion = session.private_completion(&relation).unwrap();
        assert_eq!(completion["inputs"]["$helper7"], "14");
    }
}
