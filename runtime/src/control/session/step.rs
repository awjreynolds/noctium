use super::super::budget::{AggregatePayload, AggregateReservation};
use super::super::descriptor::{list, text};
use super::super::limits::MAX_BYTES;
use super::super::operations::{
    BooleanOperation, FabArgumentKind, aggregate_bytes_value, boolean_operation, bytes_operation,
    curve_operation, evaluate_operation,
};
use super::super::syntax::{Expr, ExprKind, Stmt};
use super::super::types::{Type, parse_type, scalar_type};
use super::constant_flow::{Abstractor, Known, known_bool};
use super::task::Task;
use super::tracked::{
    Env, Tracked, known_environment, reserve_witness_arguments, tracked_from_json,
};
use super::{Pending, Phase, Session, TypedInvocation};
use crate::host::private_json::wipe_json;
use crate::value::unsigned;
use crate::{ScalarType, Value, canonical_field, host};
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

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
    pub(super) fn step(&mut self, task: Task) -> Result<()> {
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
                    ScalarType::UInt(m) => unsigned::unsigned_arithmetic(
                        match op.as_str() {
                            "add" => unsigned::UnsignedOp::Add,
                            "sub" => unsigned::UnsignedOp::Sub,
                            _ => unsigned::UnsignedOp::Mul,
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
                    crate::expression::evaluate::unsigned_less_than(left, right)?,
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
