use super::super::syntax::{Block, Expr, ExprKind, Function, Stmt};
use super::super::types::{Type, scalar_type};
use crate::value::unsigned;
use crate::{ScalarType, Value};
use anyhow::{Result, bail, ensure};
use std::collections::BTreeMap;
use std::sync::Arc;

// Unknown is distinct from known unit. Constants never invoke host effects.
pub(super) type Known = Option<Option<Value>>;
pub(super) type Constants = BTreeMap<String, Known>;
pub(super) fn known_bool(value: &Known) -> Option<bool> {
    match value {
        Some(Some(Value::Bool(v))) => Some(*v),
        _ => None,
    }
}
pub(super) fn known_cast(ty: &Type, value: Known) -> Known {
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
        ScalarType::UInt(m) => unsigned::unsigned_arithmetic(
            match op {
                "add" => unsigned::UnsignedOp::Add,
                "sub" => unsigned::UnsignedOp::Sub,
                _ => unsigned::UnsignedOp::Mul,
            },
            a,
            b,
            &m.to_str_radix(10),
        ),
        _ => bail!("control arithmetic type"),
    }
}
pub(super) struct AbstractFlow {
    pub(super) returns: Vec<Known>,
    falls: bool,
}
pub(super) struct Abstractor<'a> {
    pub(super) functions: &'a BTreeMap<String, Arc<Function>>,
    pub(super) fuel: &'a mut usize,
}
impl Abstractor<'_> {
    fn tick(&mut self) -> Result<()> {
        ensure!(*self.fuel > 0, "control abstract analysis fuel");
        *self.fuel -= 1;
        Ok(())
    }
    pub(super) fn expression(&mut self, expr: &Expr, env: &Constants) -> Result<Known> {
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
                (Some(Some(a)), Some(Some(b))) => Some(Some(
                    crate::expression::evaluate::unsigned_less_than(&a, &b)?,
                )),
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
    pub(super) fn body(
        &mut self,
        body: &Block,
        initial: &Constants,
        result: &Type,
    ) -> Result<AbstractFlow> {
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
