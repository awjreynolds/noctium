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
#[inline(never)]
fn known_operation(expr: &Expr, a: Known, b: Known) -> Result<Known> {
    if let ExprKind::Eq(ty, _, _) = &expr.kind {
        return Ok(match (known_cast(ty, a), known_cast(ty, b)) {
            (Some(a), Some(b)) => Some(Some(Value::Bool(a == b))),
            _ => None,
        });
    }
    if let ExprKind::BoolAnd(_, _) | ExprKind::BoolOr(_, _) | ExprKind::BoolXor(_, _) = &expr.kind {
        let (Some(a), Some(b)) = (known_bool(&a), known_bool(&b)) else {
            return Ok(None);
        };
        return Ok(Some(Some(Value::Bool(match &expr.kind {
            ExprKind::BoolAnd(_, _) => a && b,
            ExprKind::BoolOr(_, _) => a || b,
            _ => a != b,
        }))));
    }
    let (Some(Some(a)), Some(Some(b))) = (a, b) else {
        return Ok(None);
    };
    Ok(match &expr.kind {
        ExprKind::Binary(op, _, _) => arithmetic(op, &expr.ty, a, b).ok().map(Some),
        ExprKind::Ult(_, _) => Some(Some(crate::expression::evaluate::unsigned_less_than(
            &a, &b,
        )?)),
        _ => None,
    })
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
    /// Returns what the analysis knows of an expression; its frame is repeated for each level.
    pub(super) fn expression(&mut self, expr: &Expr, env: &Constants) -> Result<Known> {
        self.tick()?;
        match &expr.kind {
            ExprKind::Unit => Ok(Some(None)),
            ExprKind::Literal(v) => Ok(Some(Some(v.clone()))),
            ExprKind::Ref(n) => Ok(env.get(n).cloned().unwrap_or(None)),
            ExprKind::Disclose(x) => self.expression(x, env),
            ExprKind::Cast(x) => self.cast(&expr.ty, x, env),
            ExprKind::Binary(_, a, b)
            | ExprKind::BoolAnd(a, b)
            | ExprKind::BoolOr(a, b)
            | ExprKind::BoolXor(a, b)
            | ExprKind::Ult(a, b)
            | ExprKind::Eq(_, a, b) => self.operation(expr, a, b, env),
            ExprKind::And(a, b) => self.lazy_boolean(false, a, b, env),
            ExprKind::Or(a, b) => self.lazy_boolean(true, a, b, env),
            ExprKind::If(c, a, b) | ExprKind::Select(c, a, b) => {
                self.choice(&expr.ty, [c, a, b], env)
            }
            ExprKind::Call(id, args) => self.call(id, args, env),
            ExprKind::Witness(_)
            | ExprKind::WitnessCall { .. }
            | ExprKind::Composite { .. }
            | ExprKind::Project { .. }
            | ExprKind::Index { .. }
            | ExprKind::Hash(_, _, _)
            | ExprKind::Curve(_, _)
            | ExprKind::Bytes(_, _)
            | ExprKind::FabOperation { .. } => Ok(None),
            ExprKind::ForeignEncodedField(value, _) => {
                self.expression(value, env)?;
                Ok(None)
            }
        }
    }
    #[inline(never)]
    fn cast(&mut self, ty: &Type, value: &Expr, env: &Constants) -> Result<Known> {
        let value = self.expression(value, env)?;
        Ok(known_cast(ty, value))
    }
    #[inline(never)]
    fn operation(&mut self, expr: &Expr, a: &Expr, b: &Expr, env: &Constants) -> Result<Known> {
        let a = self.expression(a, env)?;
        let b = self.expression(b, env)?;
        known_operation(expr, a, b)
    }
    #[inline(never)]
    fn truth(&mut self, value: &Expr, env: &Constants) -> Result<Option<bool>> {
        Ok(known_bool(&self.expression(value, env)?))
    }
    #[inline(never)]
    fn lazy_boolean(&mut self, or: bool, a: &Expr, b: &Expr, env: &Constants) -> Result<Known> {
        let a = self.truth(a, env)?;
        if a == Some(or) {
            return Ok(Some(Some(Value::Bool(or))));
        }
        let b = self.expression(b, env)?;
        if a.is_some() || known_bool(&b) == Some(or) {
            return Ok(b);
        }
        Ok(None)
    }
    #[inline(never)]
    fn choice(
        &mut self,
        ty: &Type,
        [condition, yes, no]: [&Expr; 3],
        env: &Constants,
    ) -> Result<Known> {
        match self.truth(condition, env)? {
            Some(true) => self.cast(ty, yes, env),
            Some(false) => self.cast(ty, no, env),
            None => self.either(ty, yes, no, env),
        }
    }
    #[inline(never)]
    fn either(&mut self, ty: &Type, yes: &Expr, no: &Expr, env: &Constants) -> Result<Known> {
        let yes = self.cast(ty, yes, env)?;
        let no = self.cast(ty, no, env)?;
        Ok(known_merge(vec![yes, no]))
    }
    #[inline(never)]
    fn call(&mut self, id: &str, args: &[Arc<Expr>], env: &Constants) -> Result<Known> {
        let f = self.functions[id].clone();
        let mut local = BTreeMap::new();
        for ((n, t), a) in f.signature.parameters.iter().zip(args) {
            local.insert(n.clone(), self.cast(t, a, env)?);
        }
        let mut flow = self.body(&f.body, &local, &f.signature.result)?;
        if flow.falls {
            flow.returns.push(Some(None));
        }
        Ok(known_merge(flow.returns))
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
