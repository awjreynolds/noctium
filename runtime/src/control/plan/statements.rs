use super::super::assertion::assertion_shape;
use super::super::descriptor::{field, host_identifier, host_key, list, name, shape, text};
use super::super::limits::MAX_ARGUMENTS;
use super::super::syntax::{Block, Stmt};
use super::super::types::{Type, parse_type, subtype};
use super::expressions::Parser;
use crate::{ScalarType, witness};
use anyhow::{Result, bail, ensure};
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

impl Parser<'_> {
    pub(super) fn block(
        &mut self,
        values: &[Json],
        initial: &BTreeMap<String, Type>,
        result: &Type,
        depth: usize,
    ) -> Result<Arc<Block>> {
        let mut env = initial.clone();
        let mut block = Block::default();
        for value in values {
            self.tick(depth)?;
            let tag = text(value, "tag")?;
            let stmt = match tag {
                "bind" => {
                    shape(value, &["tag", "name", "type", "value"], true)?;
                    let n = name(text(value, "name")?)?;
                    ensure!(!env.contains_key(&n), "duplicate control local");
                    let t = parse_type(text(value, "type")?, self.registry)?;
                    let x = self.expr(field(value, "value")?, &env, depth + 1)?;
                    ensure!(subtype(&x.ty, &t), "control binding type");
                    env.insert(n.clone(), t.clone());
                    Stmt::Bind(n, t, x)
                }
                "evaluate" => {
                    shape(value, &["tag", "value"], true)?;
                    Stmt::Evaluate(self.expr(field(value, "value")?, &env, depth + 1)?)
                }
                "assert" => {
                    let message = assertion_shape(value)?;
                    let x = self.expr(field(value, "condition")?, &env, depth + 1)?;
                    ensure!(
                        x.ty == Type::Scalar(ScalarType::Bool),
                        "control assertion requires Boolean"
                    );
                    Stmt::Assert(x, message)
                }
                "return" => {
                    shape(value, &["tag", "value"], true)?;
                    let x = if field(value, "value")?.is_null() {
                        None
                    } else {
                        Some(self.expr(field(value, "value")?, &env, depth + 1)?)
                    };
                    ensure!(
                        subtype(
                            &x.as_ref().map(|x| x.ty.clone()).unwrap_or(Type::Unit),
                            result
                        ),
                        "control return type"
                    );
                    block.must_return = true;
                    block.may_return = true;
                    Stmt::Return(x)
                }
                "if" => {
                    shape(value, &["tag", "condition", "yes", "no"], true)?;
                    let c = self.expr(field(value, "condition")?, &env, depth + 1)?;
                    ensure!(
                        c.ty == Type::Scalar(ScalarType::Bool),
                        "control Boolean required"
                    );
                    let yes = self.block(list(value, "yes")?, &env, result, depth + 1)?;
                    let no = self.block(list(value, "no")?, &env, result, depth + 1)?;
                    block.must_return |= yes.must_return && no.must_return;
                    block.may_return |= yes.may_return || no.may_return;
                    Stmt::If(c, yes, no)
                }
                "stage" => {
                    shape(value, &["tag", "capability", "key", "type", "value"], true)?;
                    let t = text(value, "type")?.to_owned();
                    let target = parse_type(&t, self.registry)?;
                    let x = self.expr(field(value, "value")?, &env, depth + 1)?;
                    ensure!(subtype(&x.ty, &target), "control private stage type");
                    {
                        let cap = text(value, "capability")?;
                        let key = text(value, "key")?;
                        ensure!(
                            host_identifier(cap) && host_key(key),
                            "invalid control stage descriptor"
                        );
                        Stmt::Stage(cap.into(), key.into(), t, x)
                    }
                }
                _ => bail!("unsupported control statement"),
            };
            block.statements.push(stmt);
        }
        Ok(Arc::new(block))
    }
}
pub(super) fn parse_parameters(
    v: &Json,
    registry: &witness::Registry,
) -> Result<Vec<(String, Type)>> {
    let values = list(v, "parameters")?;
    ensure!(values.len() <= MAX_ARGUMENTS, "control parameter limit");
    let mut names = BTreeSet::new();
    values
        .iter()
        .map(|v| {
            shape(v, &["name", "type"], false)?;
            let n = name(text(v, "name")?)?;
            ensure!(names.insert(n.clone()), "duplicate control parameter");
            let t = parse_type(text(v, "type")?, registry)?;
            Ok((n, t))
        })
        .collect()
}
