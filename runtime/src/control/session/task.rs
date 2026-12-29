use super::super::assertion::AuthoredAssertionFailure;
use super::super::operations::{BooleanOperation, FabArgumentKind};
use super::super::syntax::{Block, Expr};
use super::super::types::Type;
use super::tracked::{Env, Tracked};
use crate::{ScalarType, witness};
use std::sync::Arc;

pub(super) enum Task {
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
