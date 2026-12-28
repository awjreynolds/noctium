use super::assertion::AuthoredAssertionFailure;
use super::operations::FabArgumentKind;
use super::types::Type;
use crate::{ScalarType, Value, witness};
use std::collections::BTreeSet;
use std::sync::Arc;

#[derive(Clone)]
pub(super) struct Expr {
    pub(super) ty: Type,
    pub(super) kind: ExprKind,
}

#[derive(Clone)]
pub(super) enum ExprKind {
    Unit,
    Literal(Value),
    Ref(String),
    Binary(String, Arc<Expr>, Arc<Expr>),
    BoolAnd(Arc<Expr>, Arc<Expr>),
    BoolOr(Arc<Expr>, Arc<Expr>),
    BoolXor(Arc<Expr>, Arc<Expr>),
    Ult(Arc<Expr>, Arc<Expr>),
    Eq(Type, Arc<Expr>, Arc<Expr>),
    Cast(Arc<Expr>),
    Disclose(Arc<Expr>),
    Select(Arc<Expr>, Arc<Expr>, Arc<Expr>),
    If(Arc<Expr>, Arc<Expr>, Arc<Expr>),
    And(Arc<Expr>, Arc<Expr>),
    Or(Arc<Expr>, Arc<Expr>),
    Hash(String, Arc<Expr>, Arc<Expr>),
    Curve(String, Vec<Arc<Expr>>),
    ForeignEncodedField(Arc<Expr>, usize),
    Bytes(String, Vec<Arc<Expr>>),
    FabOperation {
        parameters: Vec<ScalarType>,
        result: ScalarType,
        expression: crate::Expr,
        argument_kinds: Vec<FabArgumentKind>,
        arguments: Vec<Arc<Expr>>,
    },
    Call(String, Vec<Arc<Expr>>),
    Witness(String),
    WitnessCall {
        name: String,
        site: String,
        arguments: Vec<Arc<Expr>>,
    },
    Composite {
        token: String,
        leaves: Vec<Arc<Expr>>,
    },
    Project {
        value: Arc<Expr>,
        projection: witness::Projection,
    },
    Index {
        value: Arc<Expr>,
        index: Arc<Expr>,
    },
}
#[derive(Clone)]
pub(super) enum Stmt {
    Bind(String, Type, Arc<Expr>),
    Evaluate(Arc<Expr>),
    Assert(Arc<Expr>, Option<AuthoredAssertionFailure>),
    Return(Option<Arc<Expr>>),
    If(Arc<Expr>, Arc<Block>, Arc<Block>),
    Stage(String, String, String, Arc<Expr>),
}
#[derive(Clone, Default)]
pub(super) struct Block {
    pub(super) statements: Vec<Stmt>,
    pub(super) must_return: bool,
    pub(super) may_return: bool,
}
#[derive(Clone)]
pub(super) struct Signature {
    pub(super) parameters: Vec<(String, Type)>,
    pub(super) result: Type,
}
pub(super) struct Function {
    pub(super) signature: Signature,
    pub(super) body: Arc<Block>,
    pub(super) calls: Vec<String>,
    pub(super) witness_sites: BTreeSet<String>,
    pub(super) nodes: usize,
    pub(super) depth: usize,
}
