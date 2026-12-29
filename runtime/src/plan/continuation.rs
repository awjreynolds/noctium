use crate::expression::Expr;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Field {
    pub(crate) name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) nominal: Option<String>,
    #[serde(rename = "type")]
    pub(crate) ty: String,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Layout {
    pub(crate) interface: String,
    pub(crate) method: String,
    pub(crate) parameters: Vec<Field>,
    #[serde(
        default,
        rename = "resultGroup",
        skip_serializing_if = "Option::is_none"
    )]
    pub(crate) result_group: Option<String>,
    pub(crate) returns: Vec<Field>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct Site {
    pub(crate) id: usize,
    pub(crate) span: super::diagnostics::AssertionSpan,
    pub(crate) guard: Expr,
    pub(crate) target: Expr,
    pub(crate) arguments: Vec<Expr>,
    pub(crate) layout: Layout,
    pub(crate) interface_digest: String,
    pub(crate) opening: String,
    pub(crate) wires: Vec<String>,
}
