use crate::expression::Expr;
use serde::de::{Deserializer, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Serialize};
use std::fmt;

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
    #[serde(
        default,
        rename = "argumentGroup",
        skip_serializing_if = "Option::is_none"
    )]
    pub(crate) argument_group: Option<String>,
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

#[derive(Clone, Debug)]
pub(crate) enum Arguments<T> {
    Ordered(Vec<T>),
    Record(Vec<(String, T)>),
}

impl<'de> Deserialize<'de> for Arguments<Expr> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserializer.deserialize_any(ArgumentsVisitor)
    }
}

struct ArgumentsVisitor;

impl<'de> Visitor<'de> for ArgumentsVisitor {
    type Value = Arguments<Expr>;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a list of scalar arguments or one argument record")
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut items: A) -> Result<Self::Value, A::Error> {
        let mut values = Vec::new();
        while let Some(value) = items.next_element()? {
            values.push(value);
        }
        Ok(Arguments::Ordered(values))
    }

    fn visit_map<A: MapAccess<'de>>(self, mut items: A) -> Result<Self::Value, A::Error> {
        let mut members = Vec::new();
        while let Some(member) = items.next_entry()? {
            members.push(member);
        }
        Ok(Arguments::Record(members))
    }
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct Site {
    pub(crate) id: usize,
    pub(crate) span: super::diagnostics::AssertionSpan,
    pub(crate) guard: Expr,
    pub(crate) target: Expr,
    pub(crate) arguments: Arguments<Expr>,
    pub(crate) layout: Layout,
    pub(crate) interface_digest: String,
    pub(crate) opening: String,
    pub(crate) wires: Vec<String>,
}
