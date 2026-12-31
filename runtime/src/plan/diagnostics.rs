use serde::Deserialize;
use serde_json::Value;

const ASSERTION: &str = "assertThen";

#[derive(Clone, Debug, Deserialize)]
pub struct AssertionDiagnostic {
    pub message: String,
    pub span: AssertionSpan,
}

#[derive(Clone, Debug, Deserialize, serde::Serialize)]
pub struct AssertionSpan {
    pub file: String,
    pub line: u64,
    pub column: u64,
}

impl AssertionDiagnostic {
    pub(crate) fn site(&self) -> (&str, u64, u64) {
        (&self.span.file, self.span.line, self.span.column)
    }

    pub(crate) fn describe(&self) -> String {
        format!(
            "{}:{}:{}: {}",
            self.span.file, self.span.line, self.span.column, self.message
        )
    }
}

/// Returns the number of assertions inside the expressions of a value.
pub(crate) fn assertions_in_expressions(value: &Value) -> usize {
    match value {
        Value::Object(fields) => {
            let own = fields.contains_key(ASSERTION) || value["tag"] == ASSERTION;
            usize::from(own)
                + fields
                    .values()
                    .map(assertions_in_expressions)
                    .sum::<usize>()
        }
        Value::Array(items) => items.iter().map(assertions_in_expressions).sum(),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => 0,
    }
}
