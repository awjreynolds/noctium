use serde::Deserialize;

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
