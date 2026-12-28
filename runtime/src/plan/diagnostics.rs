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
