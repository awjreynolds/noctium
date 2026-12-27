use std::path::PathBuf;

#[track_caller]
pub fn input_path(variable: &str, content: &str) -> PathBuf {
    std::env::var_os(variable)
        .unwrap_or_else(|| panic!("missing input: set {variable} to {content}"))
        .into()
}
