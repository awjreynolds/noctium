#![allow(dead_code)]

use std::{collections::BTreeMap, fmt::Display};

/// Fails unless the call is refused for the expected reason.
#[track_caller]
pub fn refused<T, E: Display>(result: Result<T, E>, reason: &str) {
    refused_in("call", result, reason);
}

/// `refused` for one case of a loop. The failure names the case.
#[track_caller]
pub fn refused_in<T, E: Display>(case: impl Display, result: Result<T, E>, reason: &str) {
    refusal(case, result, reason);
}

#[track_caller]
fn refusal<T, E: Display>(case: impl Display, result: Result<T, E>, reason: &str) -> String {
    assert!(!reason.is_empty(), "the expected reason is empty");
    let Err(error) = result else {
        panic!("{case}: accepted, but expected: {reason}");
    };
    let error = format!("{error:#}");
    assert!(
        error.contains(reason),
        "{case}: expected {reason:?}, but refused by: {error}"
    );
    error
}

/// The refusals of one run by case, for the report that the run prints.
#[derive(Default)]
pub struct Refusals(BTreeMap<String, String>);

impl Refusals {
    #[track_caller]
    pub fn add<T, E: Display>(&mut self, case: &str, result: Result<T, E>, reason: &str) {
        let given = refusal(case, result, reason);
        assert!(
            self.0.insert(case.into(), given).is_none(),
            "{case}: refused twice"
        );
    }

    pub fn reasons(&self) -> &BTreeMap<String, String> {
        &self.0
    }
}
