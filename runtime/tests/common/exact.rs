use std::fmt::Display;

#[track_caller]
pub fn refused<T, E: Display>(result: Result<T, E>, expected: &str) {
    refused_in("call", result, expected);
}

#[track_caller]
pub fn refused_in<T, E: Display>(case: impl Display, result: Result<T, E>, expected: &str) {
    let Err(error) = result else {
        panic!("{case}: accepted, expected {expected}");
    };
    assert_eq!(format!("{error:#}"), expected, "{case}");
}
