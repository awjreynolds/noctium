use std::fmt::Display;

#[track_caller]
pub fn refused<T, E: Display>(result: Result<T, E>, expected: &str) {
    let Err(error) = result else {
        panic!("accepted, expected {expected}");
    };
    assert_eq!(format!("{error:#}"), expected);
}
