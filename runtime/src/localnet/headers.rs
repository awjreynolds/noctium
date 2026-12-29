use super::error::{Error, Result, check};
use serde_json::Value as Json;

pub(super) fn block_number(header: &Json) -> Result<u64> {
    let number = header["number"].as_str().ok_or(Error::Response)?;
    u64::from_str_radix(number.trim_start_matches("0x"), 16).map_err(|_| Error::Response)
}

/// Refuse a finalized head that contradicts the snapshot this node already replayed. A node that
/// moved behind it could hide an inclusion and make a landed attempt look pending.
pub(super) fn check_observed_head(
    known: Option<(u64, String)>,
    height: u64,
    hash: &str,
) -> Result<()> {
    let Some((known_height, known_hash)) = known else {
        return Ok(());
    };
    check(
        height > known_height || (height == known_height && hash == known_hash),
        Error::Replay,
    )
}

pub(super) fn validate_parent(previous: Option<&str>, parent: &str) -> Result<()> {
    check(previous.is_none_or(|hash| hash == parent), Error::Replay)
}
pub(super) fn validate_finalized_tip(last: Option<&str>, finalized: &str) -> Result<()> {
    check(last.is_none_or(|hash| hash == finalized), Error::Replay)
}
