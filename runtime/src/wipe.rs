use serde_json::Value as Json;
use std::hint::black_box;
use zeroize::Zeroize;

/// Overwrite every leaf and turn numbers and Booleans into null. A byte string arrives as an
/// array of numbers, so numbers are as private as text.
pub(crate) fn wipe_json(value: &mut Json) {
    match value {
        Json::String(text) => return text.zeroize(),
        Json::Array(items) => return items.iter_mut().for_each(wipe_json),
        Json::Object(items) => return items.values_mut().for_each(wipe_json),
        Json::Number(number) => {
            *number = 0.into();
            // The next write replaces the number, so keep the compiler from dropping this one.
            black_box(&*number);
        }
        Json::Bool(flag) => flag.zeroize(),
        Json::Null => {}
    }
    *value = Json::Null;
}
