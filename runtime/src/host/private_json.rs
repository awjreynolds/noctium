//! Erasure and exact-size encoding for private JSON values.
use serde::{Deserialize, Serialize};
use serde_json::Value as Json;
use std::{
    collections::BTreeMap,
    hint::black_box,
    io::{Result as IoResult, Write},
    ops::{Deref, DerefMut},
};
use zeroize::{Zeroize, Zeroizing};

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

pub(crate) trait Wipe {
    fn wipe(&mut self);
}
impl Wipe for Json {
    fn wipe(&mut self) {
        wipe_json(self);
    }
}
impl Wipe for BTreeMap<String, Json> {
    fn wipe(&mut self) {
        self.values_mut().for_each(wipe_json);
    }
}

/// A decoded private value that is wiped on every path that does not take it.
#[derive(Deserialize)]
#[serde(transparent)]
pub(crate) struct Private<T: Wipe>(T);
impl<T: Wipe> Private<T> {
    pub(crate) fn new(value: T) -> Self {
        Self(value)
    }
}
impl<T: Wipe + Default> Private<T> {
    pub(crate) fn take(mut self) -> T {
        std::mem::take(&mut self.0)
    }
}
impl<T: Wipe> Deref for Private<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}
impl<T: Wipe> DerefMut for Private<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}
impl<T: Wipe> Drop for Private<T> {
    fn drop(&mut self) {
        self.0.wipe();
    }
}

struct Length(usize);
impl Write for Length {
    fn write(&mut self, bytes: &[u8]) -> IoResult<usize> {
        self.0 += bytes.len();
        Ok(bytes.len())
    }
    fn flush(&mut self) -> IoResult<()> {
        Ok(())
    }
}

/// The encoded length, without an encoded copy.
pub(crate) fn json_length(value: &impl Serialize) -> serde_json::Result<usize> {
    let mut length = Length(0);
    serde_json::to_writer(&mut length, value)?;
    Ok(length.0)
}

/// Encode into one buffer of the exact size, so that growth leaves no copy behind.
pub(crate) fn private_json_bytes(value: &impl Serialize) -> serde_json::Result<Zeroizing<Vec<u8>>> {
    let mut bytes = Zeroizing::new(Vec::with_capacity(json_length(value)?));
    serde_json::to_writer(&mut *bytes, value)?;
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn leaves(value: &Json) -> Vec<&Json> {
        match value {
            Json::Array(items) => items.iter().flat_map(leaves).collect(),
            Json::Object(items) => items.values().flat_map(leaves).collect(),
            leaf => vec![leaf],
        }
    }

    #[test]
    fn every_private_leaf_is_cleared() {
        let secret: Vec<u8> = (1..=32).collect();
        let mut value = json!({
            "key": {"kind": "bytes", "values": secret},
            "flag": true,
            "text": "secret",
            "ratio": 1.5,
        });
        wipe_json(&mut value);
        let leaves = leaves(&value);
        assert_eq!(leaves.len(), 36);
        for leaf in leaves {
            assert!(
                leaf.is_null() || leaf.as_str().is_some_and(str::is_empty),
                "{leaf}"
            );
        }
    }

    #[test]
    fn a_staged_write_wipes_its_key_and_value() {
        let mut stage: super::super::Stage = serde_json::from_value(json!({
            "abiVersion": 1, "operation": "private_state.stage.v1", "capability": "store",
            "key": "claims/secret", "type": "Native", "value": {"kind": "bytes", "values": [7, 9]}
        }))
        .unwrap();
        stage.wipe();
        assert_eq!(stage.key, "");
        assert!(
            stage.value["values"]
                .as_array()
                .is_none_or(|bytes| { bytes.iter().all(Json::is_null) })
        );
        assert!(
            !serde_json::to_string(&stage.value)
                .unwrap()
                .contains(['7', '9'])
        );
    }

    #[test]
    fn a_private_encoding_never_grows_its_buffer() {
        let value = json!({"key": [1, 255, true, "\u{e9}\n"], "nested": {"text": "secret"}});
        let encoded = serde_json::to_vec(&value).unwrap();
        assert_eq!(json_length(&value).unwrap(), encoded.len());
        let bytes = private_json_bytes(&value).unwrap();
        assert_eq!(*bytes, encoded);
        assert_eq!(bytes.capacity(), encoded.len());
    }

    #[test]
    fn a_private_value_is_wiped_unless_it_is_taken() {
        struct Seen(std::rc::Rc<std::cell::Cell<usize>>);
        impl Default for Seen {
            fn default() -> Self {
                Self(std::rc::Rc::default())
            }
        }
        impl Wipe for Seen {
            fn wipe(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }
        let wipes = std::rc::Rc::default();
        drop(Private(Seen(std::rc::Rc::clone(&wipes))));
        assert_eq!(wipes.get(), 1);
        let taken = Private(Seen(std::rc::Rc::clone(&wipes))).take();
        assert_eq!(wipes.get(), 1);
        drop(taken);
    }
}
