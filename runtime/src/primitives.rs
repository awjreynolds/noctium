use anyhow::{Result, anyhow, ensure};
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue};
use num_bigint::BigUint;
use onchain_runtime::ops::Op;
use onchain_runtime::result_mode::ResultModeVerify;
use storage::db::InMemoryDB;
use transient_crypto::curve::Fr;

pub const MAX_HASH_TO_CURVE_FIELDS: usize = 1024;
pub const MAX_TRANSIENT_HASH_FIELDS: usize = 1024;
pub const MODULUS: &str =
    "52435875175126190479447740508185965837690552500527637822603658699938581184513";
pub type Db = InMemoryDB;
pub type Program = Vec<Op<ResultModeVerify, Db>>;
pub fn canonical_field(text: &str) -> Result<Fr> {
    ensure!(
        !text.is_empty()
            && text.len() <= MODULUS.len()
            && text.bytes().all(|b| b.is_ascii_digit())
            && (text == "0" || !text.starts_with('0')),
        "Native input must be a canonical decimal string"
    );
    let n =
        BigUint::parse_bytes(text.as_bytes(), 10).ok_or_else(|| anyhow!("invalid Native input"))?;
    ensure!(
        n < BigUint::parse_bytes(MODULUS.as_bytes(), 10).unwrap(),
        "Native input out of range"
    );
    Fr::from_le_bytes(&n.to_bytes_le()).ok_or_else(|| anyhow!("invalid Native encoding"))
}
pub fn field_decimal(n: Fr) -> String {
    BigUint::from_bytes_le(&n.as_le_bytes()).to_str_radix(10)
}
pub fn field_value(n: Fr) -> AlignedValue {
    AlignedValue {
        value: FabValue(vec![n.into()]),
        alignment: Alignment::singleton(AlignmentAtom::Field),
    }
}

pub const CONTRACT_SEGMENT: u16 = 1;

pub const MAX_BYTE_OPERATION_LENGTH: usize = 1024;

// Real retained claim: 456,374 private request bytes, 3,852 response bytes, 4,433 attached bytes.
pub const MAX_BYTES: usize = 1_048_576;

/// Maximum tagged ContractState snapshot accepted at native and proof boundaries.
/// The admission test measures 1 MiB of raw OpaqueBytes across FAB map chunks plus
/// tagged state metadata at 1,053,037 bytes. Plan schema has a separate 1 MiB limit.
pub const MAX_CONTRACT_STATE_BYTES: usize = 2 * 1_048_576;
