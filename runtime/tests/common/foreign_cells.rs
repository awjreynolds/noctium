use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use noctium_runtime::{
    field_value,
    foreign::{ForeignFamily, ForeignRole, ForeignType},
};
use transient_crypto::curve::Fr;

/// Compact's alignment of a stored foreign value, written out here so that the tests do not
/// take it from the runtime.
fn compact_widths(ty: ForeignType) -> &'static [Option<u32>] {
    match (ty.family(), ty.role()) {
        (ForeignFamily::Curve25519, ForeignRole::Scalar) => &[Some(26), Some(7)],
        (_, ForeignRole::Base | ForeignRole::Scalar) => &[Some(24), Some(8)],
        (ForeignFamily::Curve25519, ForeignRole::Point) => &[Some(24), Some(8), Some(24), Some(8)],
        (_, ForeignRole::Point) => &[Some(24), Some(8), Some(24), Some(8), None],
    }
}

/// Build the cell that Compact stores for these encoded limbs.
pub fn compact_cell(ty: ForeignType, limbs: &[Fr]) -> AlignedValue {
    let widths = compact_widths(ty);
    assert_eq!(limbs.len(), widths.len());
    let atoms: Vec<_> = limbs
        .iter()
        .zip(widths)
        .map(|(limb, width)| match width {
            None => field_value(*limb),
            Some(length) => AlignedValue::new(
                FabValue(vec![ValueAtom(limb.as_le_bytes()).normalize()]),
                Alignment::singleton(AlignmentAtom::Bytes { length: *length }),
            )
            .expect("limb fits its byte width"),
        })
        .collect();
    AlignedValue::concat(atoms.iter())
}
