use super::{MAGIC, MAX_TRANSPORT_BYTES, Schema, decimal};
use anyhow::{Result, anyhow, bail, ensure};
use num_bigint::BigUint;
use std::collections::BTreeMap;

impl Schema {
    pub fn flatten_leaves_json(&self, json: &[u8]) -> Result<Vec<serde_json::Value>> {
        let (numbers, opaque) = self.flatten_value_with_opaque(json)?;
        let types = self.leaf_types()?;
        ensure!(
            numbers.len() == types.len(),
            "aggregate leaf type count mismatch"
        );
        numbers
            .into_iter()
            .zip(types)
            .enumerate()
            .map(|(index, (number, ty))| {
                if let Some(value) = opaque.get(&index) {
                    Ok(value.clone())
                } else {
                    match ty.as_str() {
                        "Native" => Ok(serde_json::Value::String(number.to_str_radix(10))),
                        "Bool" => {
                            ensure!(
                                number <= BigUint::from(1u8),
                                "noncanonical aggregate Boolean"
                            );
                            Ok(serde_json::Value::Bool(number == BigUint::from(1u8)))
                        }
                        _ => Ok(serde_json::Value::String(number.to_str_radix(10))),
                    }
                }
            })
            .collect()
    }

    pub fn from_leaf_json(&self, leaves: &[serde_json::Value]) -> Result<Vec<u8>> {
        if self.has_opaque_leaves() {
            return self.from_typed_return_leaves_json(leaves);
        }
        self.require_numeric_wire()?;
        let types = self.leaf_types()?;
        ensure!(leaves.len() == types.len(), "aggregate leaf count mismatch");
        let modulus = decimal(crate::MODULUS)?;
        let wire_capacity = MAGIC
            .len()
            .checked_add(8)
            .and_then(|size| size.checked_add(self.fingerprint.len()))
            .and_then(|size| size.checked_add(leaves.len().checked_mul(32)?))
            .ok_or_else(|| anyhow!("aggregate wire size overflow"))?;
        ensure!(
            wire_capacity <= MAX_TRANSPORT_BYTES,
            "aggregate wire transport limit exceeded"
        );
        let mut wire = zeroize::Zeroizing::new(Vec::with_capacity(wire_capacity));
        wire.extend_from_slice(MAGIC);
        wire.extend_from_slice(
            &u32::try_from(self.fingerprint.len())
                .map_err(|_| anyhow!("aggregate fingerprint length overflow"))?
                .to_le_bytes(),
        );
        wire.extend_from_slice(self.fingerprint.as_bytes());
        wire.extend_from_slice(
            &u32::try_from(leaves.len())
                .map_err(|_| anyhow!("aggregate leaf count overflow"))?
                .to_le_bytes(),
        );
        for (leaf, ty) in leaves.iter().zip(types) {
            let number = match ty.as_str() {
                "Bool" => BigUint::from(u8::from(
                    leaf.as_bool()
                        .ok_or_else(|| anyhow!("expected aggregate Boolean leaf"))?,
                )),
                _ => {
                    let text = leaf
                        .as_str()
                        .ok_or_else(|| anyhow!("expected aggregate decimal leaf"))?;
                    decimal(text)?
                }
            };
            ensure!(number < modulus, "aggregate leaf outside the native field");
            let mut bytes = zeroize::Zeroizing::new(number.to_bytes_le());
            ensure!(bytes.len() <= 32, "aggregate field leaf too large");
            bytes.resize(32, 0);
            wire.extend_from_slice(&bytes);
        }
        ensure!(
            wire.len() <= MAX_TRANSPORT_BYTES,
            "aggregate wire transport limit exceeded"
        );
        self.decode_wire(&wire)
    }

    pub fn from_native_leaves_json(&self, native_leaves: &[serde_json::Value]) -> Result<Vec<u8>> {
        self.require_numeric_wire()?;
        let types = self.leaf_types()?;
        ensure!(
            native_leaves.len() == types.len(),
            "aggregate native leaf count mismatch"
        );
        let modulus = decimal(crate::MODULUS)?;
        let mut leaves = Vec::with_capacity(types.len());
        for (value, ty) in native_leaves.iter().zip(types) {
            let Some(text) = value.as_str() else {
                leaves.iter_mut().for_each(crate::wipe::wipe_json);
                bail!("expected canonical Native return decimal");
            };
            let number = match decimal(text) {
                Ok(number) if number < modulus => number,
                Ok(_) => {
                    leaves.iter_mut().for_each(crate::wipe::wipe_json);
                    bail!("Native return outside the field");
                }
                Err(error) => {
                    leaves.iter_mut().for_each(crate::wipe::wipe_json);
                    return Err(error);
                }
            };
            if ty == "Bool" {
                if number > BigUint::from(1u8) {
                    leaves.iter_mut().for_each(crate::wipe::wipe_json);
                    bail!("noncanonical aggregate Boolean return");
                }
                leaves.push(serde_json::Value::Bool(number == BigUint::from(1u8)));
            } else {
                leaves.push(serde_json::Value::String(text.to_owned()));
            }
        }
        let rendered = self.from_leaf_json(&leaves);
        leaves.iter_mut().for_each(crate::wipe::wipe_json);
        rendered
    }

    /// Reconstruct a logical aggregate result from typed return leaves. Opaque leaves remain
    /// typed JSON values and never enter the aggregate's numeric wire format.
    pub(crate) fn from_typed_return_leaves_json(
        &self,
        return_leaves: &[serde_json::Value],
    ) -> Result<Vec<u8>> {
        if !self.has_opaque_leaves() {
            return self.from_native_leaves_json(return_leaves);
        }
        let types = self.leaf_types()?;
        ensure!(
            return_leaves.len() == types.len(),
            "aggregate typed return leaf count mismatch"
        );
        let mut numeric = Vec::with_capacity(types.len());
        let mut opaque = BTreeMap::new();
        for (index, (value, ty)) in return_leaves.iter().zip(types).enumerate() {
            let parsed = crate::ScalarType::parse(&ty)?;
            match parsed {
                crate::ScalarType::OpaqueBytes | crate::ScalarType::OpaqueString => {
                    let typed = crate::value::input_value(&ty, value)?;
                    opaque.insert(index, typed.public_json());
                    numeric.push(BigUint::from(0u8));
                }
                crate::ScalarType::Bool => {
                    let number = match value {
                        serde_json::Value::Bool(value) => BigUint::from(u8::from(*value)),
                        _ => {
                            let text = value
                                .as_str()
                                .ok_or_else(|| anyhow!("expected Boolean return leaf"))?;
                            decimal(text)?
                        }
                    };
                    ensure!(number <= BigUint::from(1u8), "noncanonical Boolean return");
                    numeric.push(number);
                }
                crate::ScalarType::Native => {
                    let text = value
                        .as_str()
                        .ok_or_else(|| anyhow!("expected Native return decimal"))?;
                    let field = crate::canonical_field(text)?;
                    numeric.push(BigUint::from_bytes_le(&field.as_le_bytes()));
                }
                crate::ScalarType::UInt(maximum) => {
                    let text = value
                        .as_str()
                        .ok_or_else(|| anyhow!("expected Native UInt return decimal"))?;
                    numeric.push(crate::canonical_unsigned(text, &maximum)?);
                }
                _ => bail!("unsupported typed aggregate return leaf"),
            }
        }
        self.render_value_with_opaque(&numeric, &opaque)
    }
}
