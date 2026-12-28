use super::{MAGIC, MAX_LEAVES, MAX_TRANSPORT_BYTES, Schema, add, decimal, mul};
use anyhow::{Result, anyhow, ensure};
use num_bigint::BigUint;
use zeroize::Zeroize;

fn read_u32(bytes: &[u8], at: &mut usize) -> Result<usize> {
    let end = add(*at, 4)?;
    let part: [u8; 4] = bytes
        .get(*at..end)
        .ok_or_else(|| anyhow!("truncated aggregate wire header"))?
        .try_into()
        .map_err(|_| anyhow!("truncated aggregate wire header"))?;
    *at = end;
    Ok(u32::from_le_bytes(part) as usize)
}

impl Schema {
    pub fn encode_json_value(&self, json: &[u8]) -> Result<Vec<u8>> {
        let leaves = self.flatten_value(json)?;
        let mut output =
            Vec::with_capacity(MAGIC.len() + 8 + self.fingerprint.len() + leaves.len() * 32);
        output.extend_from_slice(MAGIC);
        output.extend_from_slice(&(self.fingerprint.len() as u32).to_le_bytes());
        output.extend_from_slice(self.fingerprint.as_bytes());
        output.extend_from_slice(&(leaves.len() as u32).to_le_bytes());
        for leaf in leaves {
            let mut bytes = leaf.to_bytes_le();
            bytes.resize(32, 0);
            output.extend_from_slice(&bytes);
            bytes.zeroize();
        }
        ensure!(
            output.len() <= MAX_TRANSPORT_BYTES,
            "aggregate wire transport limit exceeded"
        );
        Ok(output)
    }
    pub fn decode_wire(&self, wire: &[u8]) -> Result<Vec<u8>> {
        self.require_numeric_wire()?;
        ensure!(
            wire.len() <= MAX_TRANSPORT_BYTES && wire.starts_with(MAGIC),
            "invalid aggregate wire header"
        );
        let mut at = MAGIC.len();
        let fingerprint_length = read_u32(wire, &mut at)?;
        let end = at
            .checked_add(fingerprint_length)
            .ok_or_else(|| anyhow!("aggregate wire length overflow"))?;
        ensure!(
            wire.get(at..end) == Some(self.fingerprint.as_bytes()),
            "aggregate wire type fingerprint mismatch"
        );
        at = end;
        let count = read_u32(wire, &mut at)?;
        ensure!(
            count == self.counts().leaves && count <= MAX_LEAVES,
            "aggregate wire leaf count mismatch"
        );
        ensure!(
            wire.len() == add(at, mul(count, 32)?)?,
            "truncated or trailing aggregate wire data"
        );
        let modulus = decimal(crate::MODULUS)?;
        let mut leaves = Vec::with_capacity(count);
        for chunk in wire[at..].as_chunks::<32>().0 {
            let number = BigUint::from_bytes_le(chunk);
            ensure!(number < modulus, "noncanonical aggregate field bytes");
            leaves.push(number);
        }
        self.render_value(&leaves)
    }
}
