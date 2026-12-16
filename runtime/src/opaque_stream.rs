//! Host-side streaming of the pinned Ledger 9 suffix-01 OpaqueBytes Compress transcript.
//!
//! Pages enter from the end of the byte string toward the start. This lets the
//! implementation preserve Ledger's reverse 31-byte field order without
//! retaining the whole input. The three Poseidon lanes and a partial field
//! carry across page boundaries. This module computes a host value only. It
//! does not construct or verify an on-chain proof.

use anyhow::{Result, ensure};
use midnight_circuits_continuation::hash::poseidon::{
    permutation_cpu, round_skips::PreComputedRoundCPU,
};
use std::sync::OnceLock;
use transient_crypto::curve::{Fr, outer};

const MAX_OPAQUE_BYTES: usize = 1_048_576;
const FIELD_BYTES: usize = 31;

static ROUNDS: OnceLock<PreComputedRoundCPU<outer::Scalar>> = OnceLock::new();

fn permute(state: &mut [Fr; 3]) {
    let mut lanes = state.map(|field| field.0);
    permutation_cpu(ROUNDS.get_or_init(PreComputedRoundCPU::init), &mut lanes);
    *state = lanes.map(Fr);
}

struct SpongeContinuation {
    lanes: [Fr; 3],
    first_rate_field: Option<Fr>,
    expected_fields: usize,
    absorbed_fields: usize,
}

impl SpongeContinuation {
    fn new(field_count: usize) -> Self {
        Self {
            lanes: [Fr::from(0u64), Fr::from(0u64), Fr::from(field_count as u64)],
            first_rate_field: None,
            expected_fields: field_count,
            absorbed_fields: 0,
        }
    }

    fn absorb_field(&mut self, field: Fr) {
        self.absorbed_fields += 1;
        if let Some(first) = self.first_rate_field.take() {
            self.lanes[0] = Fr(self.lanes[0].0 + first.0);
            self.lanes[1] = Fr(self.lanes[1].0 + field.0);
            permute(&mut self.lanes);
        } else {
            self.first_rate_field = Some(field);
        }
    }

    fn finish(mut self) -> Result<Fr> {
        ensure!(
            self.absorbed_fields == self.expected_fields,
            "opaque Compress transcript field count mismatch"
        );
        if let Some(last) = self.first_rate_field.take() {
            self.lanes[0] = Fr(self.lanes[0].0 + last.0);
            permute(&mut self.lanes);
        }
        Ok(self.lanes[0])
    }
}

/// Incremental host evaluation of one suffix-01 OpaqueBytes Compress value.
///
/// Create this with the complete raw byte length. Feed nonempty pages in
/// descending offset order, with each page ending exactly at the prior page's
/// start. For example, feed `(offset=8, bytes[8..])` before `(offset=0,
/// bytes[..8])`. Page boundaries need not align to the 31-byte field encoding
/// or the two-field Poseidon rate.
pub struct OpaqueBytesCompressStream {
    raw_length: usize,
    next_page_end: usize,
    empty_value: bool,
    sponge: Option<SpongeContinuation>,
    pending_reversed_bytes: Vec<u8>,
    next_field_width: usize,
}

impl OpaqueBytesCompressStream {
    /// Starts a stream for an OpaqueBytes value of `raw_length` bytes.
    pub fn new(raw_length: usize) -> Result<Self> {
        ensure!(
            raw_length <= MAX_OPAQUE_BYTES,
            "opaque byte value exceeds native limit"
        );

        if raw_length == 0 {
            return Ok(Self {
                raw_length,
                next_page_end: 0,
                empty_value: true,
                sponge: None,
                pending_reversed_bytes: Vec::new(),
                next_field_width: 0,
            });
        }

        // Nonempty OpaqueBytes appends the suffix byte before FAB Compress.
        let encoded_length = raw_length + 1;
        let byte_field_count = encoded_length.div_ceil(FIELD_BYTES);
        let message_field_count = 1 + byte_field_count;
        let mut sponge = SpongeContinuation::new(message_field_count);
        sponge.absorb_field(Fr::from(encoded_length as u64));

        let first_field_width = match encoded_length % FIELD_BYTES {
            0 => FIELD_BYTES,
            remainder => remainder,
        };
        let mut stream = Self {
            raw_length,
            next_page_end: raw_length,
            empty_value: false,
            sponge: Some(sponge),
            pending_reversed_bytes: vec![1],
            next_field_width: first_field_width,
        };
        // The appended suffix may itself complete the first short field.
        if stream.pending_reversed_bytes.len() == stream.next_field_width {
            stream.finish_encoded_field()?;
        }
        Ok(stream)
    }

    /// Adds one raw byte page. Pages must cover the value contiguously from
    /// right to left. The method converts full 31-byte transcript fields and
    /// carries a partial field when a page boundary cuts through one.
    pub fn absorb_page(&mut self, offset: usize, page: &[u8]) -> Result<()> {
        ensure!(!self.empty_value, "empty OpaqueBytes has no pages");
        ensure!(!page.is_empty(), "opaque byte page must not be empty");
        let page_end = offset
            .checked_add(page.len())
            .ok_or_else(|| anyhow::anyhow!("opaque byte page offset overflow"))?;
        ensure!(
            page_end == self.next_page_end,
            "opaque byte pages must be contiguous in reverse order"
        );
        ensure!(
            page_end <= self.raw_length,
            "opaque byte page exceeds value"
        );

        for byte in page.iter().rev() {
            self.pending_reversed_bytes.push(*byte);
            if self.pending_reversed_bytes.len() == self.next_field_width {
                self.finish_encoded_field()?;
            }
        }
        self.next_page_end = offset;
        Ok(())
    }

    /// Completes the transcript after every input byte page has arrived.
    pub fn finish(self) -> Result<Fr> {
        if self.empty_value {
            return Ok(Fr::from(0u64));
        }
        ensure!(
            self.next_page_end == 0,
            "opaque byte stream is missing input pages"
        );
        ensure!(
            self.pending_reversed_bytes.is_empty(),
            "opaque byte stream ends inside a transcript field"
        );
        self.sponge
            .ok_or_else(|| anyhow::anyhow!("opaque byte stream lacks Poseidon state"))?
            .finish()
    }

    fn finish_encoded_field(&mut self) -> Result<()> {
        ensure!(
            self.pending_reversed_bytes.len() == self.next_field_width,
            "opaque byte field width mismatch"
        );
        let bytes = self
            .pending_reversed_bytes
            .iter()
            .rev()
            .copied()
            .collect::<Vec<_>>();
        let field = Fr::from_le_bytes(&bytes)
            .ok_or_else(|| anyhow::anyhow!("opaque byte field is not canonical"))?;
        self.sponge
            .as_mut()
            .ok_or_else(|| anyhow::anyhow!("opaque byte stream lacks Poseidon state"))?
            .absorb_field(field);
        self.pending_reversed_bytes.clear();
        self.next_field_width = FIELD_BYTES;
        Ok(())
    }
}
