use crate::{
    circuit_keys::MAX_K,
    proof_error::{Error, Result},
};
use midnight_proofs::{poly::kzg::params::ParamsKZG, utils::SerdeFormat};
use sha2::{Digest, Sha256};
use std::{io, sync::Arc};
use transient_crypto::proofs::{ParamsProver, ParamsProverProvider, ParamsVerifier};

/// The host supplies trusted SRS identity independently of untrusted provider responses.
/// A matching digest authenticates bytes, not their ceremony or provenance.
pub struct TrustedParameters {
    k: u8,
    sha256: String,
    prover: ParamsProver,
    verifier: ParamsVerifier,
}

pub(crate) const fn parameter_bytes(k: u8) -> u64 {
    let (degree, g1_arrays, g1_point, g2_points) = (4, 2, 96, 2 * 192);
    degree + (1u64 << k) * g1_arrays * g1_point + g2_points
}

impl TrustedParameters {
    /// The size of the largest public parameters, or half of the address space of a smaller host.
    pub const MAX_BYTES: usize = {
        let largest = parameter_bytes(MAX_K);
        if largest > isize::MAX as u64 {
            isize::MAX as usize
        } else {
            largest as usize
        }
    };

    pub fn from_bytes(bytes: &[u8], k: u8, trusted_sha256: &str) -> Result<Self> {
        if bytes.is_empty() || bytes.len() > Self::MAX_BYTES {
            return Err(Error::Limit);
        }
        if !(1..=MAX_K).contains(&k)
            || trusted_sha256.len() != 64
            || !trusted_sha256
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            || hex::encode(Sha256::digest(bytes)) != trusted_sha256
        {
            return Err(Error::InvalidParameters);
        }
        // Check before the upstream parser shifts or allocates from its header.
        if bytes.len() as u64 != parameter_bytes(k) || bytes[..4] != u32::from(k).to_le_bytes() {
            return Err(Error::InvalidParameters);
        }
        let mut reader = bytes;
        let native = ParamsKZG::read(&mut reader, SerdeFormat::RawBytes)
            .map_err(|_| Error::InvalidParameters)?;
        if !reader.is_empty() {
            return Err(Error::InvalidParameters);
        }
        let prover = ParamsProver(Arc::new(native));
        // ParamsVerifier exposes only the unchecked reader. All points and the
        // complete encoding have already passed the checked native parser above.
        let verifier = ParamsVerifier::read(bytes).map_err(|_| Error::InvalidParameters)?;
        Ok(Self {
            k,
            sha256: trusted_sha256.to_owned(),
            prover,
            verifier,
        })
    }
    pub fn k(&self) -> u8 {
        self.k
    }
    pub(crate) fn verifier(&self) -> &ParamsVerifier {
        &self.verifier
    }
    pub fn sha256(&self) -> &str {
        &self.sha256
    }
}

impl ParamsProverProvider for TrustedParameters {
    async fn get_params(&self, k: u8) -> io::Result<ParamsProver> {
        if k == self.k {
            return Ok(self.prover.clone());
        }
        if k > self.k {
            return Err(io::Error::other("noctium_parameter_degree_mismatch"));
        }
        let mut smaller = (*self.prover.0).clone();
        smaller.downsize(k.into());
        Ok(ParamsProver(Arc::new(smaller)))
    }
}
