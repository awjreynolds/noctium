//! Prover and verifier keys that this process makes from a circuit.
//!
//! The ledger enforces the verifier key and never sees the circuit. So a deployment
//! or a key update is only as strong as the circuit that its key was made from.
use crate::{CheckedCircuit, zkir::IrSource};
use anyhow::{Context, Result, anyhow, ensure};
use base_crypto::data_provider::{FetchMode, MidnightDataProvider, OutputMode};
use futures::FutureExt;
use midnight_proofs::plonk::ConstraintSystem;
use midnight_zk_stdlib::{KZG, MidnightPCS, Relation, ZkStdLib, cost_model};
use onchain_runtime::state::{ContractOperation, ContractState, EntryPointBuf};
use serde::Serialize;
use serialize::{Serializable, Tagged, tagged_serialize};
use std::fmt;
use transient_crypto::proofs::{ParamsProverProvider, ProverKey, VerifierKey, Zkir};

/// The largest circuit that Midnight proves has 2^25 rows.
pub const MAX_K: u8 = 25;
const MIN_K: u8 = 9;

/// The circuit of an entry has more than 2^[`MAX_K`] rows.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CircuitTooLarge {
    pub entry: String,
}

impl fmt::Display for CircuitTooLarge {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "the circuit of entry {} has more than 2^{MAX_K} rows, the largest size that Midnight \
             proves; split the entry into smaller entries",
            self.entry
        )
    }
}

impl std::error::Error for CircuitTooLarge {}

/// A prover key file holds more or less than the key that the circuit of its entry needs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WrongProverKeySize {
    pub entry: String,
    pub k: u8,
    pub expected: u64,
    pub found: UnpackedSize,
}

/// Reading stops at the expected size, so the size of a longer key stays unknown.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnpackedSize {
    Shorter(u64),
    Longer,
}

impl fmt::Display for WrongProverKeySize {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self {
            entry,
            k,
            expected,
            found,
        } = self;
        write!(f, "the prover key of entry {entry} unpacks to ")?;
        match found {
            UnpackedSize::Shorter(bytes) => write!(f, "{bytes} bytes")?,
            UnpackedSize::Longer => f.write_str("more bytes")?,
        }
        write!(
            f,
            ", but its circuit (k={k}) needs exactly {expected} bytes"
        )
    }
}

impl std::error::Error for WrongProverKeySize {}

/// The size of a circuit and of its uncompressed prover key.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KeySize {
    pub entry: String,
    pub k: u8,
    pub prover_key_bytes: u64,
}

pub(crate) struct KeyLayout {
    pub(crate) size: KeySize,
    pub(crate) fixed: usize,
    pub(crate) permutation: usize,
    pub(crate) relation: Vec<u8>,
}

impl KeyLayout {
    pub(crate) fn of(entry: &str, circuit: &CheckedCircuit) -> Result<Self> {
        Self::up_to(largest_k(circuit), entry, circuit)
    }

    fn up_to(largest_k: u8, entry: &str, circuit: &CheckedCircuit) -> Result<Self> {
        let k = smallest_k(circuit, largest_k).ok_or_else(|| CircuitTooLarge {
            entry: entry.into(),
        })?;
        let mut constraints = ConstraintSystem::default();
        let chips = circuit.used_chips();
        let range_check = chips.range_check_bit_len(u32::from(k));
        ZkStdLib::configure(&mut constraints, (chips, range_check));
        let mut relation = vec![KZG::ID, k];
        circuit.write_relation(&mut relation)?;
        let fixed = constraints.num_fixed_columns() + constraints.num_selectors();
        let permutation = constraints.permutation().get_columns().len();
        let size = KeySize {
            entry: entry.into(),
            k,
            prover_key_bytes: prover_key_bytes(relation.len(), fixed + permutation, k),
        };
        Ok(Self {
            size,
            fixed,
            permutation,
            relation,
        })
    }

    pub(crate) fn wrong_size(&self, found: UnpackedSize) -> WrongProverKeySize {
        let KeySize {
            entry,
            k,
            prover_key_bytes,
        } = self.size.clone();
        WrongProverKeySize {
            entry,
            k,
            expected: prover_key_bytes,
            found,
        }
    }
}

#[cfg(not(test))]
fn largest_k(_: &CheckedCircuit) -> u8 {
    MAX_K
}

#[cfg(test)]
static REFUSED_AS_TOO_LARGE: std::sync::Mutex<Vec<CheckedCircuit>> =
    std::sync::Mutex::new(Vec::new());

#[cfg(test)]
fn largest_k(circuit: &CheckedCircuit) -> u8 {
    let refused = REFUSED_AS_TOO_LARGE.lock().unwrap();
    if refused.contains(circuit) {
        MIN_K - 1
    } else {
        MAX_K
    }
}

#[cfg(test)]
pub(crate) fn while_too_large<T>(circuit: &CheckedCircuit, run: impl FnOnce() -> T) -> T {
    REFUSED_AS_TOO_LARGE.lock().unwrap().push(circuit.clone());
    let result = run();
    let mut refused = REFUSED_AS_TOO_LARGE.lock().unwrap();
    refused.retain(|other| other != circuit);
    result
}

fn smallest_k(circuit: &CheckedCircuit, largest: u8) -> Option<u8> {
    (MIN_K..=largest).find(|&k| {
        let k = u32::from(k);
        cost_model::<_, KZG>(circuit.as_ir(), Some(k), false).k <= k
    })
}

fn prover_key_bytes(relation: usize, polynomials: usize, k: u8) -> u64 {
    let version_and_k = 2;
    let vector_lengths = 8;
    let header = relation as u64 + version_and_k + vector_lengths;
    let (point, vector_length, scalar) = (96, 4, 32u64);
    header + polynomials as u64 * (point + vector_length + (scalar << k))
}

pub(crate) fn max_prover_key_file_bytes() -> u64 {
    let length_field = size_of::<u32>() as u64;
    prover_key_prefix().len() as u64 + length_field + u64::from(u32::MAX)
}

fn prover_key_prefix() -> String {
    format!("midnight:{}:", ProverKey::<IrSource>::tag())
}

/// A key pair that [`CircuitKeys::derive`] made. Keys from a file never become this type.
pub struct CircuitKeys {
    pub(crate) prover: Vec<u8>,
    pub(crate) verifier: Vec<u8>,
    pub(crate) verifier_key: CircuitVerifier,
    pub(crate) size: KeySize,
}

/// The verifier key of [`CircuitKeys`]. A key replacement inserts only this type.
#[derive(Clone, Debug)]
pub struct CircuitVerifier(VerifierKey);

impl CircuitVerifier {
    /// The contract operation that installs this key.
    pub fn operation(&self) -> ContractOperation {
        ContractOperation::new(Some(self.0.clone()), None)
    }

    pub(crate) fn into_key(self) -> VerifierKey {
        self.0
    }

    #[cfg(test)]
    pub(crate) fn for_test(key: VerifierKey) -> Self {
        Self(key)
    }
}

impl CircuitKeys {
    /// Make both keys from the circuit. The parameters must be available without waiting.
    /// An entry that Midnight cannot prove is refused with [`CircuitTooLarge`].
    pub fn derive(
        entry: &str,
        circuit: &CheckedCircuit,
        parameters: &impl ParamsProverProvider,
    ) -> Result<Self> {
        let KeyLayout { size, .. } = KeyLayout::of(entry, circuit)?;
        let (prover, verifier_key) = circuit
            .keygen(parameters)
            .now_or_never()
            .ok_or_else(|| anyhow!("proof parameters must be in memory or on disk"))?
            .with_context(|| format!("cannot make the keys of a circuit with k={}", size.k))?;
        ensure!(
            verifier_key.accumulators() == 0,
            "the verifier key expects proofs inside the proof, which this runtime does not support"
        );
        Ok(Self {
            prover: encode(&prover)?,
            verifier: encode(&verifier_key)?,
            verifier_key: CircuitVerifier(verifier_key),
            size,
        })
    }

    pub fn verifier_key(&self) -> &CircuitVerifier {
        &self.verifier_key
    }

    /// Refuse a key pair that was made from another circuit or other parameters.
    pub fn check(&self, prover: &[u8], verifier: &[u8]) -> Result<()> {
        ensure!(
            verifier == self.verifier,
            "verifier key was not made from this circuit"
        );
        ensure!(
            prover == self.prover,
            "prover key was not made from this circuit"
        );
        Ok(())
    }
}

/// Whether the contract installs exactly this encoded verifier key, and no older one beside it.
pub(crate) fn installs(
    state: &ContractState<crate::Db>,
    entry: &EntryPointBuf,
    verifier: &[u8],
) -> bool {
    state.operations.get(entry).is_some_and(|operation| {
        let installed = sole_verifier(&operation).map(encode);
        matches!(installed, Some(Ok(installed)) if installed == verifier)
    })
}

fn sole_verifier(operation: &ContractOperation) -> Option<&VerifierKey> {
    let verifier = operation.latest()?;
    let current = ContractOperation::new(Some(verifier.clone()), operation.ir.clone());
    (*operation == current).then_some(verifier)
}

/// Midnight's published proof parameters from `$MIDNIGHT_PP` or the local Midnight cache.
///
/// The ledger library compares each file with its own list of digests and never downloads
/// a file here.
pub fn local_parameters() -> Result<MidnightDataProvider> {
    MidnightDataProvider::new(FetchMode::Synchronous, OutputMode::Log, Vec::new())
        .context("cannot find the directory of the proof parameters")
}

fn encode<T: Serializable + Tagged>(value: &T) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes)?;
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::{
        CircuitTooLarge, ContractOperation, KeyLayout, UnpackedSize, WrongProverKeySize, Zkir,
        smallest_k, sole_verifier,
    };
    use crate::bundles::{circuit_with_conditions, circuit_with_hashes};
    use rand::{Rng, SeedableRng, rngs::StdRng};

    #[test]
    fn a_circuit_is_refused_one_k_below_its_own_size() {
        let circuit = crate::load_circuit(circuit_with_hashes(10).as_bytes()).unwrap();
        let size = |largest| KeyLayout::up_to(largest, "Contract.call", &circuit);
        assert_eq!(size(15).unwrap().size.k, 15);
        let refusal = size(14).err().unwrap();
        let entry = "Contract.call".into();
        assert_eq!(refusal.downcast_ref(), Some(&CircuitTooLarge { entry }));
    }

    #[test]
    fn a_circuit_that_does_not_fit_has_no_k() {
        let circuit = crate::load_circuit(circuit_with_conditions(2_000).as_bytes()).unwrap();
        let k = circuit.k();
        assert!(k > 9);
        assert_eq!(smallest_k(&circuit, k), Some(k));
        assert_eq!(smallest_k(&circuit, k - 1), None);
    }

    #[test]
    fn a_size_refusal_names_the_entry_and_what_to_do() {
        let entry = || "Vault.close".to_owned();
        assert_eq!(
            CircuitTooLarge { entry: entry() }.to_string(),
            "the circuit of entry Vault.close has more than 2^25 rows, the largest size that \
             Midnight proves; split the entry into smaller entries"
        );
        let wrong = |found| WrongProverKeySize {
            entry: entry(),
            k: 9,
            expected: 700,
            found,
        };
        assert_eq!(
            wrong(UnpackedSize::Shorter(699)).to_string(),
            "the prover key of entry Vault.close unpacks to 699 bytes, but its circuit (k=9) \
             needs exactly 700 bytes"
        );
        assert_eq!(
            wrong(UnpackedSize::Longer).to_string(),
            "the prover key of entry Vault.close unpacks to more bytes, but its circuit (k=9) \
             needs exactly 700 bytes"
        );
    }

    #[test]
    fn a_key_in_an_older_slot_hides_the_current_key() {
        let mut rng = StdRng::seed_from_u64(1);
        let operation = ContractOperation::new(Some(rng.r#gen()), None);
        assert_eq!(sole_verifier(&operation), operation.v4.as_ref());
        assert_eq!(sole_verifier(&ContractOperation::new(None, None)), None);
        let mut beside = operation.clone();
        beside.v3 = Some(rng.r#gen()); // old ledger form, refused
        assert_eq!(sole_verifier(&beside), None);
        let mut older = operation.clone();
        older.v2 = Some(rng.r#gen()); // old ledger form, refused
        assert_eq!(sole_verifier(&older), None);
        beside.v4 = None;
        assert_eq!(sole_verifier(&beside), None);
    }
}
