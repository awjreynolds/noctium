use crate::circuit_keys::{CircuitTooLarge, WrongProverKeySize};
use std::fmt;

/// Fixed diagnostics deliberately discard upstream value-bearing causes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    UnauthenticatedBundle,
    InvalidArtifacts,
    Limit,
    /// Midnight cannot prove a circuit of this size. Split the entry.
    CircuitTooLarge(CircuitTooLarge),
    /// The prover key was not made for the circuit of this entry, or the file is damaged.
    WrongProverKeySize(WrongProverKeySize),
    InvalidPrivateInput,
    OversizedPrivateInput(crate::OversizedCell),
    InvalidIntent,
    UnsupportedActivity,
    InvalidParameters,
    /// The bytes given as the chain's ledger parameters are empty or malformed.
    InvalidChainParameters,
    /// The chain changed its ledger parameters after this session began. Begin a new one.
    ChainParametersChanged,
    Service,
    InvalidResponse,
    InvalidProof,
    BindingMismatch,
    /// A key was made from another circuit or from other proof parameters.
    KeyMismatch,
    /// Call `check_keys` before a deployment or a verifier key change.
    KeysNotChecked,
    LayoutMismatch,
    /// The host's own attempt can still settle or be committed. Finish it first.
    UnresolvedAttempt,
    /// The chain view is older than a state this host already admitted.
    StaleState,
    Cancelled,
    Deadline,
    Attachment,
}

impl Error {
    pub(crate) fn private_input(error: anyhow::Error) -> Self {
        error
            .downcast()
            .map_or(Self::InvalidPrivateInput, Self::OversizedPrivateInput)
    }
    /// Whether the input is refused because of its size and not because it is wrong.
    pub fn is_limit(&self) -> bool {
        matches!(
            self,
            Self::Limit | Self::CircuitTooLarge(_) | Self::OversizedPrivateInput(_)
        )
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CircuitTooLarge(refusal) => {
                write!(f, "noctium_proof_CircuitTooLarge: {refusal}")
            }
            Self::WrongProverKeySize(refusal) => {
                write!(f, "noctium_proof_WrongProverKeySize: {refusal}")
            }
            Self::OversizedPrivateInput(refusal) => {
                write!(f, "noctium_proof_OversizedPrivateInput: {refusal}")
            }
            _ => write!(f, "noctium_proof_{self:?}"),
        }
    }
}

impl std::error::Error for Error {}

pub(crate) type Result<T> = std::result::Result<T, Error>;
