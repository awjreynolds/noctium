#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Policy,
    Network,
    Parameters,
    Funding,
    Approval,
    AlteredTransaction,
    InvalidTransaction,
    OutsideTimeToDismiss,
    Identity,
    Receipt,
    StaleReceipt,
    Persistence,
    State,
    /// The contract changed after the call was proved. Load its current state and prove again.
    StaleState,
    /// The chain changed its ledger parameters after the call was prepared, so the gas in the call
    /// no longer holds. Read the current parameters and prepare the call again.
    ChainParametersChanged,
    /// The journal answered and holds no record for the attempt.
    NoRecord,
    Rejected,
    /// Another finalized transaction consumed this attempt's contract intent. The intent can never
    /// land again, but the call may have failed there. Read the contract state before deciding.
    IncludedElsewhere,
    /// This exact transaction finalized and applied in full, but its block ends with another
    /// contract state than predicted. It can never land again and commits no private write.
    StateSuperseded,
    /// This exact transaction finalized, but only a part of it applied, and no checkpoint receipt
    /// describes that part. The fee and the guaranteed part took effect. It can never land again and
    /// commits no private write.
    FailedInPart,
    /// An untyped relay reports that this attempt expired. The report is not final: the transaction
    /// may still land, and a later exact receipt is accepted. The journal records nothing.
    ReportedExpired,
    Uncertain,
    Deadline,
    Cancelled,
    CancellationAfterBroadcast,
    StorageConflict,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "noctium_client_{self:?}")
    }
}

impl std::error::Error for Error {}

pub(crate) type Result<T> = std::result::Result<T, Error>;

pub(crate) fn require(valid: bool, error: Error) -> Result<()> {
    if valid { Ok(()) } else { Err(error) }
}
