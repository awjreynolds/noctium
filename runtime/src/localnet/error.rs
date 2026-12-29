use crate::client::ReceiptCheckReason;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Policy,
    Transport,
    Limit,
    Response,
    Network,
    Metadata,
    State,
    Replay,
    ReceiptRejected(ReceiptCheckReason),
    Proof,
    Storage,
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ReceiptRejected(reason) => write!(f, "noctium_localnet_receipt_{reason:?}"),
            _ => write!(f, "noctium_localnet_{self:?}"),
        }
    }
}
impl std::error::Error for Error {}

#[derive(Debug)]
pub enum WitnessPreparationError {
    Node(Error),
    Witness(crate::witness_execution::Error),
}
impl std::fmt::Display for WitnessPreparationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Node(error) => error.fmt(f),
            Self::Witness(error) => error.fmt(f),
        }
    }
}
impl std::error::Error for WitnessPreparationError {}
pub(super) type Result<T> = std::result::Result<T, Error>;
pub(super) fn check(value: bool, error: Error) -> Result<()> {
    if value { Ok(()) } else { Err(error) }
}
