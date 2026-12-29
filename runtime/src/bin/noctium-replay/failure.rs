use std::fmt::{self, Display};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Failure {
    CircuitRefused,
    CircuitAccepted,
    DirectCheck,
    ExecutionCheck,
    Inputs,
    Returns,
    RefusedOutputs,
    MissingOutput,
    WrongOutput,
    DecodeState,
    WrongState,
    WitnessInput,
    WitnessRequest,
    WitnessResult,
    WalletRead,
    WitnessCompletion,
    WalletJournal,
    Usage,
}

impl Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use Failure::*;
        let message = match self {
            CircuitRefused => {
                "Source accepted, circuit refused. Compare the entry assertions with the test."
            }
            CircuitAccepted => {
                "Source refused, circuit accepted. Check for a missing constraint before trusting this build."
            }
            DirectCheck => "Circuit check failed. Rebuild the entry and repeat the test.",
            ExecutionCheck => {
                "Execution check failed. Rebuild and check the call arguments and returns."
            }
            Inputs => "Invalid arguments. Match the entry input names and types.",
            Returns => "Return evaluation failed. Check the circuit output expressions.",
            RefusedOutputs => "A refused call has outputs. Record no outputs on refusal.",
            MissingOutput => {
                "A declared output is missing. Rebuild the entry and check its returns."
            }
            WrongOutput => {
                "Recorded outputs differ. Check the entry returns and regenerate the test."
            }
            DecodeState => "Invalid state after call. Match the declared storage types.",
            WrongState => "Recorded state after call differs. Check the entry writes.",
            WitnessInput => "Missing witness input. Supply each declared argument.",
            WitnessRequest => "Witness request failed. Check the order of witness calls.",
            WitnessResult => "Invalid witness result. Check the declared return type.",
            WalletRead => "Wallet read failed. Set up the required private state.",
            WitnessCompletion => "Witness completion failed. Check the witness inputs and steps.",
            WalletJournal => "Private state differs. Check the wallet writes in this test.",
            Usage => {
                "Use check-replay DIR, replay DIR [--summary], prove-one DIR or cost DIR [--save FILE | --baseline FILE]."
            }
        };
        write!(f, "[{self:?}] {message}")
    }
}

impl std::error::Error for Failure {}

pub(super) fn cast_range(
    noctium_runtime::CastRange(maximum): &noctium_runtime::CastRange,
) -> String {
    let width = maximum.bits();
    let target = if width > 0 && (maximum + 1u8).count_ones() == 1 {
        format!("UInt {width}")
    } else {
        format!("UIntRange<{}>", maximum + 1u8)
    };
    format!(
        "[CastRange] Cast to {target} exceeds {maximum}. Guard the write with `when value <= {maximum}` before casting."
    )
}
