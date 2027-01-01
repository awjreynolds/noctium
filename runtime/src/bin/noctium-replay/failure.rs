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
    WrongEvents,
    Usage,
}

impl Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use Failure::*;
        let message = match self {
            CircuitRefused => {
                "Source accepted, circuit refused. Rebuild and report a repeated mismatch."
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
            WrongEvents => "Recorded events differ from the ordered ledger log.",
            Usage => {
                "Use check-replay DIR, replay DIR [--summary | --transcripts], prove-one DIR or cost DIR [--save FILE | --baseline FILE]."
            }
        };
        write!(f, "[{self:?}] {message}")
    }
}

impl std::error::Error for Failure {}

/// Returns the cause of an error when its text is fixed or comes from the source.
pub(super) fn cause(error: &anyhow::Error) -> Option<String> {
    if let Some(range) = error.downcast_ref::<noctium_runtime::CastRange>() {
        return Some(cast_range(range));
    }
    let underflow = error.downcast_ref::<noctium_runtime::UnsignedUnderflow>();
    let refusal = error.downcast_ref::<noctium_runtime::PreparationRefusal>();
    let size = error.downcast_ref::<noctium_runtime::OversizedCell>();
    let fixed = error.downcast_ref::<&'static str>();
    let inline = error.root_cause().to_string() == "helper assertion failed";
    underflow
        .map(ToString::to_string)
        .or(refusal.map(ToString::to_string))
        .or(size.map(ToString::to_string))
        .or(fixed.map(ToString::to_string))
        .or(inline.then(|| "helper assertion failed".into()))
}

pub(super) fn cast_range(
    noctium_runtime::CastRange { maximum, .. }: &noctium_runtime::CastRange,
) -> String {
    let width = maximum.bits();
    let target = if width > 0 && (maximum + 1u8).count_ones() == 1 {
        format!("UInt {width}")
    } else {
        format!("UIntRange<{}>", maximum + 1u8)
    };
    format!("[CastRange] Cast to {target} exceeds {maximum} (source mismatch).")
}
