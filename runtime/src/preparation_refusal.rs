use num_bigint::BigUint;

#[derive(Debug)]
pub struct UnsignedUnderflow;

impl std::fmt::Display for UnsignedUnderflow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("unsigned subtraction underflow")
    }
}

impl std::error::Error for UnsignedUnderflow {}

#[derive(Debug)]
pub struct CastRange {
    pub maximum: BigUint,
    pub(crate) fits_bits: bool,
}

impl std::fmt::Display for CastRange {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("unsigned value outside declared type")
    }
}

impl std::error::Error for CastRange {}

#[derive(Debug)]
pub(crate) struct StateRejected(pub(crate) &'static str);

impl std::fmt::Display for StateRejected {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for StateRejected {}

/// Returns whether a subtraction or a cast failed.
pub(crate) fn is_range_failure(error: &anyhow::Error) -> bool {
    error.is::<UnsignedUnderflow>() || error.is::<CastRange>()
}

/// Returns whether the circuit refuses this cast in the same words as a false assertion.
pub(crate) fn refuses_like_an_assertion(error: &anyhow::Error) -> bool {
    error
        .downcast_ref::<CastRange>()
        .is_some_and(|range| range.fits_bits)
}

/// Returns whether a refused call goes on after this error with a harmless value.
pub(crate) fn has_harmless_value(error: &anyhow::Error) -> bool {
    is_range_failure(error)
        || error.is::<StateRejected>()
        || error.downcast_ref() == Some(&PreparationRefusal::MissingKey)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum PreparationRefusal {
    DuplicateKey,
    MissingKey,
    EmptyList,
    CounterUnderflow,
    WrongCaller,
}

impl std::fmt::Display for PreparationRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::DuplicateKey => "map key already present",
            Self::MissingKey => "missing map path key",
            Self::EmptyList => "head of empty List",
            Self::CounterUnderflow => "counter subtraction underflow",
            Self::WrongCaller => "required contract caller mismatch",
        })
    }
}

impl std::error::Error for PreparationRefusal {}

#[derive(Debug)]
pub struct FailedAssertion(pub(crate) String);

impl std::fmt::Display for FailedAssertion {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for FailedAssertion {}

#[derive(Debug)]
pub enum PreparationOperation {
    Setup,
    Step(usize),
    Finalization,
}

impl std::fmt::Display for PreparationOperation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Setup => f.write_str("operation setup"),
            Self::Step(index) => write!(f, "operation {}", index + 1),
            Self::Finalization => f.write_str("operation finalization"),
        }
    }
}
