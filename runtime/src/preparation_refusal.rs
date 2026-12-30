#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum PreparationRefusal {
    DuplicateKey,
    MissingKey,
    EmptyList,
    CounterUnderflow,
}

impl std::fmt::Display for PreparationRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::DuplicateKey => "map key already present",
            Self::MissingKey => "missing map path key",
            Self::EmptyList => "head of empty List",
            Self::CounterUnderflow => "counter subtraction underflow",
        })
    }
}

impl std::error::Error for PreparationRefusal {}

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
