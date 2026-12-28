use anyhow::{Result, ensure};
use zkir::{Instruction, IrSource};

#[doc = include_str!("circuit.md")]
#[derive(Clone, Debug, PartialEq, serde::Serialize)]
#[serde(transparent)]
pub struct CheckedCircuit(IrSource);

impl CheckedCircuit {
    pub fn as_ir(&self) -> &IrSource {
        &self.0
    }
}

impl std::ops::Deref for CheckedCircuit {
    type Target = IrSource;

    fn deref(&self) -> &IrSource {
        &self.0
    }
}

pub fn load_circuit(reader: impl std::io::Read) -> Result<CheckedCircuit> {
    let circuit = IrSource::load(reader)?;
    ensure!(
        circuit.inner_vks.is_empty()
            && !circuit.instructions.iter().any(|instruction| matches!(
                instruction,
                Instruction::PrepareVerification { .. }
                    | Instruction::InnerProof { .. }
                    | Instruction::Accumulate { .. }
                    | Instruction::VerifyAccumulator { .. }
            )),
        "this runtime does not support circuits that check other proofs"
    );
    Ok(CheckedCircuit(circuit))
}
