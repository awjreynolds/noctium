use anyhow::{Context, Result, ensure};
use midnight_proofs::{dev::VerifyFailure, plonk::Any};
use noctium_runtime::zkir::{
    Identifier, Instruction, IrSource, Preprocessed, ir_instructions::encode::decode_offcircuit,
};
use serde_json::{Value as Json, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use transient_crypto::curve::{Fr, outer::Scalar};

use crate::{
    groups::{BYTES, EXPONENT, Group, NATIVE, POINT, Wire, Wires},
    planting::{Table, judge},
    recording::{Cell, Recording, record, record_whole, with_instructions},
};

struct Values {
    advice: Table,
    fixed: HashMap<(usize, usize), Scalar>,
}

impl Values {
    fn of(recording: &Recording) -> Self {
        let cells = recording
            .regions
            .iter()
            .flat_map(|region| region.cells.clone());
        Self {
            advice: cells.collect(),
            fixed: recording.fixed.clone(),
        }
    }

    fn get(&self, cell: &Cell) -> Option<Scalar> {
        match cell.0.column_type() {
            Any::Fixed => self.fixed.get(&(cell.0.index(), cell.1)).copied(),
            Any::Advice | Any::Instance => self.advice.get(cell).copied(),
        }
    }
}

pub struct Layout<'a> {
    ir: &'a IrSource,
    k: u32,
    witness: Preprocessed,
    calculated: Values,
    places: BTreeMap<String, Vec<Cell>>,
    types: BTreeMap<String, &'static str>,
}

/// Returns the witness that holds the inputs of a group and leaves the rest to the circuit.
pub fn prepared(group: &Group) -> Result<Preprocessed> {
    let mut memory = HashMap::new();
    for (name, ty, value) in &group.inputs {
        let value: Vec<Fr> = value.iter().copied().map(Fr).collect();
        let value = decode_offcircuit(&value, &serde_json::from_value(json!(ty))?)?;
        memory.insert(Identifier((*name).into()), value);
    }
    Ok(Preprocessed {
        memory,
        pis: vec![],
        pi_skips: vec![],
        binding_input: Scalar::from(crate::groups::BINDING),
        comm_comm: None,
        inner_proofs: vec![],
    })
}

impl<'a> Layout<'a> {
    pub fn new(ir: &'a IrSource, k: u32, group: &Group, witness: Preprocessed) -> Result<Self> {
        let recording = record_whole(ir, k, &witness)?;
        let mut layout = Self {
            ir,
            k,
            calculated: Values::of(&recording),
            witness,
            places: BTreeMap::new(),
            types: group.types(),
        };
        for (name, ty) in group.types() {
            let cells = layout.locate(&name, ty).with_context(|| name.clone())?;
            layout.places.insert(name, cells);
        }
        Ok(layout)
    }

    /// Returns each constraint of the pinned circuit that the calculated cells break.
    pub fn refusals(&self, statement: &[Scalar]) -> Result<BTreeSet<String>> {
        let table = self.calculated.advice.clone();
        let verdict = judge(self.ir, self.k, &self.witness, table, statement)
            .map_err(|error| anyhow::anyhow!("{error:?}"))?;
        ensure!(verdict.lost.is_empty(), "lost cells: {:?}", verdict.lost);
        let refusals = verdict.failures.iter().map(|failure| match failure {
            VerifyFailure::ConstraintNotSatisfied {
                constraint,
                location,
                ..
            } => Ok(format!("{location}: {constraint}")),
            VerifyFailure::Lookup { name, location, .. } => {
                Ok(format!("{location}: lookup '{name}'"))
            }
            VerifyFailure::Permutation { location, .. } => Ok(format!("{location}: equal cells")),
            VerifyFailure::CellNotAssigned { .. }
            | VerifyFailure::InstanceCellNotAssigned { .. }
            | VerifyFailure::ConstraintPoisoned { .. } => {
                Err(anyhow::anyhow!("the harness leaves a cell open: {failure}"))
            }
        });
        refusals.collect()
    }

    fn probe(&self, name: &str, ty: &str) -> Result<Recording> {
        let step = |step: Json| serde_json::from_value::<Instruction>(step);
        let mut steps = self.ir.instructions.to_vec();
        if ty == EXPONENT {
            let read = json!({"op": "ec_mul_generator", "scalar": name, "output": "%read"});
            steps.push(step(read)?);
        } else {
            let probe =
                json!({"op": "private_input", "type": ty, "guard": null, "output": "%probe"});
            let op = if ty == NATIVE { "mul" } else { "test_eq" };
            let read = json!({"op": op, "a": "%probe", "b": "%probe", "output": "%read"});
            let equal = json!({"op": "constrain_eq", "a": name, "b": "%probe"});
            steps.extend([step(probe)?, step(read)?, step(equal)?]);
        }
        steps.push(step(json!({"op": "assert", "cond": "%stop_here"}))?);
        let zero = Fr::from(0);
        let value = match ty {
            POINT => vec![zero, Fr::from(1)],
            BYTES => vec![zero, zero],
            _ => vec![zero],
        };
        let value = decode_offcircuit(&value, &serde_json::from_value(json!(ty))?)?;
        let mut witness = self.witness.clone();
        witness.memory.insert(Identifier("%probe".into()), value);
        let probed = record(&with_instructions(self.ir, steps), self.k, &witness);
        let error = probed.error.as_deref().unwrap_or_default();
        ensure!(error.contains("%stop_here"), "{error}");
        Ok(probed)
    }

    fn locate(&self, name: &str, ty: &str) -> Result<Vec<Cell>> {
        let probed = self.probe(name, ty)?;
        let (count, expected) = match ty {
            EXPONENT => (1, "assign mul"),
            _ => (Wire::size(ty), "Assert equal"),
        };
        let from = probed.regions.len() - count;
        let mut found = vec![];
        for region in from..probed.regions.len() {
            ensure!(
                probed.regions[region].name == expected,
                "{}",
                probed.regions[region].name
            );
            let own: HashSet<Cell> = probed.regions[region].cells.iter().map(|c| c.0).collect();
            let copies = probed
                .copies
                .iter()
                .filter(|copy| copy.region == region + 1);
            let outer = copies.map(|c| {
                if own.contains(&c.left) {
                    c.right
                } else {
                    c.left
                }
            });
            if ty == EXPONENT {
                found = outer.skip(4).step_by(3).collect();
                found.reverse();
            } else {
                found.extend(outer.take(1));
            }
        }
        let probed = Values::of(&probed);
        for cell in &found {
            let value = self.calculated.get(cell);
            ensure!(
                value.is_some() && value == probed.get(cell),
                "the circuit has no such cell"
            );
        }
        Ok(found)
    }

    /// Returns the values that the circuit calculated for each wire.
    pub fn wires(&self) -> Result<Wires> {
        let wires = self.places.iter().map(|(name, cells)| {
            let cells = cells.iter().map(|cell| self.calculated.get(cell));
            let cells = cells.collect::<Option<_>>().with_context(|| name.clone())?;
            Ok((
                name.clone(),
                Wire {
                    ty: self.types[name],
                    cells,
                },
            ))
        });
        wires.collect()
    }
}
