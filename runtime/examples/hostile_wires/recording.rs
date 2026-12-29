use anyhow::{Context, Result, ensure};
use midnight_proofs::{
    circuit::{SimpleFloorPlanner, Value},
    plonk::{
        Advice, Any, Assignment, Circuit, Column, ConstraintSystem, Error, Fixed, FloorPlanner,
        Instance, Selector,
    },
    utils::rational::Rational,
};
use midnight_zk_stdlib::MidnightCircuit;
use noctium_runtime::zkir::{Instruction, IrSource, Preprocessed};
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};
use transient_crypto::curve::outer::Scalar;

pub type Cell = (Column<Any>, usize);

pub struct RecordedRegion {
    pub name: String,
    pub cells: Vec<(Cell, Scalar)>,
}

pub struct Copied {
    pub region: usize,
    pub left: Cell,
    pub right: Cell,
}

#[derive(Default)]
pub struct Recording {
    pub regions: Vec<RecordedRegion>,
    pub copies: Vec<Copied>,
    pub fixed: HashMap<(usize, usize), Scalar>,
    pub selectors: HashSet<(usize, usize)>,
    pub error: Option<String>,
}

fn known<V: Into<Rational<Scalar>>>(value: Value<V>) -> Result<Scalar, Error> {
    let mut found = None;
    value.map(|value| found = Some(value.into().evaluate()));
    found.ok_or_else(|| Error::Synthesis("a recorded cell has no value".into()))
}

impl Assignment<Scalar> for Recording {
    fn enter_region<NR: Into<String>, N: FnOnce() -> NR>(&mut self, name: N) {
        self.regions.push(RecordedRegion {
            name: name().into(),
            cells: vec![],
        });
    }

    fn exit_region(&mut self) {}

    fn annotate_column<A: FnOnce() -> AR, AR: Into<String>>(&mut self, _: A, _: Column<Any>) {}

    fn enable_selector<A: FnOnce() -> AR, AR: Into<String>>(
        &mut self,
        _: A,
        selector: &Selector,
        row: usize,
    ) -> Result<(), Error> {
        self.selectors.insert((selector.index(), row));
        Ok(())
    }

    fn query_instance(&self, _: Column<Instance>, _: usize) -> Result<Value<Scalar>, Error> {
        Ok(Value::unknown())
    }

    fn assign_advice<V, VR, A, AR>(
        &mut self,
        _: A,
        column: Column<Advice>,
        row: usize,
        to: V,
    ) -> Result<(), Error>
    where
        V: FnOnce() -> Value<VR>,
        VR: Into<Rational<Scalar>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        let value = known(to())?;
        let region = self.regions.last_mut().expect("advice inside a region");
        region.cells.push(((column.into(), row), value));
        Ok(())
    }

    fn assign_fixed<V, VR, A, AR>(
        &mut self,
        _: A,
        column: Column<Fixed>,
        row: usize,
        to: V,
    ) -> Result<(), Error>
    where
        V: FnOnce() -> Value<VR>,
        VR: Into<Rational<Scalar>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        self.fixed.insert((column.index(), row), known(to())?);
        Ok(())
    }

    fn copy(
        &mut self,
        left_column: Column<Any>,
        left_row: usize,
        right_column: Column<Any>,
        right_row: usize,
    ) -> Result<(), Error> {
        self.copies.push(Copied {
            region: self.regions.len(),
            left: (left_column, left_row),
            right: (right_column, right_row),
        });
        Ok(())
    }

    fn fill_from_row(
        &mut self,
        _: Column<Fixed>,
        _: usize,
        _: Value<Rational<Scalar>>,
    ) -> Result<(), Error> {
        Ok(())
    }

    fn push_namespace<NR: Into<String>, N: FnOnce() -> NR>(&mut self, _: N) {}

    fn pop_namespace(&mut self, _: Option<String>) {}
}

pub fn with_instructions(ir: &IrSource, instructions: Vec<Instruction>) -> IrSource {
    let mut ir = ir.clone();
    ir.instructions = Arc::new(instructions);
    ir
}

pub fn constraint_system(ir: &IrSource, k: u32) -> ConstraintSystem<Scalar> {
    let circuit = MidnightCircuit::new(ir, Value::unknown(), Value::unknown(), Some(k));
    let mut system = ConstraintSystem::default();
    MidnightCircuit::<IrSource>::configure_with_params(&mut system, circuit.params());
    system
}

pub fn record(ir: &IrSource, k: u32, witness: &Preprocessed) -> Recording {
    let circuit = MidnightCircuit::new(
        ir,
        Value::known(vec![]),
        Value::known(witness.clone()),
        Some(k),
    );
    let mut system = ConstraintSystem::default();
    let config = MidnightCircuit::<IrSource>::configure_with_params(&mut system, circuit.params());
    let constants = system.constants().clone();
    let mut recording = Recording::default();
    let result = SimpleFloorPlanner::synthesize(&mut recording, &circuit, config, constants);
    recording.error = result.err().map(|error| format!("{error:?}"));
    recording
}

pub fn record_whole(ir: &IrSource, k: u32, witness: &Preprocessed) -> Result<Recording> {
    let recording = record(ir, k, witness);
    let error = recording.error.as_deref();
    ensure!(
        error.is_none(),
        "synthesis stops: {}",
        error.context("no error")?
    );
    Ok(recording)
}
