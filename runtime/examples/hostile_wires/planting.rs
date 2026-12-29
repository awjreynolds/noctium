use midnight_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value, layouter::SyncDeps},
    dev::{CellValue, MockProver, VerifyFailure},
    plonk::{
        Advice, Any, Assignment, Circuit, Column, ConstraintSystem, Error, Fixed, FloorPlanner,
        Instance, Selector,
    },
    utils::{arithmetic::Field, rational::Rational},
};
use midnight_zk_stdlib::MidnightCircuit;
use noctium_runtime::zkir::{IrSource, Preprocessed};
use std::{any::Any as Dynamic, cell::RefCell, collections::HashMap, rc::Rc};
use transient_crypto::curve::outer::Scalar;

use crate::recording::Cell;

pub type Table = HashMap<Cell, Scalar>;

thread_local! {
    static CHOSEN: RefCell<Rc<Table>> = RefCell::default();
}

struct Planting<'a, CS> {
    inner: &'a mut CS,
    chosen: Rc<Table>,
}

impl<F: Field, CS: Assignment<F>> Assignment<F> for Planting<'_, CS> {
    fn enter_region<NR: Into<String>, N: FnOnce() -> NR>(&mut self, name: N) {
        self.inner.enter_region(name);
    }

    fn exit_region(&mut self) {
        self.inner.exit_region();
    }

    fn annotate_column<A: FnOnce() -> AR, AR: Into<String>>(&mut self, a: A, c: Column<Any>) {
        self.inner.annotate_column(a, c);
    }

    fn enable_selector<A: FnOnce() -> AR, AR: Into<String>>(
        &mut self,
        annotation: A,
        selector: &Selector,
        row: usize,
    ) -> Result<(), Error> {
        self.inner.enable_selector(annotation, selector, row)
    }

    fn query_instance(&self, column: Column<Instance>, row: usize) -> Result<Value<F>, Error> {
        self.inner.query_instance(column, row)
    }

    fn assign_advice<V, VR, A, AR>(
        &mut self,
        annotation: A,
        column: Column<Advice>,
        row: usize,
        replaced: V,
    ) -> Result<(), Error>
    where
        V: FnOnce() -> Value<VR>,
        VR: Into<Rational<F>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        drop(replaced());
        let chosen: &dyn Dynamic = self
            .chosen
            .get(&(column.into(), row))
            .ok_or_else(|| Error::Synthesis("the table has no value for a cell".into()))?;
        let chosen = *chosen
            .downcast_ref::<F>()
            .ok_or_else(|| Error::Synthesis("another field".into()))?;
        self.inner
            .assign_advice(annotation, column, row, || Value::known(chosen))
    }

    fn assign_fixed<V, VR, A, AR>(
        &mut self,
        annotation: A,
        column: Column<Fixed>,
        row: usize,
        to: V,
    ) -> Result<(), Error>
    where
        V: FnOnce() -> Value<VR>,
        VR: Into<Rational<F>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        self.inner.assign_fixed(annotation, column, row, to)
    }

    fn copy(
        &mut self,
        left_column: Column<Any>,
        left_row: usize,
        right_column: Column<Any>,
        right_row: usize,
    ) -> Result<(), Error> {
        self.inner
            .copy(left_column, left_row, right_column, right_row)
    }

    fn fill_from_row(
        &mut self,
        column: Column<Fixed>,
        row: usize,
        to: Value<Rational<F>>,
    ) -> Result<(), Error> {
        self.inner.fill_from_row(column, row, to)
    }

    fn push_namespace<NR: Into<String>, N: FnOnce() -> NR>(&mut self, name: N) {
        self.inner.push_namespace(name);
    }

    fn pop_namespace(&mut self, name: Option<String>) {
        self.inner.pop_namespace(name);
    }
}

struct PlantingPlanner;

impl FloorPlanner for PlantingPlanner {
    fn synthesize<F: Field, CS: Assignment<F> + SyncDeps, C: Circuit<F>>(
        inner: &mut CS,
        circuit: &C,
        config: C::Config,
        constants: Vec<Column<Fixed>>,
    ) -> Result<(), Error> {
        let chosen = CHOSEN.with_borrow(Rc::clone);
        SimpleFloorPlanner::synthesize(&mut Planting { inner, chosen }, circuit, config, constants)
    }
}

struct Planted<'a>(MidnightCircuit<'a, IrSource>);

impl<'a> Circuit<Scalar> for Planted<'a> {
    type Config = <MidnightCircuit<'a, IrSource> as Circuit<Scalar>>::Config;
    type FloorPlanner = PlantingPlanner;
    type Params = <MidnightCircuit<'a, IrSource> as Circuit<Scalar>>::Params;

    fn without_witnesses(&self) -> Self {
        unreachable!("the mock prover keeps the witness")
    }

    fn params(&self) -> Self::Params {
        self.0.params()
    }

    fn configure_with_params(
        system: &mut ConstraintSystem<Scalar>,
        params: Self::Params,
    ) -> Self::Config {
        MidnightCircuit::<IrSource>::configure_with_params(system, params)
    }

    fn configure(system: &mut ConstraintSystem<Scalar>) -> Self::Config {
        MidnightCircuit::<IrSource>::configure(system)
    }

    fn synthesize(
        &self,
        config: Self::Config,
        layouter: impl Layouter<Scalar>,
    ) -> Result<(), Error> {
        self.0.synthesize(config, layouter)
    }
}

pub struct Verdict {
    pub lost: Vec<String>,
    pub failures: Vec<VerifyFailure>,
}

pub fn judge(
    ir: &IrSource,
    k: u32,
    honest: &Preprocessed,
    table: Table,
    statement: &[Scalar],
) -> Result<Verdict, Error> {
    let table = Rc::new(table);
    CHOSEN.set(Rc::clone(&table));
    let circuit = Planted(MidnightCircuit::new(
        ir,
        Value::known(statement.to_vec()),
        Value::known(honest.clone()),
        Some(k),
    ));
    let prover = MockProver::run(&circuit, vec![vec![], statement.to_vec()])?;
    let mut lost = vec![];
    for ((column, row), value) in table.iter() {
        let column = Column::<Advice>::try_from(*column)
            .map_err(|_| Error::Synthesis("a planted cell is outside the advice columns".into()))?;
        let found = prover.advice_values(column)[*row];
        if found != CellValue::Assigned(*value) {
            lost.push(format!("{column:?} {row}: {found:?} instead of {value:?}"));
        }
    }
    Ok(Verdict {
        lost,
        failures: prover.verify().err().unwrap_or_default(),
    })
}
