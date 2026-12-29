use midnight_proofs::{
    plonk::{Any, Column, ConstraintSystem, Expression},
    utils::arithmetic::Field,
};
use std::{
    borrow::Cow,
    collections::{BTreeSet, HashMap, HashSet},
};
use transient_crypto::curve::outer::Scalar;

use crate::{
    layout::{Layout, Part, Place},
    planting::Table,
    recording::Cell,
};

const MOST_STEPS: usize = 2000;
const MOST_TABLES: usize = 3;

pub struct Repair<'a> {
    layout: &'a Layout<'a>,
    system: &'a ConstraintSystem<Scalar>,
    wire_cells: HashSet<Cell>,
    columns: HashMap<usize, Column<Any>>,
    rows: BTreeSet<usize>,
    within_the_hash: bool,
    steps: usize,
    found: Vec<Table>,
}

type Broken = BTreeSet<(usize, usize, usize)>;

impl<'a> Repair<'a> {
    pub fn new(layout: &'a Layout<'a>, system: &'a ConstraintSystem<Scalar>) -> Self {
        let mut wire_cells = HashSet::new();
        for place in layout.places.values() {
            if let Place::Own(cells) | Place::Shared(cells) = place {
                wire_cells.extend(cells.iter().copied());
            }
        }
        let columns = layout
            .parts
            .keys()
            .map(|(column, _)| (column.index(), *column));
        let rows = layout.recording.selectors.iter().map(|(_, row)| *row);
        Self {
            layout,
            system,
            wire_cells,
            columns: columns.collect(),
            rows: rows.collect(),
            within_the_hash: false,
            steps: 0,
            found: vec![],
        }
    }

    pub fn within_the_hash(mut self) -> Self {
        self.within_the_hash = true;
        self
    }

    pub fn tables(mut self, table: &Table) -> (usize, Vec<Table>) {
        let mut broken = Broken::new();
        for row in self.rows.clone() {
            self.check(table, row, &mut broken);
        }
        self.search(table.clone(), broken, &mut HashSet::new());
        (self.steps, self.found)
    }

    fn check(&self, table: &Table, row: usize, broken: &mut Broken) {
        for (gate_index, gate) in self.system.gates().iter().enumerate() {
            for (index, polynomial) in gate.polynomials().iter().enumerate() {
                let place = (row, gate_index, index);
                if self.value(table, polynomial, row).is_zero_vartime() {
                    broken.remove(&place);
                } else {
                    broken.insert(place);
                }
            }
        }
    }

    fn value(&self, table: &Table, polynomial: &Expression<Scalar>, row: usize) -> Scalar {
        let at = |rotation: i32| row.wrapping_add_signed(rotation as isize);
        let recording = &self.layout.recording;
        let zero = Scalar::ZERO;
        polynomial.evaluate_lazy(
            &|constant| constant,
            &|selector| {
                crate::program::flag(recording.selectors.contains(&(selector.index(), row)))
            },
            &|query| {
                let key = (query.column_index(), at(query.rotation().0));
                recording.fixed.get(&key).copied().unwrap_or(zero)
            },
            &|query| {
                let column = self.columns.get(&query.column_index());
                let cell = column.map(|column| (*column, at(query.rotation().0)));
                cell.and_then(|cell| table.get(&cell))
                    .copied()
                    .unwrap_or(zero)
            },
            &|_| zero,
            &|a| -a,
            &|a, b| a + b,
            &|a, b| a * b,
            &|a, factor| a * factor,
            &zero,
        )
    }

    fn cells(&self, polynomial: &Expression<Scalar>, row: usize) -> Vec<Cell> {
        polynomial.evaluate(
            &|_| vec![],
            &|_| vec![],
            &|_| vec![],
            &|query| {
                let column = self.columns.get(&query.column_index());
                let row = row.wrapping_add_signed(query.rotation().0 as isize);
                column.map(|column| (*column, row)).into_iter().collect()
            },
            &|_| vec![],
            &|a| a,
            &|a, b| [a, b].concat(),
            &|a, b| [a, b].concat(),
            &|a, _| a,
        )
    }

    pub fn free_class(&self, cell: Cell) -> Option<HashSet<Cell>> {
        let mut class = HashSet::from([cell]);
        let mut open = vec![cell];
        let mut home = None;
        while let Some(cell) = open.pop() {
            let part = *self.layout.parts.get(&cell)?;
            if self.wire_cells.contains(&cell) {
                return None;
            }
            match part {
                Part::Head => return None,
                Part::Row(row)
                    if self.layout.rows[row].op == "persistent_hash" && !self.within_the_hash =>
                {
                    return None;
                }
                Part::Row(row) if home.is_some_and(|home| home != row) => return None,
                Part::Row(row) => home = Some(row),
                Part::Tail => {}
            }
            for next in self.layout.neighbours.get(&cell).into_iter().flatten() {
                if class.insert(*next) {
                    open.push(*next);
                }
            }
        }
        Some(class)
    }

    fn search(&mut self, table: Table, broken: Broken, fixed: &mut HashSet<Cell>) {
        if self.found.len() == MOST_TABLES || self.steps == MOST_STEPS {
            return;
        }
        self.steps += 1;
        let system = self.system;
        let Some((row, gate, index)) = broken.first().copied() else {
            self.found.push(table);
            return;
        };
        let polynomial = &system.gates()[gate].polynomials()[index];
        let cells: BTreeSet<Cell> = self.cells(polynomial, row).into_iter().collect();
        for cell in cells {
            let Some(class) = self.free_class(cell) else {
                continue;
            };
            if class.iter().any(|cell| fixed.contains(cell)) {
                continue;
            }
            let Some(value) = self.solve(&table, polynomial, row, &class) else {
                continue;
            };
            let mut next = table.clone();
            next.extend(class.iter().map(|cell| (*cell, value)));
            let mut left = broken.clone();
            let near = class
                .iter()
                .flat_map(|(_, row)| [row.saturating_sub(1), *row, row + 1]);
            for row in near.collect::<BTreeSet<_>>() {
                self.check(&next, row, &mut left);
            }
            fixed.extend(&class);
            self.search(next, left, fixed);
            fixed.retain(|cell| !class.contains(cell));
        }
    }

    fn solve(
        &self,
        table: &Table,
        polynomial: &Expression<Scalar>,
        row: usize,
        class: &HashSet<Cell>,
    ) -> Option<Scalar> {
        let mut table = Cow::Borrowed(table);
        let mut at = |value: u64| {
            let changed = class.iter().map(|cell| (*cell, Scalar::from(value)));
            table.to_mut().extend(changed);
            self.value(&table, polynomial, row)
        };
        let (zero, one, two) = (at(0), at(1), at(2));
        let slope = one - zero;
        let linear = two - one == slope && !slope.is_zero_vartime();
        linear.then(|| -zero * slope.invert().unwrap_or(Scalar::ZERO))
    }
}
