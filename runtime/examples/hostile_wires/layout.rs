use anyhow::{Context, Result, ensure};
use midnight_proofs::plonk::Any;
use noctium_runtime::zkir::{Instruction, IrSource, Preprocessed, ir_types::IrValue};
use serde_json::{Value as Json, json};
use std::collections::{BTreeMap, HashMap, HashSet};
use transient_crypto::curve::outer::Scalar;

use crate::{
    planting::Table,
    program::{Kind, Row, Wires, flag, input, instruction, materialize, witness_with},
    recording::{Cell, Recording, record, record_whole, with_instructions},
};

const STOP: &str = "%stop_here";
const PROBE: &str = "%probe";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Part {
    Head,
    Row(usize),
    Tail,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Place {
    Own(Vec<Cell>),
    Shared(Vec<Cell>),
    End,
    Fixed(Vec<Cell>),
}

impl Place {
    pub fn cells(&self) -> Option<&[Cell]> {
        match self {
            Self::Own(cells) | Self::Shared(cells) | Self::Fixed(cells) => Some(cells),
            Self::End => None,
        }
    }
}

pub struct Layout<'a> {
    pub ir: &'a IrSource,
    pub k: u32,
    pub rows: &'a [Row],
    pub honest: Preprocessed,
    pub recording: Recording,
    pub starts: Vec<usize>,
    pub places: BTreeMap<String, Place>,
    pub parts: HashMap<Cell, Part>,
    pub neighbours: HashMap<Cell, Vec<Cell>>,
    separated: [Separated; 2],
}

struct Separated {
    instructions: Vec<Instruction>,
    row_starts: Vec<(usize, usize)>,
    tail_start: usize,
    cuts: Vec<Cut>,
}

struct Cut {
    name: String,
    wire: String,
    kind: Kind,
    read_as_bit: bool,
}

impl Cut {
    fn value(&self, wires: &Wires) -> IrValue {
        let value = &wires[&self.wire];
        if self.read_as_bit {
            return self.kind.witness(&[flag(value[0] != flag(false))]);
        }
        self.kind.witness(value)
    }
}

fn constrain_to_boolean(name: &str) -> Result<Instruction> {
    instruction(json!({"op": "constrain_to_boolean", "val": name}))
}

fn probe(name: &str, kind: Kind) -> Result<Vec<Instruction>> {
    let mut probe = vec![input(PROBE, kind)?];
    match kind {
        Kind::Native => probe.push(materialize(PROBE)?),
        Kind::Bytes32 => probe.push(instruction(
            json!({"op": "test_eq", "a": PROBE, "b": PROBE,
            "output": "%probe_used"}),
        )?),
        Kind::Bool => probe.push(instruction(json!({"op": "or", "inputs": [PROBE, PROBE],
            "output": "%probe_used"}))?),
    }
    probe.push(instruction(
        json!({"op": "constrain_eq", "a": name, "b": PROBE}),
    )?);
    Ok(probe)
}

fn part_of(starts: &[usize], region: usize) -> Part {
    match starts.partition_point(|start| *start <= region) {
        0 => Part::Head,
        passed if passed == starts.len() => Part::Tail,
        passed => Part::Row(passed - 1),
    }
}

fn stopped(
    ir: &IrSource,
    k: u32,
    witness: &Preprocessed,
    at: usize,
    mut before: Vec<Instruction>,
) -> Result<Recording> {
    let mut instructions = ir.instructions.to_vec();
    before.push(input(STOP, Kind::Native)?);
    instructions.splice(at..at, before);
    Ok(record(&with_instructions(ir, instructions), k, witness))
}

fn regions_before(ir: &IrSource, k: u32, witness: &Preprocessed, at: usize) -> Result<usize> {
    let recording = stopped(ir, k, witness, at, vec![])?;
    let error = recording.error.context("the synthesis passes the stop")?;
    ensure!(error.contains(STOP), "another stop at {at}: {error}");
    Ok(recording.regions.len())
}

impl<'a> Layout<'a> {
    pub fn new(
        ir: &'a IrSource,
        k: u32,
        rows: &'a [Row],
        honest: Preprocessed,
        wires: &Wires,
    ) -> Result<Self> {
        let recording = record_whole(ir, k, &honest)?;
        let starts = (0..=rows.len()).map(|at| regions_before(ir, k, &honest, at));
        let starts = starts.collect::<Result<Vec<_>>>()?;
        let mut parts = HashMap::new();
        for (index, region) in recording.regions.iter().enumerate() {
            for (cell, _) in &region.cells {
                parts.insert(*cell, part_of(&starts, index));
            }
        }
        let mut neighbours: HashMap<Cell, Vec<Cell>> = HashMap::new();
        for copy in &recording.copies {
            neighbours.entry(copy.left).or_default().push(copy.right);
            neighbours.entry(copy.right).or_default().push(copy.left);
        }
        let mut layout = Self {
            ir,
            k,
            rows,
            honest,
            recording,
            starts,
            places: BTreeMap::new(),
            parts,
            neighbours,
            separated: [Separated::empty(), Separated::empty()],
        };
        let mut claimed = HashSet::new();
        for (index, row) in rows.iter().enumerate() {
            for (name, kind) in &row.writes {
                let place = layout.locate(index, name, *kind, &wires[name], &mut claimed)?;
                layout.places.insert(name.clone(), place);
            }
        }
        layout.separated = [layout.separate(true)?, layout.separate(false)?];
        Ok(layout)
    }

    fn locate(
        &self,
        defined: usize,
        name: &str,
        kind: Kind,
        value: &[Scalar],
        claimed: &mut HashSet<Cell>,
    ) -> Result<Place> {
        let witness = witness_with(&self.honest, vec![(PROBE.into(), kind.witness(value))]);
        let mut found: Vec<Option<Cell>> = vec![None; value.len()];
        for row in defined..self.rows.len() {
            let probed = stopped(self.ir, self.k, &witness, row + 1, probe(name, kind)?)?;
            let error = probed.error.as_deref().unwrap_or_default();
            ensure!(error.contains(STOP), "probe of {name}: {error}");
            let from = probed.regions.len() - value.len();
            for copy in probed.copies.iter().filter(|copy| copy.region > from) {
                let element = copy.region - from - 1;
                ensure!(
                    probed.regions[from + element].name == "Assert equal",
                    "{name}"
                );
                found[element].get_or_insert(copy.left);
            }
            if found.iter().all(Option::is_some) {
                break;
            }
        }
        let cells: Vec<Cell> = found.into_iter().flatten().collect();
        if cells.is_empty() {
            ensure!(self.rows[defined].is_input(), "{name} has no cell");
            return Ok(Place::End);
        }
        ensure!(
            cells.len() == value.len(),
            "{name} has a part without a cell"
        );
        if cells
            .iter()
            .all(|(column, _)| *column.column_type() == Any::Fixed)
        {
            return Ok(Place::Fixed(cells));
        }
        let known = cells.iter().all(|cell| self.parts.contains_key(cell));
        ensure!(known, "{name} has a cell outside the rows");
        let shared = cells.iter().any(|cell| claimed.contains(cell));
        claimed.extend(&cells);
        Ok(if shared {
            Place::Shared(cells)
        } else {
            Place::Own(cells)
        })
    }

    fn is_known_bit(&self, name: &str, kind: Kind, after: usize) -> Result<bool> {
        if kind != Kind::Native {
            return Ok(false);
        }
        let test = vec![constrain_to_boolean(name)?];
        let tested = stopped(self.ir, self.k, &self.honest, after + 1, test);
        Ok(tested?.regions.len() == self.starts[after + 1])
    }

    fn separate(&self, cut_all: bool) -> Result<Separated> {
        let mut out = Separated::empty();
        let mut current: HashMap<String, String> = HashMap::new();
        let mut waiting: BTreeMap<usize, Vec<(String, Kind)>> = BTreeMap::new();
        for (index, row) in self.rows.iter().enumerate() {
            let start = out.instructions.len();
            out.instructions
                .push(instruction(renamed(&row.json, &current))?);
            out.row_starts.push((start, start + 1));
            for (name, kind) in &row.writes {
                let home = match &self.places[name] {
                    Place::Own(cells) if row.is_input() => match self.parts[&cells[0]] {
                        Part::Row(home) => home,
                        Part::Head | Part::Tail => anyhow::bail!("{name} is read outside a row"),
                    },
                    _ => index,
                };
                let natural = row.is_input() && self.rows[home].op != "constrain_to_boolean";
                if !natural && (cut_all || *kind == Kind::Native) {
                    waiting.entry(home).or_default().push((name.clone(), *kind));
                }
            }
            for (name, kind) in waiting.remove(&index).unwrap_or_default() {
                let cut = format!("{name}_cut");
                out.instructions.push(input(&cut, kind)?);
                if kind == Kind::Native {
                    out.instructions.push(materialize(&cut)?);
                }
                if self.is_known_bit(&name, kind, index)? {
                    out.instructions.push(constrain_to_boolean(&cut)?);
                }
                out.cuts.push(Cut {
                    name: cut.clone(),
                    wire: name.clone(),
                    kind,
                    read_as_bit: self.is_known_bit(&name, kind, self.rows.len() - 1)?,
                });
                current.insert(name, cut);
            }
        }
        let ir = with_instructions(self.ir, out.instructions.clone());
        let witness = out.witness(self, &self.honest_wires()?);
        let regions = |at| regions_before(&ir, self.k, &witness, at);
        for (start, end) in &mut out.row_starts {
            (*start, *end) = (regions(*start)?, regions(*end)?);
        }
        out.tail_start = regions(out.instructions.len())?;
        Ok(out)
    }

    fn honest_wires(&self) -> Result<Wires> {
        let mut inputs = Wires::new();
        for row in self.rows.iter().filter(|row| row.is_input()) {
            let (name, _) = &row.writes[0];
            let id = serde_json::from_value(json!(name))?;
            let IrValue::Native(value) = &self.honest.memory[&id] else {
                anyhow::bail!("{name} is not a field element")
            };
            inputs.insert(name.clone(), vec![value.0]);
        }
        crate::program::evaluate(self.rows, &inputs)
    }

    pub fn table(&self, wires: &Wires) -> Result<Table> {
        let mut recordings = vec![];
        for separated in &self.separated {
            let ir = with_instructions(self.ir, separated.instructions.clone());
            recordings.push(record_whole(&ir, self.k, &separated.witness(self, wires))?);
        }
        let mut table = Table::new();
        let own = &self.recording.regions;
        let tail = self.starts[self.rows.len()];
        self.copy_part(&mut table, 0..self.starts[0], &recordings[0], 0)?;
        for (row, (start, end)) in self.separated[0].row_starts.iter().enumerate() {
            let range = self.starts[row]..self.starts[row + 1];
            ensure!(range.len() == end - start, "row {row} has another shape");
            self.copy_part(&mut table, range, &recordings[0], *start)?;
        }
        let start = self.separated[1].tail_start;
        let rest = recordings[1].regions.len() - start;
        ensure!(own.len() - tail == rest, "the tail has another shape");
        self.copy_part(&mut table, tail..own.len(), &recordings[1], start)?;
        self.write_wires(&mut table, wires);
        Ok(table)
    }

    fn copy_part(
        &self,
        table: &mut Table,
        range: std::ops::Range<usize>,
        from: &Recording,
        start: usize,
    ) -> Result<()> {
        for (offset, index) in range.enumerate() {
            let own = &self.recording.regions[index];
            let other = &from.regions[start + offset];
            let columns = |r: &crate::recording::RecordedRegion| {
                r.cells.iter().map(|((c, _), _)| *c).collect::<Vec<_>>()
            };
            ensure!(
                own.name == other.name && columns(own) == columns(other),
                "region {index} '{}' has another shape",
                own.name
            );
            for ((cell, _), (_, value)) in own.cells.iter().zip(&other.cells) {
                table.insert(*cell, *value);
            }
        }
        Ok(())
    }

    fn write_wires(&self, table: &mut Table, wires: &Wires) {
        for (name, place) in &self.places {
            let Place::Own(cells) = place else {
                continue;
            };
            for (cell, value) in cells.iter().zip(&wires[name]) {
                for part in [self.parts[cell], Part::Tail] {
                    for linked in self.linked(*cell, part) {
                        table.insert(linked, *value);
                    }
                }
            }
        }
        for (index, row) in self.rows.iter().enumerate() {
            for name in &row.reads {
                let Some(cells) = self.places[name].cells() else {
                    continue;
                };
                for (cell, value) in cells.iter().zip(&wires[name]) {
                    let part = Part::Row(index);
                    let near = self.neighbours.get(cell).into_iter().flatten();
                    for copy in near.filter(|copy| self.parts.get(copy) == Some(&part)) {
                        table.insert(*copy, *value);
                    }
                }
            }
        }
    }

    pub fn holds(&self, table: &Table, name: &str, wires: &Wires) -> bool {
        let Some(cells) = self.places[name].cells() else {
            return true;
        };
        cells.iter().zip(&wires[name]).all(|(cell, value)| {
            let near = self.neighbours.get(cell).into_iter().flatten();
            [cell]
                .into_iter()
                .chain(near)
                .any(|cell| table.get(cell) == Some(value))
        })
    }

    pub fn linked(&self, cell: Cell, part: Part) -> HashSet<Cell> {
        let mut found = HashSet::from([cell]);
        let mut open = vec![cell];
        while let Some(cell) = open.pop() {
            for next in self.neighbours.get(&cell).into_iter().flatten() {
                if self.parts.get(next) == Some(&part) && found.insert(*next) {
                    open.push(*next);
                }
            }
        }
        found
    }

    pub fn part_of_region(&self, region: usize) -> Part {
        part_of(&self.starts, region)
    }
}

impl Separated {
    fn empty() -> Self {
        Self {
            instructions: vec![],
            row_starts: vec![],
            tail_start: 0,
            cuts: vec![],
        }
    }

    fn witness(&self, layout: &Layout, wires: &Wires) -> Preprocessed {
        let mut values = vec![];
        for cut in &self.cuts {
            values.push((cut.name.clone(), cut.value(wires)));
        }
        for row in layout.rows.iter().filter(|row| row.is_input()) {
            let (name, _) = &row.writes[0];
            let value = &wires[name];
            let cut = self.cuts.iter().any(|cut| cut.wire == *name);
            let kind = if cut { Kind::Bool } else { Kind::Native };
            let kept = match kind {
                Kind::Bool => vec![flag(value[0] != Scalar::from(0))],
                Kind::Native | Kind::Bytes32 => value.clone(),
            };
            values.push((name.clone(), Kind::Native.witness(&kept)));
        }
        witness_with(&layout.honest, values)
    }
}

fn renamed(json: &Json, current: &HashMap<String, String>) -> Json {
    let rename = |value: &Json| match value.as_str().and_then(|name| current.get(name)) {
        Some(name) => json!(name),
        None => value.clone(),
    };
    let mut json = json.clone();
    for (field, value) in json.as_object_mut().into_iter().flatten() {
        if field == "output" || field == "outputs" {
            continue;
        }
        *value = match value.as_array() {
            Some(items) => items.iter().map(rename).collect(),
            None => rename(value),
        };
    }
    json
}
