use anyhow::{Context, Result, ensure};
use midnight_proofs::{
    dev::{FailureLocation, VerifyFailure},
    plonk::ConstraintSystem,
};
use noctium_runtime::{
    check, load_files,
    zkir::{IrSource, Preprocessed},
};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeSet, HashMap},
    sync::atomic::{AtomicUsize, Ordering},
    thread,
};
use transient_crypto::{
    curve::{Fr, outer::Scalar},
    proofs::Zkir,
};

use crate::{
    cases::{Call, Case},
    layout::{Layout, Part, Place},
    planting::{Table, judge},
    program::{Kind, Row, Wires, evaluate, flag, rows, witness_with},
    recording::{constraint_system, record_whole, with_instructions},
    repair::Repair,
    scenarios::{FALSE_HASH, Scenario, scenarios},
};

const WORKERS: usize = 4;
const OUTSIDE_A_BYTE: &str = "a code byte above 255 with the same packed code";

fn hexadecimal(value: Scalar) -> String {
    let bytes: Vec<u8> = Fr(value).as_le_bytes().into_iter().rev().collect();
    let text = hex::encode(bytes);
    let text = text.trim_start_matches('0');
    if text.is_empty() { "0" } else { text }.to_owned()
}

fn encoded(value: &[Scalar]) -> Vec<String> {
    value.iter().copied().map(hexadecimal).collect()
}

type Refusals = BTreeSet<(Option<usize>, String)>;

fn written(refusals: &Refusals) -> Json {
    let texts = refusals.iter();
    texts
        .map(|(row, text)| json!({"row": row, "text": text}))
        .collect()
}

struct Bench<'a> {
    layout: &'a Layout<'a>,
    honest: &'a Preprocessed,
    table: &'a Table,
    system: ConstraintSystem<Scalar>,
}

impl Bench<'_> {
    fn part(&self, table: &Table, location: &FailureLocation) -> Result<(Option<usize>, String)> {
        let FailureLocation::InRegion { region, offset } = location else {
            return Ok((None, "the public statement or a constant".into()));
        };
        let text = region.to_string();
        let index = text.split_whitespace().nth(1).context("a region number")?;
        let index: usize = index.parse()?;
        let recorded = &self.layout.recording.regions[index];
        let name = &recorded.name;
        Ok(match self.layout.part_of_region(index) {
            Part::Row(row) => (
                Some(row),
                format!("row {row} {}, {name}", self.layout.rows[row].op),
            ),
            Part::Head => (None, format!("head, {name}")),
            Part::Tail if name == "range checks" => {
                let start = recorded.cells.iter().map(|((_, row), _)| *row).min();
                let at = start.context("an empty region")? + offset;
                let row = Repair::new(self.layout, &self.system).range_row(table, at);
                match row {
                    Some(row) => (
                        Some(row),
                        format!("row {row} {}, {name}", self.layout.rows[row].op),
                    ),
                    None => (None, format!("end, {name}, padding")),
                }
            }
            Part::Tail => (None, format!("end, {name}")),
        })
    }

    fn refusal(&self, table: &Table, failure: &VerifyFailure) -> Result<(Option<usize>, String)> {
        let (location, reason) = match failure {
            VerifyFailure::ConstraintNotSatisfied {
                constraint,
                location,
                ..
            } => (location, constraint.to_string()),
            VerifyFailure::Lookup { name, location, .. } => (location, format!("lookup '{name}'")),
            VerifyFailure::Permutation { location, .. } => (location, "equal cells".into()),
            VerifyFailure::CellNotAssigned { .. }
            | VerifyFailure::InstanceCellNotAssigned { .. }
            | VerifyFailure::ConstraintPoisoned { .. } => {
                anyhow::bail!("the harness leaves a cell open: {failure}")
            }
        };
        let (row, place) = self.part(table, location)?;
        Ok((row, format!("{place}: {reason}")))
    }

    fn judge(&self, table: &Table, statement: &[Scalar]) -> Result<Refusals> {
        let layout = self.layout;
        let verdict = judge(layout.ir, layout.k, self.honest, table.clone(), statement)
            .map_err(|error| anyhow::anyhow!("{error:?}"))?;
        ensure!(
            verdict.lost.is_empty(),
            "planted cells were lost: {:?}",
            verdict.lost
        );
        let refusals = verdict.failures.iter();
        refusals.map(|f| self.refusal(table, f)).collect()
    }

    fn run(&self, case: &Case) -> Result<Json> {
        let table = self.layout.table(&case.wires)?;
        let mut planted = true;
        for name in &case.changed {
            let landed = self.layout.holds(&table, name, &case.wires) && table != *self.table;
            let constant = matches!(self.layout.places[name], Place::Fixed(_));
            ensure!(landed || constant, "the value of {name} reaches no cell");
            planted &= landed;
        }
        let refusals = self.judge(&table, &case.statement)?;
        let changed = case.changed.iter();
        let changed: serde_json::Map<String, Json> = changed
            .map(|name| (name.clone(), json!(encoded(&case.wires[name]))))
            .collect();
        let mut result = json!({"name": case.name, "way": case.way, "changed": changed,
            "statement": encoded(&case.statement), "accepted": refusals.is_empty(),
            "planted": planted, "false row": case.false_row, "refusals": written(&refusals)});
        if !refusals.is_empty() && case.way != "statement" {
            let search = Repair::new(self.layout, &self.system);
            let search = if case.name == FALSE_HASH {
                search.within_the_hash()
            } else {
                search
            };
            let (steps, end, tables) = search.tables(&table);
            let mut judged = vec![];
            for other in tables.into_iter().filter(|other| *other != table) {
                judged.push(written(&self.judge(&other, &case.statement)?));
            }
            let accepted = judged.iter().any(|refusals| refusals == &json!([]));
            result["repair"] =
                json!({"steps": steps, "search": end, "judged": judged, "accepted": accepted});
        }
        Ok(result)
    }
}

impl Bench<'_> {
    fn damaged_helpers(&self, statement: &[Scalar]) -> Result<Vec<Json>> {
        let mut found = vec![];
        let mut seen = BTreeSet::new();
        for (index, region) in self.layout.recording.regions.iter().enumerate() {
            let Part::Row(row) = self.layout.part_of_region(index) else {
                continue;
            };
            let search = Repair::new(self.layout, &self.system);
            let mut classes = region
                .cells
                .iter()
                .map(|(cell, _)| search.free_class(*cell));
            let op = &self.layout.rows[row].op;
            let Some(class) = classes
                .find_map(|class| class)
                .filter(|_| !seen.contains(op))
            else {
                continue;
            };
            let mut table = self.table.clone();
            for cell in class {
                *table.entry(cell).or_default() += Scalar::from(1);
            }
            let refusals = self.judge(&table, statement)?;
            if refusals.is_empty() {
                continue;
            }
            seen.insert(op);
            let (_, _, tables) = search.tables(&table);
            let mut repaired = false;
            for table in tables {
                repaired |= self.judge(&table, statement)?.is_empty();
            }
            found.push(json!({"row": row, "op": op, "refusals": written(&refusals),
                "repaired": repaired}));
        }
        Ok(found)
    }
}

fn run_all(bench: &Bench, cases: &[Case]) -> Result<Vec<Json>> {
    let next = AtomicUsize::new(0);
    let work = || {
        let mut done = vec![];
        while let Some((index, case)) = {
            let index = next.fetch_add(1, Ordering::Relaxed);
            cases.get(index).map(|case| (index, case))
        } {
            let result = bench.run(case);
            done.push((index, result.with_context(|| case.name.clone())));
        }
        done
    };
    let mut found: Vec<(usize, Result<Json>)> = thread::scope(|scope| {
        let workers: Vec<_> = (0..WORKERS).map(|_| scope.spawn(work)).collect();
        let joined = workers
            .into_iter()
            .map(|w| w.join().expect("a worker ends"));
        joined.flatten().collect()
    });
    found.sort_by_key(|(index, _)| *index);
    found.into_iter().map(|(_, result)| result).collect()
}

fn places(layout: &Layout) -> Json {
    let homes = |cells: &[crate::recording::Cell]| {
        let parts = cells.iter().map(|cell| format!("{:?}", layout.parts[cell]));
        parts.collect::<BTreeSet<_>>()
    };
    let mut found = serde_json::Map::new();
    for (name, place) in &layout.places {
        let text = match place {
            Place::Own(cells) => json!({"own cells": homes(cells)}),
            Place::Shared(cells) => json!({"cells of another wire": homes(cells)}),
            Place::End => json!("cells of the range checks at the end"),
            Place::Fixed(_) => json!("constant"),
        };
        found.insert(name.clone(), text);
    }
    Json::Object(found)
}

struct Contract<'a> {
    ir: &'a IrSource,
    rows: &'a [Row],
    k: u32,
}

struct Prepared {
    witness: Preprocessed,
    wires: Wires,
    cases: Vec<Case>,
}

impl Contract<'_> {
    fn prepared(
        &self,
        scenario: &Scenario,
        plan: &noctium_runtime::Plan,
        circuit: &noctium_runtime::CheckedCircuit,
        example: &noctium_runtime::Execution,
    ) -> Result<Prepared> {
        let wires = evaluate(self.rows, &scenario.inputs(self.rows)?)?;
        let (commitment, opening) = example
            .preimage
            .communications_commitment
            .context("no commitment")?;
        let call = Call {
            rows: self.rows,
            wires: &wires,
            binding: example.preimage.binding_input.0,
            opening: opening.0,
        };
        ensure!(
            call.commitment(flag(true)) == commitment.0,
            "another commitment"
        );
        let honest = call.honest()?;
        if scenario.runs {
            let execution = scenario.execution(plan)?;
            check(&execution, circuit)?;
            let sent: Vec<Scalar> = honest.statement[2..].to_vec();
            let mut prepared = execution.preimage.public_transcript_inputs.iter();
            let active = sent.iter().filter(|field| **field != flag(false));
            ensure!(
                active.eq(prepared
                    .by_ref()
                    .map(|field| &field.0)
                    .filter(|f| **f != flag(false))),
                "{}: the runtime publishes other fields",
                scenario.name
            );
        }
        let mut cases = vec![honest];
        cases.extend(scenario.named(&call)?);
        cases.extend(call.each_public_field()?);
        cases.extend(call.each_range_row()?);
        cases.extend(call.each_wire()?);
        Ok(Prepared {
            witness: self.witness(&call, &wires),
            wires,
            cases,
        })
    }

    fn scenario(&self, scenario: &Scenario, prepared: &Prepared) -> Result<(Json, Json)> {
        let Prepared {
            witness,
            wires,
            cases,
        } = prepared;
        let layout = Layout::new(self.ir, self.k, self.rows, witness.clone(), wires)?;
        let regions = layout.recording.regions.iter();
        let same: HashMap<_, _> = regions.flat_map(|region| region.cells.clone()).collect();
        ensure!(layout.table(wires)? == same, "the honest table differs");
        let bench = Bench {
            layout: &layout,
            honest: witness,
            table: &same,
            system: constraint_system(self.ir, self.k),
        };
        let helpers = bench.damaged_helpers(&cases[0].statement)?;
        let results = run_all(&bench, cases)?;
        let base: serde_json::Map<String, Json> = wires
            .iter()
            .map(|(name, value)| (name.clone(), json!(encoded(value))))
            .collect();
        let report = json!({"scenario": scenario.name, "damaged helpers": helpers, "wires": base, "cases": results});
        Ok((report, places(&layout)))
    }

    fn without_its_range_row(&self, case: &Case, prepared: &Prepared) -> Result<Json> {
        let wide = case
            .changed
            .iter()
            .find(|name| case.wires[*name][0] > Scalar::from(255));
        let wide = wide.context("no wide byte")?;
        let mut kept: Vec<_> = self.rows.iter().zip(self.ir.instructions.iter()).collect();
        let count = kept.len();
        kept.retain(|(row, _)| row.op != "constrain_bits" || row.reads != [wide.clone()]);
        ensure!(kept.len() + 1 == count, "one range row expected");
        let instructions = kept.iter().map(|(_, step)| (*step).clone()).collect();
        let ir = with_instructions(self.ir, instructions);
        let rows = kept
            .iter()
            .map(|(row, _)| Row::clone(row))
            .collect::<Vec<_>>();
        let honest = prepared.witness.clone();
        let layout = Layout::new(&ir, self.k, &rows, honest, &prepared.wires)?;
        let bench = Bench {
            layout: &layout,
            honest: &prepared.witness,
            table: &layout.table(&prepared.wires)?,
            system: constraint_system(&ir, self.k),
        };
        let refusals = bench.judge(&layout.table(&case.wires)?, &case.statement)?;
        Ok(
            json!({"case": case.name, "wire": wide, "accepted": refusals.is_empty(),
            "refusals": written(&refusals)}),
        )
    }

    fn free_values(&self, prepared: &Prepared) -> Result<Vec<Json>> {
        let old = &prepared.cases[0].statement;
        let (binding, (_, opening)) = (
            prepared.witness.binding_input + Scalar::from(1),
            prepared.witness.comm_comm.context("no commitment")?,
        );
        let opening = opening + Scalar::from(1);
        let commitment = Call {
            rows: self.rows,
            wires: &prepared.wires,
            binding,
            opening,
        }
        .commitment(flag(true));
        let mut changed = [prepared.witness.clone(), prepared.witness.clone()];
        changed[0].binding_input = binding;
        changed[1].comm_comm = Some((commitment, opening));
        let own = [(0, binding), (1, commitment)].map(|(index, value)| {
            let mut statement = old.clone();
            statement[index] = value;
            statement
        });
        let mut found = vec![];
        for ((name, witness), own) in ["binding input", "opening"].iter().zip(&changed).zip(&own) {
            let recording = record_whole(self.ir, self.k, witness)?;
            let table: Table = recording
                .regions
                .into_iter()
                .flat_map(|r| r.cells)
                .collect();
            for (statement, values) in [("own", own), ("old", old)] {
                let verdict = judge(self.ir, self.k, witness, table.clone(), values)
                    .map_err(|error| anyhow::anyhow!("{error:?}"))?;
                ensure!(verdict.lost.is_empty(), "a free value was lost");
                found.push(json!({"value": name, "statement": statement,
                    "accepted": verdict.failures.is_empty()}));
            }
        }
        Ok(found)
    }

    fn witness(&self, call: &Call, wires: &Wires) -> Preprocessed {
        let empty = Preprocessed {
            memory: HashMap::new(),
            pis: vec![],
            pi_skips: vec![],
            binding_input: call.binding,
            comm_comm: Some((call.commitment(flag(true)), call.opening)),
            inner_proofs: vec![],
        };
        let inputs = self.rows.iter().filter(|row| row.is_input());
        let inputs = inputs.map(|row| {
            let (name, _) = &row.writes[0];
            (name.clone(), Kind::Native.witness(&wires[name]))
        });
        witness_with(&empty, inputs.collect())
    }
}

pub fn contract(
    name: &str,
    plan: &[u8],
    control: &[u8],
    circuit: &[u8],
    wanted: &[String],
) -> Result<Json> {
    let digest = hex::encode(Sha256::digest(circuit));
    let rows = rows(circuit)?;
    let (plan, checked) = load_files(plan, control, circuit)?;
    let contract = Contract {
        ir: checked.as_ir(),
        rows: &rows,
        k: u32::from(checked.k()),
    };
    let scenarios = scenarios(name);
    let example = scenarios[0].execution(&plan)?;
    let (mut reports, mut controls, mut found) = (vec![], vec![], Json::Null);
    let mut free = vec![];
    let (scenario, case) = (wanted.first(), wanted.get(1));
    for scenario in scenarios
        .iter()
        .filter(|s| scenario.is_none_or(|name| name == s.name))
    {
        let mut prepared = contract.prepared(scenario, &plan, &checked, &example)?;
        prepared
            .cases
            .retain(|found| case.is_none_or(|name| found.name.contains(name)));
        let (report, places) = contract.scenario(scenario, &prepared)?;
        eprintln!(
            "{name}, {}: {} cases",
            scenario.name,
            report["cases"].as_array().map_or(0, Vec::len)
        );
        reports.push(report);
        found = places;
        if scenario.name == "code B" {
            let alias = prepared
                .cases
                .iter()
                .find(|case| case.name == OUTSIDE_A_BYTE);
            if let Some(alias) = alias {
                controls.push(contract.without_its_range_row(alias, &prepared)?);
            }
            free = contract.free_values(&prepared)?;
        }
    }
    let written = rows.iter().map(|row| {
        json!({"op": row.op, "reads": row.reads, "guard": row.json["guard"],
        "writes": row.writes.iter().map(|(name, _)| name).collect::<Vec<_>>()})
    });
    Ok(
        json!({"contract": name, "digest": digest, "k": contract.k, "places": found, "without the range row": controls, "free values": free,
        "rows": written.collect::<Vec<_>>(), "scenarios": reports}),
    )
}
