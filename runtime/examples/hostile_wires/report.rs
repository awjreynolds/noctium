use anyhow::{Context, Result, ensure};
use midnight_proofs::dev::{FailureLocation, VerifyFailure};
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
    planting::judge,
    program::{Kind, Row, Wires, evaluate, flag, rows, witness_with},
    recording::{constraint_system, with_instructions},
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

fn part(layout: &Layout, location: &FailureLocation) -> String {
    let FailureLocation::InRegion { region, .. } = location else {
        return "the public statement or a constant".into();
    };
    let text = region.to_string();
    let index = text.split_whitespace().nth(1).and_then(|n| n.parse().ok());
    let name = text.split('\'').nth(1).unwrap_or_default();
    let place = match index.map(|index| layout.part_of_region(index)) {
        Some(Part::Row(row)) => format!("row {row} {}", layout.rows[row].op),
        Some(Part::Head) => "head".into(),
        Some(Part::Tail) => "end".into(),
        None => "unknown region".into(),
    };
    format!("{place}, {name}")
}

fn refusal(layout: &Layout, failure: &VerifyFailure) -> String {
    match failure {
        VerifyFailure::ConstraintNotSatisfied {
            constraint,
            location,
            ..
        } => format!("{}: {constraint}", part(layout, location)),
        VerifyFailure::Lookup { name, location, .. } => {
            format!("{}: lookup '{name}'", part(layout, location))
        }
        VerifyFailure::Permutation { location, .. } => {
            format!("{}: equal cells", part(layout, location))
        }
        VerifyFailure::CellNotAssigned { .. }
        | VerifyFailure::InstanceCellNotAssigned { .. }
        | VerifyFailure::ConstraintPoisoned { .. } => format!("harness: {failure}"),
    }
}

struct Bench<'a> {
    layout: &'a Layout<'a>,
    honest: &'a Preprocessed,
    table: &'a crate::planting::Table,
}

impl Bench<'_> {
    fn judge(
        &self,
        table: crate::planting::Table,
        statement: &[Scalar],
    ) -> Result<BTreeSet<String>> {
        let layout = self.layout;
        let verdict = judge(layout.ir, layout.k, self.honest, table, statement)
            .map_err(|error| anyhow::anyhow!("{error:?}"))?;
        ensure!(
            verdict.lost.is_empty(),
            "planted cells were lost: {:?}",
            verdict.lost
        );
        let refusals = verdict.failures.iter();
        let refusals: BTreeSet<String> = refusals.map(|f| refusal(layout, f)).collect();
        ensure!(
            !refusals.iter().any(|text| text.starts_with("harness")),
            "the harness leaves a cell open: {refusals:?}"
        );
        Ok(refusals)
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
        let refusals = self.judge(table.clone(), &case.statement)?;
        let changed = case.changed.iter();
        let changed: serde_json::Map<String, Json> = changed
            .map(|name| (name.clone(), json!(encoded(&case.wires[name]))))
            .collect();
        let mut result = json!({"name": case.name, "way": case.way, "changed": changed,
            "statement": encoded(&case.statement), "accepted": refusals.is_empty(),
            "planted": planted, "refusals": refusals});
        if !refusals.is_empty() && case.way != "statement" {
            let system = constraint_system(self.layout.ir, self.layout.k);
            let search = Repair::new(self.layout, &system);
            let search = if case.name == FALSE_HASH {
                search.within_the_hash()
            } else {
                search
            };
            let (steps, tables) = search.tables(&table);
            let mut judged = vec![];
            for other in tables.into_iter().filter(|other| *other != table) {
                judged.push(json!(self.judge(other, &case.statement)?));
            }
            let accepted = judged.iter().any(|refusals| refusals == &json!([]));
            result["repair"] = json!({"steps": steps, "judged": judged, "accepted": accepted});
        }
        Ok(result)
    }
}

impl Bench<'_> {
    fn damaged_helpers(&self, statement: &[Scalar]) -> Result<Vec<Json>> {
        let system = constraint_system(self.layout.ir, self.layout.k);
        let mut found = vec![];
        let mut seen = BTreeSet::new();
        for (index, region) in self.layout.recording.regions.iter().enumerate() {
            let Part::Row(row) = self.layout.part_of_region(index) else {
                continue;
            };
            let search = Repair::new(self.layout, &system);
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
            let refusals = self.judge(table.clone(), statement)?;
            if refusals.is_empty() {
                continue;
            }
            seen.insert(op);
            let (_, tables) = search.tables(&table);
            let mut repaired = false;
            for table in tables {
                repaired |= self.judge(table, statement)?.is_empty();
            }
            found.push(json!({"row": row, "op": op, "refusals": refusals,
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
        };
        let refusals = bench.judge(layout.table(&case.wires)?, &case.statement)?;
        Ok(
            json!({"case": case.name, "wire": wide, "accepted": refusals.is_empty(),
            "refusals": refusals}),
        )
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
        }
    }
    let written = rows.iter().map(|row| {
        json!({"op": row.op,
        "writes": row.writes.iter().map(|(name, _)| name).collect::<Vec<_>>()})
    });
    Ok(
        json!({"contract": name, "digest": digest, "k": contract.k, "places": found, "without the range row": controls,
        "rows": written.collect::<Vec<_>>(), "scenarios": reports}),
    )
}
