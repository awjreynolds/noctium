mod groups;
mod layout;
#[path = "../hostile_wires/planting.rs"]
mod planting;
#[path = "../hostile_wires/recording.rs"]
#[expect(dead_code, reason = "the hostile_wires example uses the rest")]
mod recording;

use anyhow::{Context, Result};
use groups::{Group, groups};
use layout::{Layout, prepared};
use noctium_runtime::{field_decimal, load_circuit};
use serde_json::{Map, Value as Json, json};
use std::thread;
use transient_crypto::{curve::Fr, hash::transient_hash, proofs::Zkir};

const WORKERS: usize = 4;

/// Returns the calculated wires of one circuit and the pinned constraints that they break.
fn run(group: &Group) -> Result<Json> {
    let source = group.circuit().to_string();
    let circuit = load_circuit(source.as_bytes()).context(source)?;
    let (ir, k) = (circuit.as_ir(), u32::from(circuit.k()));
    let layout = Layout::new(ir, k, group, prepared(group)?)?;
    let wires = layout.wires()?;
    let refusals = layout.refusals(&group.statement(&wires))?;
    let hashed = group.hashed.iter().map(|name| Fr(wires[*name].cells[0]));
    let values = wires
        .iter()
        .map(|(name, wire)| (name.clone(), json!(wire.decimals())));
    Ok(
        json!({"kind": group.kind, "case": group.case(), "inputs": group.kinds(),
        "rows": group.rows.iter().map(|row| &row.json).collect::<Vec<_>>(),
        "wires": values.collect::<Map<_, _>>(),
        "transient": field_decimal(transient_hash(&hashed.collect::<Vec<_>>())),
        "expected": group.allowed, "accepted": refusals.is_empty(), "refusals": refusals}),
    )
}

fn main() -> Result<()> {
    let groups = groups();
    let part = |part: &[Group]| {
        let cases = part
            .iter()
            .map(|group| run(group).with_context(|| group.case()));
        cases.collect::<Result<Vec<_>>>()
    };
    let part = &part;
    let found: Result<Vec<_>> = thread::scope(|scope| {
        let parts = groups.chunks(groups.len().div_ceil(WORKERS));
        let workers: Vec<_> = parts
            .map(|groups| scope.spawn(move || part(groups)))
            .collect();
        let joined = workers
            .into_iter()
            .map(|worker| worker.join().expect("a worker ends"));
        joined.collect()
    });
    for case in found?.concat() {
        println!("{case}");
    }
    Ok(())
}
