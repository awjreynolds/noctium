mod cases;
mod layout;
mod planting;
mod program;
mod recording;
mod repair;
mod report;
mod scenarios;

use anyhow::{Context, Result};
use std::{env, fs, path::PathBuf};

fn main() -> Result<()> {
    let arguments: Vec<String> = env::args().skip(1).collect();
    let [folder, contract, wanted @ ..] = arguments.as_slice() else {
        anyhow::bail!("usage: hostile_wires ARTIFACT CONTRACT [SCENARIO [CASE]] > REPORT_JSON");
    };
    let folder = PathBuf::from(folder);
    let read = |name: String| fs::read(folder.join(&name)).context(name);
    let report = report::contract(
        contract,
        &read("noctium.json".into())?,
        &read(format!("{contract}.stop.impact.json"))?,
        &read(format!("{contract}.stop.zkir"))?,
        wanted,
    )?;
    println!("{report}");
    Ok(())
}
