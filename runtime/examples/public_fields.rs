use anyhow::{Context, Result, ensure};
use futures::executor::block_on;
use noctium_runtime::{check, circuit_keys::local_parameters, load_files, prepare, replay_state};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use std::{env, fs, io, path::Path};
use transient_crypto::{
    curve::Fr,
    proofs::{PARAMS_VERIFIER, Zkir},
};

#[path = "../tests/common/private_tape.rs"]
mod private_tape;
use private_tape::{Fields, carries};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    name: String,
    before: Fields,
    inputs: Fields,
    after: Fields,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    file: String,
    cases: Vec<Case>,
}

const PREFIX: [&str; 2] = ["binding input", "communications commitment"];

fn hexadecimal(fields: &[Fr]) -> Vec<String> {
    let digits = |field: &Fr| {
        let bytes: Vec<u8> = field.as_le_bytes().into_iter().rev().collect();
        let text = hex::encode(bytes);
        let text = text.trim_start_matches('0');
        if text.is_empty() { "0" } else { text }.to_owned()
    };
    fields.iter().map(digits).collect()
}

fn proved(directory: &Path, request: &Request) -> Result<Vec<Json>> {
    let read = |name: &str| fs::read(directory.join(name)).with_context(|| name.to_owned());
    let (plan, circuit) = load_files(
        &read("noctium.json")?,
        &read(&format!("{}.impact.json", request.file))?,
        &read(&format!("{}.zkir", request.file))?,
    )?;
    let parameters = local_parameters()?;
    let (prover, verifier) = block_on(circuit.keygen(&parameters))?;
    let mut rows = vec![];
    for case in &request.cases {
        let execution = prepare(
            &plan,
            &case.inputs,
            &replay_state(&plan, &case.before)?,
            &ledger::structure::INITIAL_PARAMETERS,
            Default::default(),
        )
        .with_context(|| case.name.clone())?;
        ensure!(
            execution.after.state.get_ref() == replay_state(&plan, &case.after)?.get_ref(),
            "{}: another state after the call",
            case.name
        );
        let activity = check(&execution, &circuit)?;
        let preimage = &execution.preimage;
        ensure!(
            carries(&preimage.private_transcript, &case.inputs)?,
            "{}: the private tape is not the requested code",
            case.name
        );
        let (proof, statement, proved_activity) =
            block_on(circuit.prove(rand::rngs::OsRng, &parameters, prover.clone(), preimage))?;
        ensure!(
            proved_activity == activity,
            "{}: another activity schedule",
            case.name
        );
        verifier.verify(&PARAMS_VERIFIER, &proof, statement.iter().copied())?;
        let fields = &statement[PREFIX.len()..];
        let skipped: usize = activity.iter().flatten().sum();
        ensure!(
            fields.len() == preimage.public_transcript_inputs.len() + skipped,
            "{}: the statement does not pad the skipped fields",
            case.name
        );
        rows.push(json!({
            "case": case.name,
            "fields": hexadecimal(fields),
            "reads": hexadecimal(&preimage.public_transcript_outputs),
            "secrets": preimage.private_transcript.len(),
            "returns": execution.returns_json(),
            "skipped": skipped,
            "k": circuit.k(),
        }));
    }
    Ok(rows)
}

fn main() -> Result<()> {
    let directory = env::args()
        .nth(1)
        .context("usage: public_fields ARTIFACT_DIRECTORY < REQUEST_JSON")?;
    let request: Request = serde_json::from_reader(io::stdin().lock())?;
    println!("{}", json!(proved(Path::new(&directory), &request)?));
    Ok(())
}
