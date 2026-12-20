#![cfg(feature = "zkir-321")]

#[path = "common/cell_snapshot.rs"]
mod cell_snapshot;

use anyhow::{Context, Result, ensure};
use cell_snapshot::Snapshot;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Plan, artifacts::digest, check, constructor::deployment_state, native_ffi::INVALID_ARGUMENT,
    parse_private_config, prepare, zkir::IrSource,
};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    env, fs,
    io::{BufRead, BufReader, BufWriter, Write},
    path::PathBuf,
};

type Record = BTreeMap<String, Value>;

fn read_inspection_frame(
    frames: &mut impl BufRead,
    line: &mut String,
    seed: u16,
    allow: bool,
    spent: bool,
) -> Result<()> {
    line.clear();
    frames.read_line(line)?;
    let expected = format!(
        r#"[{{"allowCall":{allow}}},{{}},{{"initialAmount":"{seed}","spent":{spent}}},{{"amountResult":"{seed}"}}]"#
    );
    ensure!(
        line.strip_suffix('\n') == Some(expected.as_str()),
        "unexpected SDK inspection frame for seed {seed}, allow {allow}, spent {spent}"
    );
    Ok(())
}

fn read_cell(snapshot: &Snapshot, name: &str, expected: &Value, seed: u16) -> Result<Value> {
    let response = snapshot
        .read(name)
        .map_err(|status| anyhow::anyhow!("seed {seed}, {name} Cell status {status}"))?;
    assert_eq!(
        response,
        json!({"abiVersion":1,"kind":"cell","value":expected}),
        "seed {seed}, {name} Cell response"
    );
    Ok(response["value"].clone())
}

fn check_crossed_digests(seed: u16, before: &Snapshot, after: &Snapshot) {
    let before_digest = digest(&before.state);
    let after_digest = digest(&after.state);
    assert_ne!(before_digest, after_digest, "seed {seed} state digests");
    for name in ["initialAmount", "spent"] {
        for (snapshot, crossed_digest) in [(before, &after_digest), (after, &before_digest)] {
            assert_eq!(
                snapshot.get(name, crossed_digest),
                Err(INVALID_ARGUMENT),
                "seed {seed}, {name} Cell accepted the crossed state digest"
            );
        }
    }
}

#[test]
#[ignore = "requires fresh inspection artifacts, generated SDK frames and a new output path"]
fn generated_inspect_abi_readback() -> Result<()> {
    let artifacts = PathBuf::from(env::var("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR")?);
    let impact = fs::read(artifacts.join("ConstructorPreflight.inspect.impact.json"))?;
    let zkir = fs::read(artifacts.join("ConstructorPreflight.inspect.zkir"))?;
    assert_eq!(
        digest(&impact),
        "2a3fffcb67e6bb6a2d256ec726bd92a4b61f1a40580e1cf40a723441ef869998"
    );
    assert_eq!(
        digest(&zkir),
        "4a98441e53bda302bad87ff66cfd8073077708cacabd74491f90a8df4a80fba0"
    );
    let plan: Plan = serde_json::from_slice(&impact)?;
    let circuit = IrSource::load(zkir.as_slice())?;

    let mut constructors =
        BufReader::new(fs::File::open(env::var("NOCTIUM_CONSTRUCTOR_SDK_FRAMES")?)?);
    let mut inspections =
        BufReader::new(fs::File::open(env::var("NOCTIUM_INSPECTION_SDK_FRAMES")?)?);
    let mut output = BufWriter::new(fs::File::create_new(env::var(
        "NOCTIUM_INSPECT_ABI_RESULTS",
    )?)?);
    let mut line = String::new();
    for seed in 0..=u16::MAX {
        line.clear();
        constructors.read_line(&mut line)?;
        let expected = format!(r#"{{"seedValue":"{seed}"}}"#);
        ensure!(
            line.strip_suffix('\n') == Some(expected.as_str()),
            "unexpected SDK constructor frame for seed {seed}"
        );
        let raw_config = format!(r#"{{"inputs":{{}},"state":{line}}}"#);
        let config = parse_private_config(raw_config.as_bytes())
            .with_context(|| format!("parse constructor frame for seed {seed}"))?;
        let initial = deployment_state(&plan, &config.state)
            .with_context(|| format!("deploy seed {seed}"))?;

        read_inspection_frame(&mut inspections, &mut line, seed, false, false)?;
        read_inspection_frame(&mut inspections, &mut line, seed, false, true)?;
        read_inspection_frame(&mut inspections, &mut line, seed, true, false)?;
        let [public, _, state, expected_return]: [Record; 4] = serde_json::from_str(&line)?;
        read_inspection_frame(&mut inspections, &mut line, seed, true, true)?;

        let prepare_call = |inputs: &Record| {
            prepare(
                &plan,
                inputs,
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            )
        };
        if seed == 19 {
            let schema_error = "input schema mismatch (missing or unknown input)";
            let with_extra = |name: &str, value| {
                let mut inputs = public.clone();
                inputs.insert(name.to_owned(), value);
                inputs
            };
            for (case, inputs, expected) in [
                ("missing allowCall", Record::new(), schema_error),
                (
                    "nonboolean allowCall",
                    Record::from([("allowCall".into(), json!("true"))]),
                    "invalid input 'allowCall'",
                ),
                (
                    "unknown input",
                    with_extra("extra", json!(true)),
                    schema_error,
                ),
                (
                    "caller-supplied observedAmount",
                    with_extra("observedAmount", json!("19")),
                    schema_error,
                ),
                (
                    "caller-supplied wasSpent",
                    with_extra("wasSpent", json!(false)),
                    schema_error,
                ),
            ] {
                assert_eq!(
                    prepare_call(&inputs)
                        .err()
                        .map(|error| error.to_string())
                        .as_deref(),
                    Some(expected),
                    "prepare rejection for seed {seed}, {case}"
                );
            }
        }
        let execution =
            prepare_call(&public).with_context(|| format!("prepare inspect for seed {seed}"))?;
        assert_eq!(
            check(&execution, &circuit)
                .with_context(|| format!("check inspect for seed {seed}"))?,
            [None; 11],
            "inspect groups for seed {seed}"
        );
        let observed_return = execution.returns_json();
        assert_eq!(
            observed_return, expected_return,
            "inspect return for seed {seed}"
        );

        let after = Snapshot::new(impact.clone(), execution.after.state);
        let amount = read_cell(&after, "initialAmount", &state["initialAmount"], seed)?;
        let spent = read_cell(&after, "spent", &json!(true), seed)?;
        if [0, 19, u16::MAX].contains(&seed) {
            let before = Snapshot::new(impact.clone(), initial);
            check_crossed_digests(seed, &before, &after);
        }

        serde_json::to_writer(
            &mut output,
            &(
                observed_return,
                json!({"initialAmount":amount,"spent":spent}),
            ),
        )?;
        output.write_all(b"\n")?;
    }
    ensure!(
        constructors.fill_buf()?.is_empty(),
        "extra SDK constructor frame"
    );
    ensure!(
        inspections.fill_buf()?.is_empty(),
        "extra SDK inspection frame"
    );
    output.flush()?;
    Ok(())
}
