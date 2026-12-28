#[path = "common/cell_snapshot.rs"]
mod cell_snapshot;

#[path = "common/exact.rs"]
mod exact;
use anyhow::{Context, Result, ensure};
use cell_snapshot::Snapshot;
use noctium_runtime::{
    Config, Plan, artifacts::digest, constructor::deployment_state, native_ffi::INVALID_ARGUMENT,
    parse_private_config,
};
use serde_json::{Value, json};
use std::{
    env, fs,
    io::{BufRead, BufReader, BufWriter, Write},
    path::PathBuf,
};

const BOUNDARIES: [u16; 3] = [0, 19, u16::MAX];

fn parse_frame(frame: &str) -> Result<Config> {
    parse_private_config(format!(r#"{{"inputs":{{}},"state":{frame}}}"#).as_bytes())
}

fn check_native_inputs(plan: &Plan, impact: &[u8]) -> Result<()> {
    for frame in [
        r#"null"#,
        r#"[]"#,
        r#"{"seedValue":"19""#,
        r#"{"seedValue":"19","seedValue":"20"}"#,
        r#"{"seedValue":"19","seed\u0056alue":"19"}"#,
    ] {
        assert!(
            parse_frame(frame).err().is_some_and(|error| error
                .to_string()
                .starts_with("invalid private configuration")),
            "expected private configuration rejection for {frame}"
        );
    }

    for (frame, expected) in [
        (r#"{}"#, "missing constructor argument"),
        (r#"{"initialAmount":"19"}"#, "missing constructor argument"),
        (
            r#"{"seedValue":"19","spent":false}"#,
            "constructor argument schema mismatch",
        ),
    ] {
        let config = parse_frame(frame).context("expected argument map to parse")?;
        assert_eq!(
            deployment_state(plan, &config.state)
                .err()
                .map(|error| error.to_string())
                .as_deref(),
            Some(expected),
            "constructor argument rejection for {frame}"
        );
    }

    for value in [
        "null",
        "true",
        "19",
        "[]",
        "{}",
        r#""""#,
        r#""-1""#,
        r#""+1""#,
        r#""01""#,
        r#"" 19""#,
        r#""19 ""#,
        r#""19.0""#,
        r#""1e1""#,
        r#""0xff""#,
        r#""65536""#,
        r#""999999999999999999999999999999999999999999999999999999999999999999999999999999""#,
    ] {
        let config = parse_frame(&format!(r#"{{"seedValue":{value}}}"#))
            .context("expected malformed constructor value to parse as JSON")?;
        let expected = match value {
            "null" | "true" | "19" | "[]" | "{}" => "unsigned input requires decimal string",
            r#""65536""# => "unsigned value outside declared type",
            _ => "expected canonical unsigned decimal string",
        };
        exact::refused(deployment_state(plan, &config.state), expected);
    }

    let snapshot = |frame| -> Result<Snapshot> {
        let config = parse_frame(frame)?;
        Ok(Snapshot::new(
            impact.to_vec(),
            deployment_state(plan, &config.state)?,
        ))
    };
    let escaped = snapshot(r#"{"seed\u0056alue":"1\u0039"}"#)?;
    let canonical = snapshot(r#"{"seedValue":"19"}"#)?;
    assert_eq!(escaped.state, canonical.state);
    Ok(())
}

fn read_cell(snapshot: &Snapshot, name: &str, expected: Value, seed: u16) -> Result<Value> {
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

#[test]
#[ignore = "requires fresh constructor Impact, generated SDK frames and a new output path"]
fn generated_constructor_abi_cells() -> Result<()> {
    let artifacts = PathBuf::from(env::var("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR")?);
    let impact = fs::read(artifacts.join("ConstructorPreflight.inspect.impact.json"))?;
    assert_eq!(
        digest(&impact),
        "25afc511782450e97bd0bae1c6f48a656cd4d537408cd210960326409c2f0466"
    );
    let plan: Plan = serde_json::from_slice(&impact)?;
    check_native_inputs(&plan, &impact)?;

    let mut frames = BufReader::new(fs::File::open(env::var("NOCTIUM_CONSTRUCTOR_SDK_FRAMES")?)?);
    let mut output = BufWriter::new(fs::File::create_new(env::var(
        "NOCTIUM_CONSTRUCTOR_ABI_CELLS",
    )?)?);
    let mut boundaries = Vec::with_capacity(BOUNDARIES.len());
    let mut line = String::new();
    for seed in 0..=u16::MAX {
        line.clear();
        frames.read_line(&mut line)?;
        let expected = format!(r#"{{"seedValue":"{seed}"}}"#);
        ensure!(
            line.strip_suffix('\n') == Some(expected.as_str()),
            "unexpected SDK constructor frame for seed {seed}"
        );
        let config = parse_frame(&line).with_context(|| format!("parse seed {seed}"))?;
        let initial = deployment_state(&plan, &config.state)
            .with_context(|| format!("deploy seed {seed}"))?;
        let snapshot = Snapshot::new(impact.clone(), initial);
        let initial_amount = read_cell(&snapshot, "initialAmount", json!(seed.to_string()), seed)?;
        let spent = read_cell(&snapshot, "spent", json!(false), seed)?;
        writeln!(
            output,
            r#"{{"initialAmount":{initial_amount},"spent":{spent}}}"#
        )?;

        if BOUNDARIES.contains(&seed) {
            boundaries.push((seed, digest(&snapshot.state), snapshot));
        }
    }
    ensure!(frames.fill_buf()?.is_empty(), "extra SDK constructor frame");

    for (seed, state_digest, snapshot) in &boundaries {
        for (other, crossed_digest, _) in &boundaries {
            if seed != other {
                assert_ne!(state_digest, crossed_digest, "seeds {seed} and {other}");
                for name in ["initialAmount", "spent"] {
                    assert_eq!(
                        snapshot.get(name, crossed_digest),
                        Err(INVALID_ARGUMENT),
                        "seed {seed}, {name} Cell accepted seed {other} digest"
                    );
                }
            }
        }
    }
    output.flush()?;
    Ok(())
}
