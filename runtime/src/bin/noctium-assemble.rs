use anyhow::{Context, Result, anyhow, ensure};
use noctium_runtime::{
    artifacts,
    assembly::{Inputs, assemble, assemble_verified},
    circuit_keys::local_parameters,
};
use std::{ffi::OsString, fs, path::Path};

const USAGE: &str = "usage: noctium-assemble --bundle DIRECTORY --manifest-sha256 TRUSTED_DIGEST --chain-params CHAIN.params --config PRIVATE_CONFIG.json --ttl-unix UNIX_SECONDS NEW_OUTPUT_DIRECTORY | PLAN.json CIRCUIT.zkir NEW_OUTPUT_DIRECTORY --metadata noctium.json --chain-params CHAIN.params --config PRIVATE_CONFIG.json --ttl-unix UNIX_SECONDS";
fn ttl(value: &OsString) -> Result<u64> {
    let text = value
        .to_str()
        .ok_or_else(|| anyhow!("TTL requires canonical Unix seconds"))?;
    ensure!(
        !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()) && !text.starts_with('0'),
        "TTL requires canonical positive Unix seconds"
    );
    text.parse::<u64>()
        .context("TTL outside Unix seconds range")
}
fn read(role: &str, path: &Path, limit: u64) -> Result<Vec<u8>> {
    let metadata = fs::metadata(path)
        .with_context(|| format!("{role}: cannot inspect file. Check the path and permissions."))?;
    ensure!(metadata.is_file(), "{role}: select a regular file.");
    let size = || format!("{role}: file too large. Use at most {limit} bytes.");
    ensure!(metadata.len() <= limit, size());
    let bytes =
        fs::read(path).with_context(|| format!("{role}: cannot read file. Check permissions."))?;
    ensure!(bytes.len() as u64 <= limit, size());
    Ok(bytes)
}

fn options(args: &[OsString], bundle: bool) -> Result<[&OsString; 4]> {
    let start = if bundle { 2 } else { 3 };
    let flags = [
        if bundle {
            "--manifest-sha256"
        } else {
            "--metadata"
        },
        "--config",
        "--chain-params",
        "--ttl-unix",
    ];
    let mut values = [None; 4];
    ensure!(
        args.len() >= start,
        "Argument {}: missing path. {USAGE}",
        args.len() + 1
    );
    let end = if bundle && args.len() % 2 == 1 {
        args.len() - 1
    } else {
        args.len()
    };
    for i in (start..end).step_by(2) {
        let slot = flags
            .iter()
            .position(|flag| args[i] == *flag)
            .with_context(|| format!("Argument {}: unknown option. {USAGE}", i + 1))?;
        ensure!(
            values[slot].is_none(),
            "Argument {}: duplicate {}. Supply each option once. {USAGE}",
            i + 1,
            flags[slot]
        );
        ensure!(
            i + 1 < end,
            "Argument {}: missing value for {}. {USAGE}",
            i + 2,
            flags[slot]
        );
        values[slot] = Some(&args[i + 1]);
    }
    for (flag, value) in flags.iter().zip(values) {
        ensure!(
            value.is_some(),
            "Argument {}: missing {flag}. {USAGE}",
            end + 1
        );
    }
    ensure!(
        !bundle || args.len() > end,
        "Argument {}: missing output directory. {USAGE}",
        end + 1
    );
    Ok(values.map(Option::unwrap))
}

fn run() -> Result<()> {
    let args: Vec<OsString> = std::env::args_os().skip(1).collect();
    let bundled = args.first().is_some_and(|value| value == "--bundle");
    let [record, config, parameters, expiry] = options(&args, bundled)?;
    let expiry = ttl(expiry)?;
    if bundled {
        let digest = record
            .to_str()
            .context("--manifest-sha256 requires UTF-8 hex")?;
        let bundle = artifacts::verify(Path::new(&args[1]), Some(digest))
            .context("--bundle: verification failed. Check the manifest and trusted digest.")?;
        let config = read("--config", Path::new(config), 1_048_576)?;
        let parameters = read("--chain-params", Path::new(parameters), 1_048_576)?;
        let summary = assemble_verified(
            &bundle,
            &config,
            &parameters,
            expiry,
            &local_parameters()?,
            Path::new(&args[10]),
        )
        .context("Bundle assembly failed. Check the configuration and chain parameters.")?;
        println!("{}", serde_json::to_string_pretty(&summary)?);
        return Ok(());
    }
    let metadata = read("--metadata", Path::new(record), 4_194_304)?;
    let plan = read("PLAN", Path::new(&args[0]), 1_048_576)?;
    let circuit = read("CIRCUIT", Path::new(&args[1]), 4_194_304)?;
    let parameters = read("--chain-params", Path::new(parameters), 1_048_576)?;
    let config = read("--config", Path::new(config), 1_048_576)?;
    let summary = assemble(
        Inputs {
            metadata: &metadata,
            plan: &plan,
            circuit: &circuit,
            chain_parameters: &parameters,
            config: &config,
            ttl_unix: expiry,
        },
        &local_parameters()?,
        Path::new(&args[2]),
    )
    .context("Assembly failed. Check the build files, configuration and chain parameters.")?;
    println!("{}", serde_json::to_string_pretty(&summary)?);
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("noctium-assemble: {error}");
        std::process::exit(1)
    }
}

#[test]
fn assembly_arguments_and_file_limits() {
    for line in [
        "--bundle dir --manifest-sha256 digest --config 3567190281 --chain-params params --ttl-unix 1 out",
        "plan circuit out --metadata data --config 3567190281 --chain-params params --ttl-unix 1",
    ] {
        let args: Vec<_> = line.split_whitespace().map(OsString::from).collect();
        let bundle = args[0] == "--bundle";
        assert_eq!(options(&args, bundle).unwrap()[1], "3567190281");
        let start = if bundle { 2 } else { 3 };
        for i in (start..start + 8).step_by(2) {
            for (replacement, expected) in
                [("3567190281", "unknown option"), ("--config", "duplicate")]
            {
                if args[i] == replacement {
                    continue;
                }
                let mut bad = args.clone();
                bad[i] = replacement.into();
                let message = options(&bad, bundle).unwrap_err().to_string();
                assert!(
                    message.contains(expected) && !message.contains("3567190281"),
                    "{message}"
                );
            }
            let mut bad = args.clone();
            bad.drain(i..i + 2);
            assert!(
                options(&bad, bundle)
                    .unwrap_err()
                    .to_string()
                    .contains("missing")
            );
            let mut extra = args.clone();
            extra.splice(i..i, args[i..i + 2].iter().cloned());
            assert!(
                options(&extra, bundle)
                    .unwrap_err()
                    .to_string()
                    .contains("duplicate")
            );
        }
        let missing = if bundle {
            "missing output directory"
        } else {
            "missing value for --ttl-unix"
        };
        assert!(
            options(&args[..10], bundle)
                .unwrap_err()
                .to_string()
                .contains(missing)
        );
    }
    assert!(
        read("--config", Path::new("."), 1)
            .unwrap_err()
            .to_string()
            .contains("regular file")
    );
    assert!(
        read("--config", Path::new("Cargo.toml"), 1)
            .unwrap_err()
            .to_string()
            .contains("too large")
    );
}
