use anyhow::{Context, Result, anyhow, ensure};
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use noctium_runtime::constructor::deployment_state;
use noctium_runtime::{
    Db, LEDGER_REVISION, ZKIR_REVISION, check, environment, load_files, parse_private_config,
    prepare,
};
use onchain_runtime::state::ContractState;
use serialize::{tagged_deserialize, tagged_serialize};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};

fn bytes<T: serialize::Serializable + serialize::Tagged>(value: &T) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    tagged_serialize(value, &mut out)?;
    Ok(out)
}
fn load<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T> {
    serde_json::from_slice(&fs::read(path)?).context("invalid runtime JSON input")
}
fn rejection<T>(
    result: Result<T>,
    expected: noctium_runtime::RejectionReason,
    accepted: &str,
) -> Result<&'static str> {
    use noctium_runtime::RejectionReason;
    let Err(error) = result else {
        return Err(anyhow!("{accepted}"));
    };
    let reason = match expected {
        RejectionReason::Circuit => "native circuit assertion or preimage check failed",
        RejectionReason::StateTranscript => {
            "native state transcript rejected (spent nullifier or state mismatch)"
        }
    };
    ensure!(
        error.to_string() == reason,
        "unexpected refusal, expected {reason}"
    );
    Ok(reason)
}

struct Fixture {
    plan: noctium_runtime::Plan,
    ir: noctium_runtime::CheckedCircuit,
    config: noctium_runtime::Config,
    parameters: ledger::structure::LedgerParameters,
    address: ContractAddress,
}

impl Fixture {
    fn load(directory: &Path) -> Result<Self> {
        let read =
            |name: &str| fs::read(directory.join(name)).with_context(|| format!("missing {name}"));
        let plan = read("source-plan.json")?;
        let entrypoint: serde_json::Value = serde_json::from_slice(&plan)?;
        let entrypoint = entrypoint["entrypoint"].as_str().unwrap_or_default();
        ensure!(
            !entrypoint.is_empty()
                && entrypoint
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_'),
            "unsafe entrypoint name"
        );
        let circuit = read(&format!("zkir/{entrypoint}.zkir"))?;
        let (plan, ir) = load_files(&read("noctium.json")?, &plan, &circuit)?;
        ensure!(
            noctium_runtime::profile::validate_plan(
                plan.target.as_deref(),
                plan.target_profile.as_ref()
            ),
            "plan target differs from linked native profile"
        );
        let config = parse_private_config(
            &fs::read(directory.join("runtime-config.json"))
                .context("cannot read private configuration")?,
        )?;
        let parameters = tagged_deserialize(fs::read(directory.join("ledger.params"))?.as_slice())
            .context("invalid ledger parameters")?;
        let summary: serde_json::Value = load(&directory.join("native-contract.json"))?;
        let address_bytes: [u8; 32] = hex::decode(
            summary["address"]
                .as_str()
                .ok_or_else(|| anyhow!("missing public address"))?,
        )?
        .try_into()
        .map_err(|_| anyhow!("invalid public address"))?;
        let address = ContractAddress(HashOutput(address_bytes));
        Ok(Self {
            plan,
            ir,
            config,
            parameters,
            address,
        })
    }

    fn check_supplied_state(&self, path: &Path) -> Result<()> {
        let Self {
            plan,
            ir,
            config,
            parameters,
            address,
        } = self;
        environment(plan, &config.inputs)?;
        let state_bytes = fs::read(path).context("cannot read supplied state")?;
        let mut reader = state_bytes.as_slice();
        let supplied: ContractState<Db> =
            tagged_deserialize(&mut reader).context("invalid supplied contract state")?;
        ensure!(
            reader.is_empty(),
            "trailing bytes in supplied contract state"
        );
        let unchanged = bytes(&supplied)?;
        let reason = rejection(
            prepare(plan, &config.inputs, &supplied.data, parameters, *address)
                .and_then(|execution| check(&execution, ir)),
            config.replay_reason,
            "execution accepted supplied state",
        )?;
        ensure!(
            bytes(&supplied)? == unchanged,
            "state check mutated supplied state"
        );
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "runtime":"native Rust","nodeInvoked":false,"rejected":true,"reason":reason,
                "scope":"execution and official circuit checking against supplied state",
                "stateSha256":hex::encode(Sha256::digest(&state_bytes)),
                "stateUnchangedOnRejection":true
            }))?
        );
        Ok(())
    }

    fn check_negatives(
        &self,
        state: &onchain_runtime::state::ChargedState<Db>,
    ) -> Result<Vec<serde_json::Value>> {
        let Self {
            plan,
            ir,
            config,
            parameters,
            address,
        } = self;
        let unchanged = bytes(state)?;
        let mut negatives = Vec::new();
        ensure!(
            !config.negative_cases.is_empty(),
            "fixture has no negative cases"
        );
        for case in &config.negative_cases {
            let mut inputs = config.inputs.clone();
            inputs.extend(case.inputs.clone());
            let reason = rejection(
                prepare(plan, &inputs, state, parameters, *address).and_then(|e| check(&e, ir)),
                case.reason,
                "negative fixture was accepted",
            )?;
            ensure!(bytes(state)? == unchanged, "rejected fixture changed state");
            negatives.push(serde_json::json!({"name":case.name,"rejected":true,"reason":reason}));
        }
        Ok(negatives)
    }
}

fn run() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    ensure!(
        args.len() == 1
            || args.len() == 2 && args[1] == "--check-deployment"
            || args.len() == 3 && args[1] == "--write-checker-preimage"
            || args.len() == 4 && args[1] == "--check-state" && args[3] == "--expect-rejection",
        "usage: noctium-runtime ARTIFACT_DIRECTORY [--check-deployment | --write-checker-preimage PRIVATE_FILE | --check-state STATE.bin --expect-rejection]"
    );
    let directory = Path::new(&args[0]);
    let fixture = Fixture::load(directory)?;
    if args.len() == 4 {
        return fixture.check_supplied_state(Path::new(&args[2]));
    }
    let Fixture {
        plan,
        ir,
        config,
        parameters,
        address,
    } = &fixture;
    let arguments = &config.state;
    let state = deployment_state(plan, arguments)?;
    let golden_initial: ContractState<Db> =
        tagged_deserialize(fs::read(directory.join("initial-state.bin"))?.as_slice())?;
    ensure!(
        bytes(&state)? == bytes(&golden_initial.data)?,
        "native initial state differs from qualified fixture"
    );
    let execution = prepare(plan, &config.inputs, &state, parameters, *address)?;
    let activity = check(&execution, ir)?;
    let mut predicted: ContractState<Db> =
        tagged_deserialize(fs::read(directory.join("initial-state.bin"))?.as_slice())?;
    predicted.data = execution.after.state.clone();
    let predicted_bytes = bytes(&predicted)?;
    ensure!(
        predicted_bytes == fs::read(directory.join("predicted-state.bin"))?,
        "native predicted state differs from qualified fixture"
    );
    let negatives = fixture.check_negatives(&state)?;
    let after_bytes = bytes(&execution.after.state)?;
    let replay_reason = rejection(
        prepare(
            plan,
            &config.inputs,
            &execution.after.state,
            parameters,
            *address,
        )
        .and_then(|execution| check(&execution, ir)),
        config.replay_reason,
        "native replay was accepted",
    )?;
    ensure!(
        after_bytes == bytes(&execution.after.state)?,
        "replay changed accepted state"
    );
    let deployment_checked = args.len() == 2;
    if deployment_checked {
        noctium_runtime::assembly::check_submitted_files(
            plan,
            ir,
            arguments,
            &hex::encode(address.0.0),
            &noctium_runtime::circuit_keys::local_parameters()?,
            |name: &str| fs::read(directory.join(name)).with_context(|| format!("missing {name}")),
        )?;
    }
    if args.len() == 3 {
        use std::io::Write;
        #[cfg(unix)]
        use std::os::unix::fs::OpenOptionsExt;
        let mut options = fs::OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        options.mode(0o600);
        options
            .open(&args[2])?
            .write_all(&bytes(&execution.preimage)?)?;
    }
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "runtime":"native Rust","nodeInvoked":false,"ledgerRevision":LEDGER_REVISION,"zkirRevision":ZKIR_REVISION,"zkirRelease":noctium_runtime::profile::RELEASE,"runtimeProfile":noctium_runtime::profile::ABI,
            "scope":"plan evaluation, native state/transcripts, budgeting, checker preimage, official circuit checking; no proof or transaction submission",
            "initialStateMatches":true,"predictedStateMatches":true,"predictedStateSha256":hex::encode(Sha256::digest(&predicted_bytes)),
            "operations":execution.program.len(),"activityGroups":activity.len(),"privateInputCount":execution.preimage.private_transcript.len(),
            "publicTranscriptInputCount":execution.preimage.public_transcript_inputs.len(),"publicTranscriptOutputCount":execution.preimage.public_transcript_outputs.len(),
            "guaranteedOperations":execution.guaranteed.as_ref().map_or(0,|t|t.program.len()),"fallibleOperations":execution.fallible.as_ref().map_or(0,|t|t.program.len()),
            "validCheck":true,"deploymentFilesChecked":deployment_checked,"negativeChecks":negatives,"replayRejected":true,"replayReason":replay_reason,"stateUnchangedOnRejection":true
        }))?
    );
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("noctium-runtime: {error:#}");
        std::process::exit(1);
    }
}
