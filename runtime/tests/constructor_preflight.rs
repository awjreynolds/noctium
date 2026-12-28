#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Plan, check, constructor::deployment_state, load_circuit, prepare,
};
use onchain_runtime::state::ContractState;
use rand::{Rng, rngs::OsRng};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use serialize::{Serializable, Tagged, tagged_serialize};
use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        let path = env::temp_dir().join(format!(
            "noctium-constructor-preflight-{}",
            OsRng.r#gen::<u64>()
        ));
        fs::create_dir(&path).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
        }
        fs::create_dir(path.join("zkir")).unwrap();
        Self(path)
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn encoded<T: Serializable + Tagged>(value: &T) -> Vec<u8> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes).unwrap();
    bytes
}

fn stored_cells(amount: u16, spent: u8) -> [AlignedValue; 2] {
    [amount.into(), spent.into()]
}

fn write(root: &Path, name: &str, bytes: &[u8]) {
    fs::write(root.join(name), bytes).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(root.join(name), fs::Permissions::from_mode(0o600)).unwrap();
    }
}

fn run(root: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_noctium-runtime"))
        .arg(root)
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .output()
        .unwrap()
}

#[test]
#[ignore = "requires fresh ConstructorPreflight.inspect artifacts in NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR"]
fn constructor_preflight_uses_seed_and_rejects_bad_argument() {
    let artifacts = PathBuf::from(
        env::var_os("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR")
            .expect("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR"),
    );
    let stem = "ConstructorPreflight.inspect";
    let plan_bytes = fs::read(artifacts.join(format!("{stem}.impact.json"))).unwrap();
    let circuit_bytes = fs::read(artifacts.join(format!("{stem}.zkir"))).unwrap();
    let plan: Plan = serde_json::from_slice(&plan_bytes).unwrap();
    let circuit = load_circuit(circuit_bytes.as_slice()).unwrap();

    assert_eq!(plan.entrypoint, "inspect");
    assert!(plan.state.iter().any(|slot| slot.name == "initialAmount"));
    assert_eq!(
        plan.constructor
            .as_ref()
            .unwrap()
            .parameters
            .iter()
            .map(|parameter| parameter.name.as_str())
            .collect::<Vec<_>>(),
        ["seedValue"]
    );

    let constructor_arguments = BTreeMap::from([("seedValue".into(), json!("19"))]);
    let initial = deployment_state(&plan, &constructor_arguments).unwrap();
    let inputs = BTreeMap::from([("allowCall".into(), json!(true))]);
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        parameters,
        ContractAddress::default(),
    )
    .unwrap();
    check(&execution, &circuit).unwrap();
    assert_eq!(
        serde_json::to_value(execution.returns_json()).unwrap(),
        json!({"amountResult":"19"})
    );
    assert_ne!(execution.after.state, initial);

    let fixture = Fixture::new();
    write(&fixture.0, "source-plan.json", &plan_bytes);
    let metadata = fs::read(artifacts.join("noctium.json")).unwrap();
    write(&fixture.0, "noctium.json", &metadata);
    write(&fixture.0, "zkir/inspect.zkir", &circuit_bytes);
    write(&fixture.0, "ledger.params", &encoded(parameters));
    write(
        &fixture.0,
        "native-contract.json",
        serde_json::to_vec(&json!({"address":"00".repeat(32)}))
            .unwrap()
            .as_slice(),
    );
    write(
        &fixture.0,
        "runtime-config.json",
        serde_json::to_vec(&json!({
            "inputs": inputs,
            "state": constructor_arguments,
            "negativeCases": [{"name":"call-not-allowed","inputs":{"allowCall":false}}]
        }))
        .unwrap()
        .as_slice(),
    );

    let initial_contract = ContractState::<Db> {
        data: initial,
        ..Default::default()
    };
    let mut predicted_contract = initial_contract.clone();
    predicted_contract.data = execution.after.state;
    write(&fixture.0, "initial-state.bin", &encoded(&initial_contract));
    write(
        &fixture.0,
        "predicted-state.bin",
        &encoded(&predicted_contract),
    );

    let output = run(&fixture.0);
    assert!(
        output.status.success(),
        "preflight failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let result: Json = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(result["runtime"], json!("native Rust"));
    assert_eq!(result["nodeInvoked"], json!(false));
    assert_eq!(result["initialStateMatches"], json!(true));
    assert_eq!(result["predictedStateMatches"], json!(true));
    assert_eq!(result["validCheck"], json!(true));
    assert_eq!(
        result["negativeChecks"][0]["name"],
        json!("call-not-allowed")
    );
    assert_eq!(result["negativeChecks"][0]["rejected"], json!(true));
    assert_eq!(result["replayRejected"], json!(true));
    assert_eq!(result["stateUnchangedOnRejection"], json!(true));

    write(
        &fixture.0,
        "runtime-config.json",
        serde_json::to_vec(&json!({
            "inputs": {"allowCall": true},
            "state": {"seedValue": "65536"},
            "negativeCases": [{"name":"call-not-allowed","inputs":{"allowCall":false}}]
        }))
        .unwrap()
        .as_slice(),
    );
    let invalid_constructor_argument = run(&fixture.0);
    assert!(!invalid_constructor_argument.status.success());
    assert!(invalid_constructor_argument.stdout.is_empty());
}

// Compare the actual initializer with the source layout, without deriving the
// expected slots from the emitted plan. No installed key or address is implied.
#[test]
#[ignore = "requires fresh ConstructorPreflight SDK output"]
fn constructor_initial_bytes_cover_uint16() -> anyhow::Result<()> {
    check_initial_bytes(None)
}

#[test]
#[ignore = "requires the generated TypeScript constructor corpus"]
fn generated_constructor_initial_bytes_cover_uint16() -> anyhow::Result<()> {
    let corpus = fs::read_to_string(env::var("NOCTIUM_CONSTRUCTOR_SDK_FRAMES")?)?;
    check_initial_bytes(Some(&corpus))
}

fn check_initial_bytes(frames: Option<&str>) -> anyhow::Result<()> {
    use noctium_runtime::artifacts::digest;
    use onchain_runtime::state::{ChargedState, StateValue};
    use sha2::{Digest, Sha256};
    use storage::arena::Sp;

    let dir = PathBuf::from(env::var("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR")?);
    let impact = fs::read(dir.join("ConstructorPreflight.inspect.impact.json"))?;
    assert_eq!(
        digest(&impact),
        "25afc511782450e97bd0bae1c6f48a656cd4d537408cd210960326409c2f0466"
    );
    let plan: Plan = serde_json::from_slice(&impact)?;
    let parse = |state: &str| {
        let raw = format!(r#"{{"inputs":{{}},"state":{state}}}"#);
        noctium_runtime::parse_private_config(raw.as_bytes())
    };
    let initialize = |seed: u64| {
        let config = parse(&format!(r#"{{"seedValue":"{seed}"}}"#))?;
        deployment_state(&plan, &config.state)
    };
    // Match the parsed-map refusals in scripts/proofs/SDKInitializerOperation.lean.
    for (state, column, reason) in [
        (r#"null"#, 25, "invalid type: null"),
        (r#"[]"#, 21, "invalid type: sequence"),
        (
            r#"{"seedValue":"19","seedValue":"20"}"#,
            50,
            "duplicate configuration member",
        ),
        (
            r#"{"seedValue":"19","seed\u0056alue":"19"}"#,
            55,
            "duplicate configuration member",
        ),
    ] {
        let raw = format!(r#"{{"inputs":{{}},"state":{state}}}"#);
        refused_in(
            state,
            serde_json::from_str::<noctium_runtime::Config>(&raw),
            reason,
        );
        refused_in(
            state,
            parse(state),
            &format!("invalid private configuration (line 1, column {column})"),
        );
    }
    for (state, reason) in [
        (r#"{}"#, "missing constructor argument"),
        (r#"{"initialAmount":"19"}"#, "missing constructor argument"),
        (
            r#"{"seedValue":"19","spent":false}"#,
            "constructor argument schema mismatch",
        ),
    ] {
        refused_in(state, deployment_state(&plan, &parse(state)?.state), reason);
    }
    for (reason, values) in [
        (
            "unsigned input requires decimal string",
            vec![Json::Null, json!(true), json!(19), json!([]), json!({})],
        ),
        (
            "expected canonical unsigned decimal string",
            vec![
                json!(""),
                json!("-1"),
                json!("+1"),
                json!("01"),
                json!(" 19"),
                json!("19 "),
                json!("19.0"),
                json!("1e1"),
                json!("0xff"),
                json!("9".repeat(78)),
            ],
        ),
        ("unsigned value outside declared type", vec![json!("65536")]),
    ] {
        for value in values {
            let state = json!({"seedValue": value}).to_string();
            refused_in(
                value,
                deployment_state(&plan, &parse(&state)?.state),
                reason,
            );
        }
    }
    let bytes = |data| {
        let state = ContractState::<Db> {
            data,
            ..Default::default()
        };
        encoded(&state)
    };
    let reference = |amount: u16, spent: u8| {
        let cells = stored_cells(amount, spent).map(|cell| StateValue::Cell(Sp::new(cell)));
        bytes(ChargedState::new(StateValue::Array(cells.to_vec().into())))
    };
    // Pin the shared serializer independently of the per-seed layout comparison.
    let mut corpus = Sha256::new();
    let mut lines = frames.map(str::lines);
    for seed in 0..=u16::MAX {
        let actual = if let Some(rows) = &mut lines {
            let row = rows
                .next()
                .ok_or_else(|| anyhow::anyhow!("missing SDK seed {seed}"))?;
            let config = parse(row)?;
            bytes(deployment_state(&plan, &config.state)?)
        } else {
            bytes(initialize(seed.into())?)
        };
        assert_eq!(actual, reference(seed, 0), "seed {seed}");
        corpus.update(u64::from(seed).to_le_bytes());
        corpus.update((actual.len() as u64).to_le_bytes());
        corpus.update(&actual);
    }
    if let Some(mut rows) = lines {
        anyhow::ensure!(rows.next().is_none(), "extra SDK constructor frame");
    }
    assert_eq!(
        hex::encode(corpus.finalize()),
        "deb1c8c03578c45ace6053ef301773274879f976114098f6ef2ece7eaea07009"
    );
    let actual = bytes(initialize(19)?);
    assert_ne!(actual, reference(18, 0));
    assert_ne!(actual, reference(19, 1));
    assert_ne!(actual, reference(0, 19));
    let escaped = parse(r#"{"seed\u0056alue":"1\u0039"}"#)?;
    assert_eq!(bytes(deployment_state(&plan, &escaped.state)?), actual);
    Ok(())
}

#[test]
#[ignore = "requires fresh generated SDK constructor and inspection frames"]
fn generated_inspection_checks_all_frames() -> anyhow::Result<()> {
    use anyhow::{Context, ensure};
    use noctium_runtime::parse_private_config;
    use onchain_runtime::state::{ChargedState, StateValue};
    use std::io::{BufRead, BufReader};
    use std::sync::mpsc::sync_channel;
    use std::thread;
    use transient_crypto::curve::Fr;

    type Record = BTreeMap<String, Json>;

    fn check_cells(state: &ChargedState<Db>, sdk: &Record) -> [u64; 2] {
        let StateValue::Array(cells) = state.get_ref() else {
            panic!("expected inspection state array");
        };
        let amount = sdk["initialAmount"]
            .as_str()
            .unwrap()
            .parse::<u16>()
            .unwrap();
        let spent = u8::from(sdk["spent"].as_bool().unwrap());
        assert_eq!(cells.len(), 2, "inspection state {amount}, spent {spent}");
        for (slot, expected) in stored_cells(amount, spent).into_iter().enumerate() {
            let StateValue::Cell(value) = cells.get(slot).unwrap() else {
                panic!("expected scalar slot {slot} for amount {amount}, spent {spent}");
            };
            assert_eq!(
                **value, expected,
                "slot {slot} for amount {amount}, spent {spent}"
            );
        }
        [amount.into(), spent.into()]
    }

    fn check_preimage(
        execution: &noctium_runtime::Execution,
        public: &Record,
        [amount, spent]: [u64; 2],
    ) {
        let allow = u64::from(public["allowCall"].as_bool().unwrap());
        let preimage = &execution.preimage;
        assert!(
            preimage.inputs.is_empty(),
            "private inputs for amount {amount}, allow {allow}, spent {spent}"
        );
        assert!(
            preimage.private_transcript.is_empty(),
            "private transcript for amount {amount}, allow {allow}, spent {spent}"
        );
        assert_eq!(
            preimage.public_transcript_outputs,
            [allow, amount, spent].map(Fr::from),
            "public transcript outputs for amount {amount}, allow {allow}, spent {spent}"
        );
    }

    fn check_amount(
        plan: &Plan,
        circuit: &CheckedCircuit,
        amount: u16,
        raw_config: String,
        frames: Vec<[Record; 4]>,
    ) -> anyhow::Result<()> {
        let constructor = parse_private_config(raw_config.as_bytes())?;
        let initial = deployment_state(plan, &constructor.state)
            .with_context(|| format!("deployment for amount {amount}"))?;

        let prepare_call = |public, state| {
            prepare(
                plan,
                public,
                state,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            )
        };
        // The sole successful frame supplies the actual spent state for both
        // spent rejection cases.
        let [public, _, sdk_state, expected_return] = &frames[2];
        let expected_cells = check_cells(&initial, sdk_state);
        let success = prepare_call(public, &initial)
            .with_context(|| format!("prepare successful inspection for amount {amount}"))?;
        check_preimage(&success, public, expected_cells);
        assert_eq!(
            check(&success, circuit)
                .with_context(|| format!("check successful inspection for amount {amount}"))?,
            [None; 11],
            "inspection groups for amount {amount}"
        );
        assert_eq!(
            &success.returns_json(),
            expected_return,
            "return for amount {amount}"
        );

        let spent_state = &success.after.state;
        for (frame, state) in [(0, &initial), (1, spent_state), (3, spent_state)] {
            let [public, _, sdk_state, _] = &frames[frame];
            let expected_cells = check_cells(state, sdk_state);
            let context = || {
                format!(
                    "amount {amount}, allow {}, spent {}",
                    public["allowCall"], sdk_state["spent"]
                )
            };
            let rejected = prepare_call(public, state).with_context(context)?;
            check_preimage(&rejected, public, expected_cells);
            let error = check(&rejected, circuit).expect_err(&context());
            assert_eq!(
                error.to_string(),
                "native circuit assertion or preimage check failed",
                "{}",
                context()
            );
        }
        Ok(())
    }

    let dir = PathBuf::from(env::var("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR")?);
    let impact = fs::read(dir.join("ConstructorPreflight.inspect.impact.json"))?;
    let plan: Plan = serde_json::from_slice(&impact)?;
    let zkir = fs::read(dir.join("ConstructorPreflight.inspect.zkir"))?;
    let circuit = load_circuit(zkir.as_slice())?;
    let mut constructors =
        BufReader::new(fs::File::open(env::var("NOCTIUM_CONSTRUCTOR_SDK_FRAMES")?)?);
    let mut inspections =
        BufReader::new(fs::File::open(env::var("NOCTIUM_INSPECTION_SDK_FRAMES")?)?);
    let mut line = String::new();

    // Read both ordered streams once. Each worker owns all four calls for
    // one deployment. Small queues bound memory and stop on a failed worker.
    let workers = thread::available_parallelism()?.get().min(4);
    thread::scope(|scope| -> anyhow::Result<()> {
        let mut senders = Vec::new();
        let mut handles = Vec::new();
        for _ in 0..workers {
            let (tx, rx) = sync_channel(8);
            senders.push(tx);
            let (plan, circuit) = (&plan, &circuit);
            handles.push(scope.spawn(move || -> anyhow::Result<usize> {
                let mut checked = 0;
                for (amount, raw, frames) in rx {
                    check_amount(plan, circuit, amount, raw, frames)?;
                    checked += 1;
                }
                Ok(checked)
            }));
        }

        for amount in 0..=u16::MAX {
            line.clear();
            constructors.read_line(&mut line)?;
            ensure!(
                line == format!(r#"{{"seedValue":"{amount}"}}"#) + "\n",
                "unexpected SDK constructor frame for amount {amount}"
            );
            let raw_config = format!(r#"{{"inputs":{{}},"state":{}}}"#, line.trim_end());
            let mut frames = Vec::with_capacity(4);
            for allow in [false, true] {
                for spent in [false, true] {
                    line.clear();
                    inspections.read_line(&mut line)?;
                    let expected = format!(
                        r#"[{{"allowCall":{allow}}},{{}},{{"initialAmount":"{amount}","spent":{spent}}},{{"amountResult":"{amount}"}}]"#
                    );
                    ensure!(
                        line.strip_suffix('\n') == Some(expected.as_str()),
                        "unexpected SDK inspection frame for amount {amount}, allow {allow}, spent {spent}"
                    );
                    frames.push(serde_json::from_str::<[Record; 4]>(&line)?);
                }
            }

            if senders[usize::from(amount) % workers]
                .send((amount, raw_config, frames))
                .is_err()
            {
                break;
            }
        }
        drop(senders);
        let mut checked = 0;
        for handle in handles {
            checked += handle.join().expect("inspection worker panicked")?;
        }
        ensure!(
            checked == 65536,
            "checked only {checked} inspection amounts"
        );
        ensure!(
            constructors.fill_buf()?.is_empty(),
            "extra SDK constructor frame"
        );
        ensure!(
            inspections.fill_buf()?.is_empty(),
            "extra SDK inspection frame"
        );
        Ok(())
    })
}

fn inspect_once(
    plan: &Plan,
    circuit: &CheckedCircuit,
    initial: &onchain_runtime::state::ChargedState<Db>,
) -> anyhow::Result<noctium_runtime::Execution> {
    let inspect = |state, allow: bool| {
        prepare(
            plan,
            &BTreeMap::from([("allowCall".into(), json!(allow))]),
            state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let execution = inspect(initial, true)?;
    assert_eq!(check(&execution, circuit)?, [None; 11]);
    for rejected in [
        inspect(initial, false)?,
        inspect(&execution.after.state, true)?,
    ] {
        refused(
            rejected.preimage.check(circuit.as_ir()),
            "Failed direct assertion",
        );
        refused(
            check(&rejected, circuit),
            "native circuit assertion or preimage check failed",
        );
    }
    Ok(execution)
}

// Each of the eleven unguarded Impact groups follows the two statement headers.
// The constructor initializes host state. Only inspect has a native circuit.
#[test]
#[ignore = "requires fresh NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR and pinned K9 NOCTIUM_CONSTRUCTOR_PROOF_SRS"]
fn constructor_preflight_proves_inspect_from_initialized_state() -> anyhow::Result<()> {
    use futures::executor::block_on;
    use noctium_runtime::{artifacts::digest, field_value, proof::TrustedParameters};
    use onchain_runtime::{
        communication_commitment,
        state::{ChargedState, StateValue},
    };
    use transient_crypto::{
        curve::Fr,
        proofs::{ParamsVerifier, Zkir},
    };

    let dir = PathBuf::from(env::var("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR")?);
    let impact = fs::read(dir.join("ConstructorPreflight.inspect.impact.json"))?;
    let zkir = fs::read(dir.join("ConstructorPreflight.inspect.zkir"))?;
    assert_eq!(
        digest(include_bytes!("../../contracts/ConstructorPreflight.lean")),
        "423a633263754e2ce4c7a3455cb492c9dce44587e4e25f755e813e79137e6211"
    );
    assert_eq!(
        digest(include_bytes!(
            "../../profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
        )),
        "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871"
    );
    assert_eq!(
        digest(&fs::read(dir.join("noctium.json"))?),
        "8e85922ee3070462e12c7d05b04d2a965ec1f460ea1147a0e0ea789626cc89c5"
    );
    assert_eq!(
        digest(&impact),
        "25afc511782450e97bd0bae1c6f48a656cd4d537408cd210960326409c2f0466"
    );
    assert_eq!(
        digest(&zkir),
        "74ffd144ea778c893ddbd5168957931fd49a319eeb81a1e3350fa5994bc5f522"
    );
    let plan: Plan = serde_json::from_slice(&impact)?;
    let circuit = load_circuit(zkir.as_slice())?;
    assert_eq!(circuit.k(), 9);
    let srs = fs::read(env::var("NOCTIUM_CONSTRUCTOR_PROOF_SRS")?)?;
    let params = TrustedParameters::from_bytes(
        &srs,
        circuit.k(),
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    )?;
    let verifier_params = ParamsVerifier::read(srs.as_slice())?;
    let (pk, vk) = block_on(circuit.keygen(&params))?;
    // Independently generated with the pinned ZKIR compiler for this 78-row circuit.
    assert_eq!(
        digest(&encoded(&pk)),
        "59344223d3bbab01e8db146747db9a728911c700d5bbcc922db81b7e3f0c6274"
    );
    assert_eq!(
        digest(&encoded(&vk)),
        "6947f823f5085f4b5dd02b705dba3f62a0f1e945820504bab3f4f6bc6395f553"
    );

    let f = Fr::from;
    let check_cells = |state: &ChargedState<Db>, amount: u16, spent: u8| {
        let StateValue::Array(cells) = state.get_ref() else {
            panic!("expected constructor state array")
        };
        assert_eq!(cells.len(), 2);
        for (slot, expected) in stored_cells(amount, spent).into_iter().enumerate() {
            let StateValue::Cell(value) = cells.get(slot).unwrap() else {
                panic!("expected scalar slot {slot}")
            };
            assert_eq!(**value, expected);
        }
    };
    let initialize = |seed: u64| {
        deployment_state(
            &plan,
            &BTreeMap::from([("seedValue".into(), json!(seed.to_string()))]),
        )
    };
    refused(initialize(65536), "unsigned value outside declared type");
    refused(
        deployment_state(&plan, &BTreeMap::new()),
        "missing constructor argument",
    );
    // prepare uses a zero binding and opening in its offline diagnostic context.
    let statement = |allow: u64, amount: u64, spent: u64| {
        let commitment =
            communication_commitment(AlignedValue::concat(&[]), field_value(f(amount)), f(0));
        let tag = -f(2u64);
        #[rustfmt::skip]
        let fields = [
            f(0), commitment,
            f(16), f(1), f(1), tag, f(allow),
            f(12), f(1), tag, f(allow),
            f(48),
            f(80), f(1), f(1), f(0),
            f(12), f(1), f(2), f(amount),
            f(48),
            f(80), f(1), f(1), f(1),
            f(12), f(1), f(1), f(spent),
            f(16), f(1), f(1), f(1), f(1),
            f(17), f(1), f(1), f(1), f(1),
            f(145),
        ];
        fields
    };
    for seed in [0u64, 19, 65535] {
        let initial = initialize(seed)?;
        let amount = u16::try_from(seed)?;
        check_cells(&initial, amount, 0);
        let execution = inspect_once(&plan, &circuit, &initial)?;
        check_cells(&execution.after.state, amount, 1);
        assert_eq!(
            serde_json::to_value(execution.returns_json())?,
            json!({"amountResult": seed.to_string()})
        );
        let expected = statement(1, seed, 0);
        let preimage = &execution.preimage;
        assert!(preimage.inputs.is_empty());
        assert!(preimage.private_transcript.is_empty());
        assert_eq!(preimage.binding_input, expected[0]);
        assert_eq!(
            preimage.communications_commitment,
            Some((expected[1], f(0)))
        );
        assert_eq!(preimage.public_transcript_inputs, expected[2..]);
        assert_eq!(preimage.public_transcript_outputs, [1, seed, 0].map(f));

        // Keep each public read and return commitment consistent when exercising
        // native guard and width checks, including a valid alternate amount.
        for (allow, amount, spent, refusal) in [
            (0, seed, 0, Some("Failed direct assertion")),
            (1, seed, 1, Some("Failed direct assertion")),
            (1, 65536, 0, Some("is not 16-bit")),
            (1, seed ^ 1, 0, None),
        ] {
            let fields = statement(allow, amount, spent);
            let mut changed = preimage.clone();
            changed.public_transcript_outputs = [allow, amount, spent].map(f).to_vec();
            changed.public_transcript_inputs = fields[2..].to_vec();
            changed.communications_commitment = Some((fields[1], f(0)));
            if let Some(reason) = refusal {
                refused(changed.check(circuit.as_ir()), reason);
            } else {
                changed.check(circuit.as_ir())?;
            }
        }

        let (proof, proved, activity) =
            block_on(circuit.prove(OsRng, &params, pk.clone(), preimage))?;
        assert_eq!(activity, [None; 11]);
        assert_eq!(proved, expected);
        vk.verify(&verifier_params, &proof, expected.into_iter())?;
        // Change only the binding, amount return, allow reads, amount read,
        // spent read, target slot or write value. Each change invalidates the proof.
        let alternate = statement(1, seed ^ 1, 0);
        for (slot, value) in [
            (0, f(1)),
            (1, alternate[1]),
            (6, f(0)),
            (10, f(0)),
            (19, alternate[19]),
            (28, f(1)),
            (33, f(0)),
            (38, f(0)),
        ] {
            let mut changed = expected;
            changed[slot] = value;
            refused_in(
                slot,
                vk.verify(&verifier_params, &proof, changed.into_iter()),
                "Invalid outer proof",
            );
        }
    }
    Ok(())
}

#[path = "common/cell_snapshot.rs"]
mod cell_snapshot;

#[test]
#[ignore = "requires generated SDK frames and a fresh output path"]
fn generated_inspection_reads_native_cells() -> anyhow::Result<()> {
    use cell_snapshot::Snapshot;
    use noctium_runtime::{artifacts::digest, native_ffi::INVALID_ARGUMENT};
    use std::io::Write;

    let dir = PathBuf::from(env::var("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR")?);
    let impact = fs::read(dir.join("ConstructorPreflight.inspect.impact.json"))?;
    let plan: Plan = serde_json::from_slice(&impact)?;
    let circuit = load_circuit(fs::File::open(
        dir.join("ConstructorPreflight.inspect.zkir"),
    )?)?;
    let corpus = fs::read_to_string(env::var("NOCTIUM_CONSTRUCTOR_SDK_FRAMES")?)?;
    let frames: Vec<_> = corpus.lines().collect();
    assert_eq!(frames.len(), 65536);
    let mut results = Vec::new();
    for seed in [0, 19, 65535] {
        let raw = format!(r#"{{"inputs":{{}},"state":{}}}"#, frames[seed]);
        let config = noctium_runtime::parse_private_config(raw.as_bytes())?;
        let initial = deployment_state(&plan, &config.state)?;
        let execution = inspect_once(&plan, &circuit, &initial)?;
        let before = Snapshot::new(impact.clone(), initial);
        let after = Snapshot::new(impact.clone(), execution.after.state.clone());
        let cells = |snapshot: &Snapshot| {
            json!({
                "digest": digest(&snapshot.state),
                "initialAmount": snapshot.read("initialAmount").unwrap(),
                "spent": snapshot.read("spent").unwrap(),
            })
        };
        for name in ["initialAmount", "spent"] {
            assert_eq!(
                after.get(name, &digest(&before.state)),
                Err(INVALID_ARGUMENT)
            );
        }
        results.push(json!({
            "seed": seed,
            "before": cells(&before),
            "after": cells(&after),
            "result": execution.returns_json(),
        }));
    }
    let mut output = fs::File::create_new(env::var("NOCTIUM_INSPECTION_SDK_RESULTS")?)?;
    output.write_all(&serde_json::to_vec(&results)?)?;
    Ok(())
}

#[test]
#[ignore = "requires fresh constructor artifacts and NOCTIUM_INSPECTION_HISTORY from Lean"]
fn inspection_matches_lean_histories() -> anyhow::Result<()> {
    use onchain_runtime::state::StateValue;

    let dir = PathBuf::from(env::var("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR")?);
    let plan: Plan = serde_json::from_slice(&fs::read(
        dir.join("ConstructorPreflight.inspect.impact.json"),
    )?)?;
    let zkir = fs::read(dir.join("ConstructorPreflight.inspect.zkir"))?;
    let circuit = load_circuit(zkir.as_slice())?;
    type History = (u64, Vec<bool>, Vec<Option<u64>>, u16, bool);
    let rows: Vec<History> =
        serde_json::from_slice(&fs::read(env::var("NOCTIUM_INSPECTION_HISTORY")?)?)?;
    let mut histories = rows.into_iter();
    for seed in [0u64, 19, 65535] {
        for size in 0..=4 {
            for mask in 0..(1 << size) {
                let (source, requests, replies, amount, spent) =
                    histories.next().expect("missing Lean history");
                assert_eq!(source, seed);
                let schedule: Vec<_> = (0..size).rev().map(|i| mask & (1 << i) != 0).collect();
                assert_eq!(requests, schedule);
                assert_eq!(requests.len(), replies.len());
                let mut state = deployment_state(
                    &plan,
                    &BTreeMap::from([("seedValue".into(), json!(seed.to_string()))]),
                )?;
                for (allow, reply) in requests.into_iter().zip(replies) {
                    let execution = prepare(
                        &plan,
                        &BTreeMap::from([("allowCall".into(), json!(allow))]),
                        &state,
                        &ledger::structure::INITIAL_PARAMETERS,
                        ContractAddress::default(),
                    )?;
                    // Only a successful native check commits the proposed state.
                    let actual = match check(&execution, &circuit) {
                        Ok(groups) => {
                            assert_eq!(groups, [None; 11]);
                            let value = serde_json::to_value(execution.returns_json())?;
                            state = execution.after.state;
                            Some(value)
                        }
                        Err(error) => {
                            assert_eq!(
                                error.to_string(),
                                "native circuit assertion or preimage check failed"
                            );
                            None
                        }
                    };
                    assert_eq!(
                        actual,
                        reply.map(|value| json!({"amountResult": value.to_string()}))
                    );
                }
                let StateValue::Array(cells) = state.get_ref() else {
                    panic!("missing inspection state");
                };
                assert_eq!(cells.len(), 2);
                for (slot, expected) in stored_cells(amount, spent.into()).into_iter().enumerate() {
                    let StateValue::Cell(actual) = cells.get(slot).unwrap() else {
                        panic!("missing inspection cell {slot}");
                    };
                    assert_eq!(**actual, expected);
                }
            }
        }
    }
    assert!(histories.next().is_none(), "extra Lean history");
    Ok(())
}
