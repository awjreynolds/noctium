#![cfg(feature = "zkir-321")]

#[path = "common/cell_snapshot.rs"]
mod cell_snapshot;

use anyhow::{Context as _, Result, ensure};
use base_crypto::{fab::AlignedValue, hash::HashOutput};
use cell_snapshot::Snapshot;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Db, Plan, check, create_state, field_value, prepare, zkir::IrSource};
use onchain_runtime::{
    communication_commitment,
    state::{ChargedState, EntryPointBuf, StateValue},
};
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    env, fs,
    io::{BufRead, BufReader, BufWriter, Write},
    path::Path,
    sync::Mutex,
    thread,
};
use transient_crypto::curve::Fr;

const STEM: &str = "TypedWitness.PairCaller.forward";
const OPENING: u64 = 101;
const FRAMES_PER_AMOUNT: usize = 512;
const ROUTE: [u8; 32] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31,
];
static CELL_READ: Mutex<()> = Mutex::new(());

type Record = BTreeMap<String, Value>;

struct Caller {
    impact: Vec<u8>,
    plan: Plan,
    circuit: IrSource,
    initial: ChargedState<Db>,
    selector: HashOutput,
    route: Value,
}

impl Caller {
    fn load(dir: &Path) -> Result<Self> {
        let impact = fs::read(dir.join(format!("{STEM}.impact.json")))?;
        let raw: Value = serde_json::from_slice(&impact)?;
        assert_eq!(raw["contractName"], "TypedWitness.PairCaller");
        assert_eq!(raw["nativeCircuitFile"], format!("{STEM}.zkir"));
        assert_eq!(
            raw["state"],
            json!([{"kind":{"cell":"Bytes<32>"},"name":"route"}])
        );
        let plan: Plan = serde_json::from_value(raw)?;
        assert_eq!(plan.entrypoint, "forward");
        assert!(plan.call_inputs.is_empty());
        assert!(plan.returns.is_empty());
        assert_eq!(
            plan.circuit
                .inputs
                .iter()
                .map(|input| (input.name.as_str(), input.visibility.as_str()))
                .collect::<Vec<_>>(),
            [
                ("opening", "private"),
                ("requestAmount", "private"),
                ("requestOkay", "private"),
                ("expected", "private")
            ]
        );
        let zkir = fs::read(dir.join(format!("{STEM}.zkir")))?;
        let circuit = IrSource::load(zkir.as_slice())?;
        let route = json!({"kind":"bytes","values":ROUTE});
        let initial = create_state(&plan, &Record::from([("route".into(), route.clone())]))?;
        let selector = EntryPointBuf(b"claim".to_vec()).ep_hash();
        Ok(Self {
            impact,
            plan,
            circuit,
            initial,
            selector,
            route,
        })
    }

    fn observe(&self, row: Row, frame: Value) -> Result<Readback> {
        assert_eq!(
            frame,
            row.frame(&self.route),
            "unexpected caller SDK frame for {row:?}"
        );
        let inputs: Record = serde_json::from_value(frame["private"].clone())?;
        let execution = prepare(
            &self.plan,
            &inputs,
            &self.initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress(HashOutput([8; 32])),
        )?;
        check(&execution, &self.circuit)?;
        assert!(execution.preimage.inputs.is_empty());
        let [opening, amount, okay, expected] = [
            OPENING,
            u64::from(row.amount),
            u64::from(row.okay),
            u64::from(row.expected),
        ]
        .map(Fr::from);
        assert_eq!(
            execution.preimage.private_transcript,
            [opening, amount, okay, expected],
            "caller private transcript for {row:?}"
        );
        assert!(
            execution.returns_json().is_empty(),
            "unexpected SDK result for {row:?}"
        );

        // The actual claim comes from the caller's native effects. The reference
        // commitment uses the ledger API with the expected argument and return order.
        let mut claims = execution.after.effects.claimed_contract_calls.iter();
        let claim = claims
            .next()
            .context("native caller did not record a claim")?;
        assert!(claims.next().is_none(), "extra claim for {row:?}");
        let (_, target, selector, commitment) = claim.into_inner();
        assert_eq!(
            target,
            ContractAddress(HashOutput(ROUTE)),
            "claim target for {row:?}"
        );
        assert_eq!(selector, self.selector, "claim selector for {row:?}");
        assert_eq!(
            commitment,
            communication_commitment(
                AlignedValue::concat(&[field_value(amount), field_value(okay)]),
                field_value(expected),
                opening,
            ),
            "claim commitment for {row:?}"
        );

        let StateValue::Array(slots) = execution.after.state.get_ref() else {
            anyhow::bail!("missing caller ledger for {row:?}");
        };
        ensure!(
            slots.len() == 1,
            "unexpected caller ledger shape for {row:?}"
        );
        let Some(StateValue::Cell(route)) = slots.get(0) else {
            anyhow::bail!("missing caller route Cell for {row:?}");
        };
        assert_eq!(
            &**route,
            &AlignedValue::from(HashOutput(ROUTE)),
            "aligned caller route for {row:?}"
        );
        let snapshot = Snapshot::new(self.impact.clone(), execution.after.state);
        let cell = {
            // The native FFI uses process-wide reservations.
            let _reservation = CELL_READ.lock().expect("route getter lock poisoned");
            snapshot
                .read("route")
                .map_err(|status| anyhow::anyhow!("route Cell status {status}"))?
        };
        assert_eq!(
            cell,
            json!({"abiVersion":1,"kind":"cell","value":self.route}),
            "caller route getter for {row:?}"
        );
        Ok(Readback {
            row,
            result: None,
            state: Route {
                route: cell["value"].clone(),
            },
        })
    }
}

#[derive(Clone, Copy, Debug, Serialize)]
struct Row {
    amount: u8,
    okay: bool,
    expected: u8,
}

impl Row {
    fn frame(self, route: &Value) -> Value {
        json!({
            "public": {},
            "private": {
                "opening": OPENING.to_string(),
                "requestAmount": self.amount.to_string(),
                "requestOkay": self.okay,
                "expected": self.expected.to_string(),
            },
            "state": {"route": route},
        })
    }
}

#[derive(Serialize)]
struct Readback {
    #[serde(flatten)]
    row: Row,
    result: Option<()>,
    state: Route,
}

#[derive(Serialize)]
struct Route {
    route: Value,
}

#[test]
#[ignore = "requires generated caller artifacts, SDK frames and a new output path"]
fn generated_pair_caller_abi_readback() -> Result<()> {
    let artifacts = env::var("NOCTIUM_CALLER_ARTIFACT_DIR")?;
    let frames_path = env::var("NOCTIUM_CALLER_SDK_FRAMES")?;
    let mut output = BufWriter::new(fs::File::create_new(env::var(
        "NOCTIUM_CALLER_ABI_RESULTS",
    )?)?);
    let workers = thread::available_parallelism()?.get().min(4);
    thread::scope(|scope| -> Result<()> {
        let mut jobs = Vec::new();
        for worker in 0..workers {
            let start = 256 * worker / workers;
            let end = 256 * (worker + 1) / workers;
            let artifacts = Path::new(&artifacts);
            let frames_path = &frames_path;
            jobs.push(scope.spawn(move || -> Result<Vec<u8>> {
                let caller = Caller::load(artifacts)?;
                let mut frames = BufReader::new(fs::File::open(frames_path)?);
                for _ in 0..start * FRAMES_PER_AMOUNT {
                    ensure!(frames.skip_until(b'\n')? > 0, "short caller frame prefix");
                }
                let mut line = String::new();
                let mut results = Vec::new();
                for index in start * FRAMES_PER_AMOUNT..end * FRAMES_PER_AMOUNT {
                    let row = Row {
                        amount: (index / FRAMES_PER_AMOUNT) as u8,
                        okay: (index / 256) % 2 == 1,
                        expected: (index % 256) as u8,
                    };
                    line.clear();
                    frames.read_line(&mut line)?;
                    ensure!(
                        line.ends_with('\n'),
                        "missing or incomplete caller SDK frame for {row:?}"
                    );
                    let frame = serde_json::from_str(&line)
                        .with_context(|| format!("parse caller SDK frame for {row:?}"))?;
                    let result = caller
                        .observe(row, frame)
                        .with_context(|| format!("caller readback for {row:?}"))?;
                    serde_json::to_writer(&mut results, &result)?;
                    results.push(b'\n');
                }
                if end == 256 {
                    ensure!(frames.fill_buf()?.is_empty(), "extra caller SDK frame");
                }
                Ok(results)
            }));
        }
        for job in jobs {
            output.write_all(&job.join().expect("caller readback worker panicked")?)?;
        }
        Ok(())
    })?;
    output.flush()?;
    Ok(())
}

#[test]
#[ignore = "requires generated caller artifacts"]
fn generated_pair_caller_readback_smoke() -> Result<()> {
    let artifacts = env::var("NOCTIUM_CALLER_ARTIFACT_DIR")?;
    let caller = Caller::load(Path::new(&artifacts))?;
    for (amount, okay, expected) in [(0, false, 255), (7, false, 14), (255, true, 0)] {
        let row = Row {
            amount,
            okay,
            expected,
        };
        caller.observe(row, row.frame(&caller.route))?;
    }
    Ok(())
}
