#![cfg(feature = "zkir-321")]

#[path = "common/cell_snapshot.rs"]
mod cell_snapshot;

use anyhow::{Context as _, Result, ensure};
use base_crypto::fab::AlignedValue;
use cell_snapshot::Snapshot;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use noctium_runtime::{
    Execution, Plan, check, constructor::deployment_state, field_value, parse_private_config,
    prepare, proof::TrustedParameters, zkir::IrSource,
};
use onchain_runtime::communication_commitment;
use rand::rngs::OsRng;
use serde_json::json;
use std::{collections::BTreeMap, env, fs, path::Path};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, ProverKey, VerifierKey, Zkir},
};

const SEEDS: [u16; 6] = [0, 1, 255, 256, 32768, 65535];
const K7_SHA256: &str = "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d";
const NATIVE_REFUSAL: &str = "native circuit assertion or preimage check failed";

struct InspectProver {
    parameters: TrustedParameters,
    verifier_parameters: ParamsVerifier,
    proving_key: ProverKey<IrSource>,
    verifier_key: VerifierKey,
    verified: usize,
    rejected: usize,
}

impl InspectProver {
    fn new(circuit: &IrSource, path: &Path) -> Result<Self> {
        let k = circuit.k();
        ensure!(k == 7, "expected the K7 inspect circuit, got K{k}");
        let bytes = fs::read(path).with_context(|| format!("read {}", path.display()))?;
        let parameters = TrustedParameters::from_bytes(&bytes, k, K7_SHA256)?;
        let verifier_parameters = ParamsVerifier::read(bytes.as_slice())?;
        let (proving_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
        Ok(Self {
            parameters,
            verifier_parameters,
            proving_key,
            verifier_key,
            verified: 0,
            rejected: 0,
        })
    }

    fn reject(&mut self, circuit: &IrSource, execution: &Execution) -> Result<()> {
        let Err(error) = block_on(circuit.prove(
            OsRng,
            &self.parameters,
            self.proving_key.clone(),
            &execution.preimage,
        )) else {
            anyhow::bail!("upstream prover accepted an invalid inspect assignment");
        };
        ensure!(
            error.root_cause().to_string() == "Failed direct assertion",
            "unexpected inspect prover refusal: {error:#}"
        );
        self.rejected += 1;
        Ok(())
    }

    fn verify(
        &mut self,
        circuit: &IrSource,
        execution: &Execution,
        statement: [Fr; 40],
    ) -> Result<()> {
        let (proof, actual, activity) = block_on(circuit.prove(
            OsRng,
            &self.parameters,
            self.proving_key.clone(),
            &execution.preimage,
        ))?;
        assert_eq!(activity, [None; 11], "inspect proof activity");
        assert_eq!(actual, statement, "inspect proof statement");
        self.verifier_key
            .verify(&self.verifier_parameters, &proof, statement.into_iter())
            .context("verify the inspect proof")?;
        self.verified += 1;
        Ok(())
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Outcome {
    Completed,
    Constraint,
    Guard,
}

struct Row {
    seed: u16,
    spent: bool,
    allow: bool,
}

impl Row {
    fn parse_outcome(&self, line: &str) -> Result<Outcome> {
        let columns = line.split('\t').collect::<Vec<_>>();
        let [seed, spent, allow, outcome] = columns.as_slice() else {
            anyhow::bail!("expected four tab-delimited fields");
        };
        ensure!(
            seed.parse::<u16>()? == self.seed
                && spent.parse::<u8>()? == u8::from(self.spent)
                && allow.parse::<u8>()? == u8::from(self.allow),
            "unexpected inspect matrix inputs: {line}"
        );
        match *outcome {
            "completed" => Ok(Outcome::Completed),
            "constraint" => Ok(Outcome::Constraint),
            "guard" => Ok(Outcome::Guard),
            _ => anyhow::bail!("unexpected inspect matrix outcome: {outcome}"),
        }
    }

    fn statement(&self) -> [Fr; 40] {
        let f = Fr::from;
        let allow = f(u64::from(self.allow));
        let amount = f(u64::from(self.seed));
        let spent = f(u64::from(self.spent));
        // Offline preparation uses a zero binding and commitment opening.
        let commitment =
            communication_commitment(AlignedValue::concat(&[]), field_value(amount), f(0));
        let tag = -f(2u64);
        // Public permission, two state reads, and the write to spent.
        #[rustfmt::skip]
        let fields = [
            f(0), commitment,
            f(16), f(1), f(1), tag, allow,
            f(12), f(1), tag, allow,
            f(48),
            f(80), f(1), tag, f(0),
            f(12), f(1), tag, amount,
            f(48),
            f(80), f(1), tag, f(1),
            f(12), f(1), tag, spent,
            f(16), f(1), f(1), tag, f(1),
            f(17), f(1), f(1), tag, f(1),
            f(145),
        ];
        fields
    }

    fn check_outcome(
        &self,
        execution: &Execution,
        circuit: &IrSource,
        expected: Outcome,
    ) -> Result<[Fr; 40]> {
        let statement = self.statement();
        let preimage = &execution.preimage;
        assert!(preimage.inputs.is_empty(), "inspect call arguments");
        assert!(
            preimage.private_transcript.is_empty(),
            "inspect private transcript"
        );
        assert_eq!(preimage.binding_input, statement[0], "inspect binding");
        assert_eq!(
            preimage.communications_commitment,
            Some((statement[1], Fr::from(0u64))),
            "inspect return commitment"
        );
        assert_eq!(
            preimage.public_transcript_inputs,
            statement[2..],
            "inspect public statement"
        );
        let reads = &preimage.public_transcript_outputs;
        assert_eq!(
            reads,
            &[
                u64::from(self.allow),
                u64::from(self.seed),
                u64::from(self.spent)
            ]
            .map(Fr::from),
            "inspect permission, amount and spent reads"
        );
        let checked = check(execution, circuit);
        let actual = match checked {
            Ok(groups) => {
                assert_eq!(groups, [None; 11], "inspect activity");
                Outcome::Completed
            }
            Err(error) => {
                ensure!(
                    error.to_string() == NATIVE_REFUSAL,
                    "unexpected refusal: {error}"
                );
                // The native checker gives one error for both assertions. The
                // first assertion checks permission before the spent guard.
                if reads[0] == Fr::from(0u64) {
                    Outcome::Constraint
                } else if reads[2] == Fr::from(1u64) {
                    Outcome::Guard
                } else {
                    return Err(error).context("native checker refused the allowed unspent call");
                }
            }
        };
        assert_eq!(actual, expected, "inspect outcome");
        Ok(statement)
    }
}

fn check_cells(snapshot: &Snapshot, seed: u16, spent: bool) -> Result<()> {
    for (name, value) in [
        ("initialAmount", json!(seed.to_string())),
        ("spent", json!(spent)),
    ] {
        let response = snapshot
            .read(name)
            .map_err(|status| anyhow::anyhow!("{name} Cell status {status}"))?;
        assert_eq!(
            response,
            json!({"abiVersion":1,"kind":"cell","value":value})
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires generated ConstructorPreflight artifacts and a Lean inspect matrix"]
fn inspect_processor_matrix() -> Result<()> {
    let dir = env::var_os("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR")
        .context("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR must point to the constructor artifacts")?;
    let dir = Path::new(&dir);
    let impact = fs::read(dir.join("ConstructorPreflight.inspect.impact.json"))?;
    let zkir = fs::read(dir.join("ConstructorPreflight.inspect.zkir"))?;
    let plan: Plan = serde_json::from_slice(&impact)?;
    assert_eq!(plan.entrypoint, "inspect");
    let circuit = IrSource::load(zkir.as_slice())?;
    let mut prover = env::var_os("NOCTIUM_CONSTRUCTOR_PROOF_SRS")
        .map(|path| InspectProver::new(&circuit, Path::new(&path)))
        .transpose()?;
    let matrix = fs::read_to_string(
        env::var_os("NOCTIUM_INSPECT_MATRIX")
            .context("NOCTIUM_INSPECT_MATRIX must point to the generated inspect matrix TSV")?,
    )?;
    let mut lines = matrix.lines();
    for seed in SEEDS {
        let config = parse_private_config(
            json!({"inputs":{},"state":{"seedValue":seed.to_string()}})
                .to_string()
                .as_bytes(),
        )?;
        let initial = deployment_state(&plan, &config.state)?;
        check_cells(&Snapshot::new(impact.clone(), initial.clone()), seed, false)?;

        let prepare_call = |state, allow| {
            prepare(
                &plan,
                &BTreeMap::from([("allowCall".into(), json!(allow))]),
                state,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            )
        };

        // An actual checked call supplies the spent state for both spent rows.
        let accepted = prepare_call(&initial, true)?;
        let success = Row {
            seed,
            spent: false,
            allow: true,
        };
        let statement = success
            .check_outcome(&accepted, &circuit, Outcome::Completed)
            .with_context(|| format!("first inspect for seed {seed}"))?;
        for spent in [false, true] {
            for allow in [false, true] {
                let row = Row { seed, spent, allow };
                let label = || format!("seed {seed}, spent {spent}, allow {allow}");
                let expected = row
                    .parse_outcome(lines.next().with_context(label)?)
                    .with_context(label)?;
                if !spent && allow {
                    assert_eq!(expected, Outcome::Completed, "{}", label());
                    assert_eq!(
                        accepted.returns_json(),
                        BTreeMap::from([("amountResult".into(), json!(seed.to_string()))]),
                        "{}",
                        label()
                    );
                    if let Some(prover) = &mut prover {
                        prover
                            .verify(&circuit, &accepted, statement)
                            .with_context(label)?;
                    }
                } else {
                    let state = if spent {
                        &accepted.after.state
                    } else {
                        &initial
                    };
                    let execution = prepare_call(state, allow).with_context(label)?;
                    row.check_outcome(&execution, &circuit, expected)
                        .with_context(label)?;
                    if let Some(prover) = &mut prover {
                        prover.reject(&circuit, &execution).with_context(label)?;
                    }
                }
            }
        }
        check_cells(
            &Snapshot::new(impact.clone(), accepted.after.state),
            seed,
            true,
        )?;
    }
    ensure!(lines.next().is_none(), "extra inspect matrix row");
    if let Some(prover) = prover {
        let verified = prover.verified;
        assert_eq!(verified, 6, "incomplete inspect proof coverage");
        let rejected = prover.rejected;
        assert_eq!(rejected, 18, "incomplete inspect rejection coverage");
        println!("\nConstructorPreflight K7 verified {verified} rejected {rejected}");
    }
    Ok(())
}
