#[path = "common/input.rs"]
mod input;
use anyhow::{Context, Result, ensure};
use base_crypto::{fab::AlignedValue, hash::HashOutput};
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use input::input_path;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, artifacts::digest, check, create_state, field_value,
    load_circuit, prepare, proof::TrustedParameters, zkir::IrSource,
};
use onchain_runtime::{
    communication_commitment,
    state::{ChargedState, EntryPointBuf},
};
use rand::rngs::OsRng;
use serde_json::{Value, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, fs, path::Path};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, ProverKey, VerifierKey, Zkir},
};

const STEM: &str = "TypedWitness.PairCaller.forward";
const SRS_SHA256: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
const ACTIVE: [Option<usize>; 12] = [None; 12];
type Record = BTreeMap<String, Value>;

struct Caller {
    plan: Plan,
    circuit: CheckedCircuit,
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
        let circuit = load_circuit(zkir.as_slice())?;
        ensure!(circuit.k() == 9, "expected the PairCaller K9 circuit");
        Ok(Self { plan, circuit })
    }

    fn inspect(
        &self,
        row: Row,
        route: [u8; 32],
        initial: &ChargedState<Db>,
        prover: &mut CallerProver,
    ) -> Result<()> {
        let execution = prepare(
            &self.plan,
            &row.inputs(),
            initial,
            &INITIAL_PARAMETERS,
            ContractAddress(HashOutput([8; 32])),
        )?;
        assert_eq!(check(&execution, &self.circuit)?, ACTIVE);
        assert_eq!(execution.activity_schedule, ACTIVE);
        let preimage = &execution.preimage;
        assert!(preimage.inputs.is_empty());
        assert_eq!(preimage.private_transcript, row.fields());
        assert!(execution.returns_json().is_empty());
        assert_eq!(&execution.after.state, initial);

        let [opening, amount, okay, expected] = row.fields();
        let selector = EntryPointBuf(b"claim".to_vec()).ep_hash();
        let linked = communication_commitment(
            AlignedValue::concat(&[field_value(amount), field_value(okay)]),
            field_value(expected),
            opening,
        );
        let mut claims = execution.after.effects.claimed_contract_calls.iter();
        let (sequence, claim_route, claim_selector, claim_commitment) = claims
            .next()
            .context("native caller did not record a claim")?
            .into_inner();
        assert!(claims.next().is_none(), "extra claimed contract call");
        assert_eq!(sequence, 0, "claim sequence");
        assert_eq!(claim_route, ContractAddress(HashOutput(route)));
        assert_eq!(claim_selector, selector, "claim_selector");
        assert_eq!(claim_commitment, linked, "claim_commitment");

        // Diagnostic prepare uses a zero binding field and a zero opening for
        // the caller's own empty argument and return payloads.
        let zero = Fr::from(0u64);
        let empty = AlignedValue::concat(&[]);
        let own = communication_commitment(empty.clone(), empty, zero);
        assert_eq!(preimage.binding_input, zero);
        assert_eq!(preimage.communications_commitment, Some((own, zero)));
        let route_fields = bytes32_limbs(route);
        assert_eq!(preimage.public_transcript_outputs, route_fields);
        let statement = caller_statement(own, route_fields, bytes32_limbs(selector.0), linked);
        assert_eq!(preimage.public_transcript_inputs, statement[2..]);
        prover.verify(&self.circuit, &execution, statement)?;
        Ok(())
    }
}

fn bytes32_limbs(mut bytes: [u8; 32]) -> [Fr; 2] {
    let high = Fr::from(u64::from(bytes[31]));
    bytes[31] = 0;
    [high, Fr::from_le_bytes(&bytes).unwrap()]
}

fn caller_statement(
    own: Fr,
    [route_high, route_low]: [Fr; 2],
    [selector_high, selector_low]: [Fr; 2],
    linked: Fr,
) -> [Fr; 36] {
    let f = Fr::from;
    let field_tag = -f(2u64);
    // Two proof header fields, the route read, and the claimed call operation.
    #[rustfmt::skip]
    let statement = [
        f(0), own,
        f(48), f(80), f(1), f(1), f(0),
        f(12), f(1), f(32), route_high, route_low,
        f(64), f(128), f(1), f(1), f(3), f(48), f(4),
        f(16), f(1), f(3), f(32), f(32), field_tag, route_high, route_low,
        selector_high, selector_low, linked,
        f(23), f(160), f(16), f(0), f(162), f(64),
    ];
    statement
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Row {
    route_index: usize,
    opening: u64,
    amount: u8,
    okay: u8,
    expected: u8,
}

impl Row {
    fn parse(line: &str) -> Result<Self> {
        let fields: Vec<_> = line.split('\t').collect();
        let [route_index, opening, amount, okay, expected] = fields.as_slice() else {
            anyhow::bail!("expected five tab-delimited caller fields");
        };
        Ok(Self {
            route_index: route_index.parse()?,
            opening: opening.parse()?,
            amount: amount.parse()?,
            okay: okay.parse()?,
            expected: expected.parse()?,
        })
    }

    fn inputs(self) -> Record {
        Record::from([
            ("opening".into(), json!(self.opening.to_string())),
            ("requestAmount".into(), json!(self.amount.to_string())),
            ("requestOkay".into(), json!(self.okay == 1)),
            ("expected".into(), json!(self.expected.to_string())),
        ])
    }

    fn fields(self) -> [Fr; 4] {
        [
            self.opening,
            u64::from(self.amount),
            u64::from(self.okay),
            u64::from(self.expected),
        ]
        .map(Fr::from)
    }
}

struct CallerProver {
    parameters: TrustedParameters,
    verifier_parameters: ParamsVerifier,
    prover_key: ProverKey<IrSource>,
    verifier_key: VerifierKey,
    verified: usize,
}

impl CallerProver {
    fn new(circuit: &CheckedCircuit, path: &Path) -> Result<Self> {
        let srs =
            fs::read(path).with_context(|| format!("read K9 parameters at {}", path.display()))?;
        let parameters = TrustedParameters::from_bytes(&srs, circuit.k(), SRS_SHA256)?;
        let verifier_parameters = ParamsVerifier::read(srs.as_slice())?;
        let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
        // Independent key digests from the pinned ZKIR compiler.
        let mut prover_bytes = Vec::new();
        let mut verifier_bytes = Vec::new();
        tagged_serialize(&prover_key, &mut prover_bytes)?;
        tagged_serialize(&verifier_key, &mut verifier_bytes)?;
        assert_eq!(
            digest(&prover_bytes),
            "c6687e3900557816f1d9670495fa42e234f02618fddcca8f3e8f7750cd24c3dd"
        );
        assert_eq!(
            digest(&verifier_bytes),
            "265bfa262023386eadac0a04662b70a84cf4a2289fbc890667f835966eff0369"
        );
        Ok(Self {
            parameters,
            verifier_parameters,
            prover_key,
            verifier_key,
            verified: 0,
        })
    }

    fn verify(
        &mut self,
        circuit: &CheckedCircuit,
        execution: &Execution,
        statement: [Fr; 36],
    ) -> Result<()> {
        let (proof, proved, activity) = block_on(circuit.prove(
            OsRng,
            &self.parameters,
            self.prover_key.clone(),
            &execution.preimage,
        ))
        .context("prove the PairCaller call")?;
        assert_eq!(activity, ACTIVE);
        assert_eq!(proved, statement);
        self.verifier_key
            .verify(&self.verifier_parameters, &proof, statement.into_iter())
            .context("verify the PairCaller proof")?;
        self.verified += 1;
        Ok(())
    }
}

#[test]
#[ignore = "needs WitnessSource output, a Lean caller matrix and the K9 parameters"]
fn caller_processor_matrix() -> Result<()> {
    let caller = Caller::load(&input_path(
        "NOCTIUM_PAIR_ARTIFACT_DIR",
        "the ledger and witness output of contracts/WitnessSource.lean",
    ))?;
    let mut prover = CallerProver::new(
        &caller.circuit,
        &input_path(
            "NOCTIUM_PAIR_CALLER_PROOF_SRS",
            "the K9 parameter file bls_midnight_2p9",
        ),
    )?;
    let matrix = fs::read_to_string(input_path(
        "NOCTIUM_CALLER_MATRIX",
        "the Caller matrix of scripts/proofs/emit-processor-matrix.sh",
    ))?;
    let mut lines = matrix.lines();
    let mut checked = 0;
    let routes: [[u8; 32]; 2] = [
        std::array::from_fn(|index| index as u8),
        std::array::from_fn(|index| 255 - index as u8),
    ];
    for (route_index, route) in routes.into_iter().enumerate() {
        let initial = create_state(
            &caller.plan,
            &Record::from([("route".into(), json!({"kind":"bytes","values":route}))]),
        )?;
        for opening in [0, 101, 65535] {
            for amount in [0, 255] {
                for okay in [0, 1] {
                    for expected in [0, 14, 255] {
                        let scheduled = Row {
                            route_index,
                            opening,
                            amount,
                            okay,
                            expected,
                        };
                        let label = || format!("caller row {scheduled:?}");
                        let row =
                            Row::parse(lines.next().with_context(label)?).with_context(label)?;
                        ensure!(
                            row == scheduled,
                            "unexpected or repeated caller matrix row {row:?}"
                        );
                        caller
                            .inspect(row, route, &initial, &mut prover)
                            .with_context(label)?;
                        checked += 1;
                    }
                }
            }
        }
    }
    ensure!(lines.next().is_none(), "extra caller matrix row");
    assert_eq!(checked, 72);
    println!("\nPairCaller inspected {checked} claims");
    let verified = prover.verified;
    assert_eq!(verified, 72, "incomplete caller proof coverage");
    println!("PairCaller K9 verified {verified}");
    Ok(())
}
