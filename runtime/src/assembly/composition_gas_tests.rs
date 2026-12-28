use super::{CheckedNativeCall, assemble_checked_calls, decode};
use crate::{CheckedCircuit, load_circuit};
use crate::{Db, Execution, Plan, bundles::Fixture, profile, proof::IndependentComposition};
use coin_structure::contract::ContractAddress;
use ledger::structure::{
    ContractCall, INITIAL_PARAMETERS, LedgerParameters, LedgerState, ProofKind,
};
use onchain_runtime::{
    context::QueryContext,
    error::TranscriptRejected,
    result_mode::ResultModeVerify,
    state::{ChargedState, ContractState, EntryPointBuf, StateValue},
    transcript::Transcript,
    vm_error::OnchainProgramError,
};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use storage::{arena::Sp, storage::HashMap};
use transient_crypto::curve::Fr;

const TTL: u64 = 2_000_000_000;
const ENTRIES: u16 = 1_000;
const FIELD: &str = "0xfffffffffefffffffe5bfeff02a4bd5305d8a10908d83933487d9d2953a7ed73";

type PublicCall = (ContractAddress, Vec<Transcript<Db>>);

struct Composition {
    circuit: CheckedCircuit,
    initial: ChargedState<Db>,
    executions: Vec<(ChargedState<Db>, Execution)>,
}

fn address(byte: u8) -> ContractAddress {
    ContractAddress(base_crypto::hash::HashOutput([byte; 32]))
}

fn chain_parameters() -> LedgerParameters {
    decode(include_bytes!(
        "../../tests/fixtures/ledger-parameters/development.params"
    ))
    .unwrap()
}

fn push(alignment: &str, value: &str, storage: bool) -> Json {
    json!({"op": "push", "alignment": alignment, "storage": storage,
        "expression": {"tag": "constant", "value": value}})
}

fn plan(state: Json, operations: Json) -> Plan {
    let mut plan = Fixture::new().json("entry.impact.json");
    plan["state"] = json!([state]);
    plan["operations"] = operations;
    serde_json::from_value(plan).unwrap()
}

fn circuit(operations: &[&[&str]]) -> CheckedCircuit {
    let impact = |inputs| json!({"op": "impact", "guard": "0x01", "inputs": inputs});
    let circuit = json!({
        "version": profile::zkir_version(),
        "do_communications_commitment": true,
        "inputs": [],
        "outputs": [],
        "instructions": operations.iter().map(impact).collect::<Vec<_>>(),
    });
    load_circuit(circuit.to_string().as_bytes()).unwrap()
}

fn cell_writes(parameters: &LedgerParameters) -> Composition {
    let plan = plan(
        json!({"name": "total", "kind": {"cell": "UIntRange<65536>"}}),
        json!([
            push("bytes:1", "0", false),
            push("bytes:2", "7", true),
            {"op": "insert", "n": 1}
        ]),
    );
    let circuit = circuit(&[
        &["0x10", "0x01", "0x01", "0x01", "0x00"],
        &["0x11", "0x01", "0x01", "0x02", "0x07"],
        &["0x91"],
    ]);
    let config = BTreeMap::from([("total".into(), json!("0"))]);
    let initial = crate::create_state(&plan, &config).unwrap();
    let addresses = [address(1), address(2), address(1)];
    Composition::prepare(&plan, circuit, initial, &addresses, parameters)
}

fn calls_without_operations(parameters: &LedgerParameters) -> Composition {
    let plan = plan(
        json!({"name": "total", "kind": {"cell": "UIntRange<65536>"}}),
        json!([]),
    );
    let config = BTreeMap::from([("total".into(), json!("0"))]);
    let initial = crate::create_state(&plan, &config).unwrap();
    let addresses = [address(1), address(2)];
    Composition::prepare(&plan, circuit(&[]), initial, &addresses, parameters)
}

fn resets_of_a_large_map(parameters: &LedgerParameters) -> Composition {
    let number = "UIntRange<65536>";
    let plan = plan(
        json!({"name": "totals", "kind": {"map": [number, number]}}),
        json!([
            push("bytes:1", "0", false),
            push("field", "2", false),
            {"op": "new"},
            {"op": "insert", "n": 1}
        ]),
    );
    let circuit = circuit(&[
        &["0x10", "0x01", "0x01", "0x01", "0x00"],
        &["0x10", "0x01", "0x01", FIELD, "0x02"],
        &["0x05"],
        &["0x91"],
    ]);
    let mut totals = HashMap::new();
    for entry in 1..=ENTRIES {
        totals = totals.insert(entry.into(), StateValue::Cell(Sp::new(entry.into())));
    }
    let initial = ChargedState::new(StateValue::Array(vec![StateValue::Map(totals)].into()));
    let addresses = [address(1), address(1)];
    Composition::prepare(&plan, circuit, initial, &addresses, parameters)
}

impl Composition {
    fn prepare(
        plan: &Plan,
        circuit: CheckedCircuit,
        initial: ChargedState<Db>,
        addresses: &[ContractAddress],
        parameters: &LedgerParameters,
    ) -> Self {
        let mut states = BTreeMap::new();
        let mut executions = Vec::new();
        for &address in addresses {
            let before = states.remove(&address).unwrap_or_else(|| initial.clone());
            let execution =
                crate::prepare(plan, &BTreeMap::new(), &before, parameters, address).unwrap();
            states.insert(address, execution.after.state.clone());
            executions.push((before, execution));
        }
        Self {
            circuit,
            initial,
            executions,
        }
    }

    fn checked(&self) -> Vec<CheckedNativeCall<'_>> {
        let openings = 41u64..;
        self.executions
            .iter()
            .zip(openings)
            .map(|((before, execution), opening)| CheckedNativeCall {
                execution,
                circuit: &self.circuit,
                initial_context: QueryContext::new(before.clone(), execution.after.address),
                entry_point: EntryPointBuf(b"call".to_vec()),
                communication_commitment_rand: Fr::from(opening),
            })
            .collect()
    }

    fn assembled(&self, parameters: &LedgerParameters) -> Vec<PublicCall> {
        let mut rng = StdRng::seed_from_u64(1);
        let intent = assemble_checked_calls(&self.checked(), parameters, TTL, &mut rng).unwrap();
        intent.calls().map(public_call).collect()
    }

    fn agreed(&self, parameters: &LedgerParameters) -> Vec<PublicCall> {
        let offers: Vec<_> = self
            .checked()
            .iter()
            .map(|call| call.composition_offer(parameters).unwrap())
            .collect();
        let mut snapshot = LedgerState::<Db>::new("local-test");
        snapshot.parameters = Sp::new(parameters.clone());
        for (_, execution) in &self.executions {
            let contract = ContractState::<Db> {
                data: self.initial.clone(),
                ..Default::default()
            };
            snapshot.contract = snapshot.contract.insert(execution.after.address, contract);
        }
        let mut rng = StdRng::seed_from_u64(1);
        let composition =
            IndependentComposition::freeze(&offers, &snapshot, TTL, &mut rng).unwrap();
        composition
            .draft()
            .calls()
            .iter()
            .map(public_call)
            .collect()
    }

    #[expect(
        clippy::result_large_err,
        reason = "Match the exact upstream transcript rejection in the test"
    )]
    fn run(
        &self,
        calls: Vec<PublicCall>,
        chain: &LedgerParameters,
    ) -> Result<(), TranscriptRejected<Db>> {
        let mut states = BTreeMap::new();
        assert_eq!(calls.len(), self.executions.len());
        for (address, transcripts) in calls {
            assert!(!transcripts.is_empty());
            for transcript in transcripts {
                let before = states
                    .remove(&address)
                    .unwrap_or_else(|| self.initial.clone());
                let after = QueryContext::new(before, address)
                    .run_transcript(&transcript, &chain.cost_model.runtime_cost_model)?;
                states.insert(address, after.context.state);
            }
        }
        Ok(())
    }
}

fn public_call<P: ProofKind<Db>>(call: &ContractCall<P, Db>) -> PublicCall {
    let sections = [&call.guaranteed_transcript, &call.fallible_transcript];
    let transcripts = sections.into_iter().flatten();
    (
        call.address,
        transcripts
            .map(|transcript| (**transcript).clone())
            .collect(),
    )
}

#[test]
fn composed_calls_carry_the_gas_of_the_chain_and_not_of_the_ledger_constant() {
    let chain = chain_parameters();
    let composition = cell_writes(&chain);
    composition
        .run(composition.assembled(&chain), &chain)
        .unwrap();
    composition.run(composition.agreed(&chain), &chain).unwrap();

    let constant = composition.assembled(&INITIAL_PARAMETERS);
    assert!(matches!(
        composition.run(constant, &chain),
        Err(TranscriptRejected::Execution(OnchainProgramError::OutOfGas))
    ));
}

#[test]
fn composed_calls_replay_a_large_removal_with_the_costs_of_the_chain() {
    let chain = chain_parameters();
    let composition = resets_of_a_large_map(&chain);
    let (before, execution) = &composition.executions[0];
    let state_after = |parameters: &LedgerParameters| {
        QueryContext::new(before.clone(), execution.after.address)
            .query(
                &execution.program,
                None,
                &parameters.cost_model.runtime_cost_model,
            )
            .unwrap()
            .context
            .state
    };
    assert!(state_after(&chain) == execution.after.state);
    assert!(state_after(&INITIAL_PARAMETERS) != execution.after.state);

    composition
        .run(composition.assembled(&chain), &chain)
        .unwrap();
    composition.run(composition.agreed(&chain), &chain).unwrap();
}

#[test]
fn composed_calls_without_operations_carry_the_gas_of_the_chain() {
    let chain = chain_parameters();
    let composition = calls_without_operations(&chain);
    let gas = QueryContext::new(composition.initial.clone(), address(1))
        .query::<ResultModeVerify>(&[], None, &chain.cost_model.runtime_cost_model)
        .unwrap()
        .gas_cost;
    for calls in [composition.assembled(&chain), composition.agreed(&chain)] {
        for transcript in calls.iter().flat_map(|(_, transcripts)| transcripts) {
            assert!(transcript.program.is_empty());
            assert_eq!(transcript.gas, gas);
        }
        composition.run(calls, &chain).unwrap();
    }

    let constant = composition.assembled(&INITIAL_PARAMETERS);
    assert!(matches!(
        composition.run(constant, &chain),
        Err(TranscriptRejected::Execution(OnchainProgramError::OutOfGas))
    ));
}
