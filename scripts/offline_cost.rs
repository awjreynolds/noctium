use super::{bytes, observed_transfer};
use anyhow::{Context, ensure};
type Result<T> = std::result::Result<T, Error>;
use base_crypto::{cost_model::CostDuration, hash::HashOutput};
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::{
    ContractCall, INITIAL_PARAMETERS, ProofKind, ProofPreimageVersioned, Transaction,
};
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    circuit_keys::local_parameters,
    construct_state, field_decimal, prepare,
    proof::Error,
    load_circuit,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, EntryPointBuf},
};
use rand::rngs::OsRng;
use serde_json::{Value, json};
use serialize::{Serializable, Tagged, tagged_serialize};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    path::{Path, PathBuf},
    time::Instant,
};
use transient_crypto::{
    commitment::Pedersen,
    curve::Fr,
    hash::transient_hash,
    proofs::{PARAMS_VERIFIER, Zkir},
};

include!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/preview.rs"));

struct Sample {
    name: String,
    circuit: CheckedCircuit,
    initial: ChargedState<Db>,
    execution: Execution,
    opening: u64,
}

fn sample(dir: &Path, name: &str) -> anyhow::Result<Sample> {
    let read = |suffix: &str| fs::read(dir.join(format!("{name}.{suffix}")));
    let plan: Plan = serde_json::from_slice(&read("impact.json")?)?;
    let circuit = load_circuit(read("zkir")?.as_slice())?;
    let registry = ContractAddress(HashOutput(std::array::from_fn(|i| i as u8)));
    let tag = field_decimal(transient_hash(&[17u64, 9, 7].map(Fr::from)));
    let mut address = ContractAddress::default();
    let mut opening = 53;
    let (initial, execution) = if name == "OpenZeppelinPort.ConfidentialToken.transfer" {
        let (_, state, execution) = observed_transfer(dir.to_owned())?;
        (state, execution)
    } else {
        let (args, inputs) = match name {
            "Faucet.reprice" => (json!({}), json!({"seen":"5","next":"8"})),
            "Token.debit" => (
                json!({"owner":"7","supply":"100"}),
                json!({"account":"7","amount":"12"}),
            ),
            "Mine.mint" => (
                json!({"ownerHash":bytes(&Sha256::digest([1u8;32]).into())}),
                json!({"secret":bytes(&[1;32]),"to":bytes(&Sha256::digest([2u8;32]).into()),"amount":"40"}),
            ),
            "PrivateClaim.claim" => {
                let data: Value = serde_json::from_str(include_str!(
                    "../tests/fixtures/private-claim-replay.json"
                ))?;
                let inputs = &data["inputs"];
                (
                    json!({"root":inputs["root"],"campaign":inputs["campaign"]}),
                    inputs.clone(),
                )
            }
            "EscrowVault.release" => {
                address = ContractAddress(HashOutput([0xbb; 32]));
                (
                    json!({"registry":bytes(&registry.0.0),"locked":"42"}),
                    json!({"opening":"11","beneficiary":"7","tag":tag}),
                )
            }
            "EligibilityRegistry.authorize" => {
                address = registry;
                opening = 11;
                (
                    json!({"eligibleBeneficiary":"7","eligibilityTag":tag}),
                    json!({"beneficiary":"7","tag":tag,"credential":"9"}),
                )
            }
            _ => anyhow::bail!("unknown benchmark operation {name}"),
        };
        let mut initial = construct_state(&plan, &serde_json::from_value(args)?)?;
        let inputs = serde_json::from_value(inputs)?;
        let run =
            |state: &ChargedState<Db>| prepare(&plan, &inputs, state, &INITIAL_PARAMETERS, address);
        if name == "Mine.mint" {
            let first = run(&initial)?;
            noctium_runtime::check(&first, &circuit)?;
            initial = first.after.state;
        }
        let execution = run(&initial)?;
        (initial, execution)
    };
    Ok(Sample {
        name: name.into(),
        circuit,
        initial,
        execution,
        opening,
    })
}

fn size(value: &(impl Serializable + Tagged)) -> anyhow::Result<usize> {
    let mut data = Vec::new();
    tagged_serialize(value, &mut data)?;
    Ok(data.len())
}

#[test]
fn measure() -> anyhow::Result<()> {
    let dir = PathBuf::from(env::var("NOCTIUM_COST_DIR")?);
    let samples = env::var("NOCTIUM_COST_ENTRIES")?
        .split(',')
        .map(|name| sample(&dir, name))
        .collect::<anyhow::Result<Vec<_>>>()?;
    let calls = samples
        .iter()
        .map(|s| CheckedNativeCall {
            execution: &s.execution,
            circuit: &s.circuit,
            initial_context: QueryContext::new(s.initial.clone(), s.execution.after.address),
            entry_point: EntryPointBuf(s.name.rsplit('.').next().unwrap().as_bytes().to_vec()),
            communication_commitment_rand: Fr::from(s.opening),
        })
        .collect::<Vec<_>>();
    let intent = assemble_checked_calls(&calls, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)?;
    let native = intent.calls().collect::<Vec<_>>();
    assert_eq!(native.len(), samples.len());
    if native.len() == 2 {
        assert!(native[0].calls(native[1]));
    }
    let parameters = local_parameters()?;
    let mut metrics = Vec::new();
    for (s, call) in samples.iter().zip(native) {
        let circuit = &s.circuit;
        let ProofPreimageVersioned::V2(raw) = &call.proof else {
            anyhow::bail!("expected V2")
        };
        let mut preimage = (**raw).clone();
        let preview = preview_call_activity(
            call,
            &s.execution.activity_schedule,
            intent.binding_commitment.into(),
            &INITIAL_PARAMETERS.cost_model.runtime_cost_model,
        )?;
        let mut expected = preview.statement;
        ensure!(
            expected[1] == preview.call.communication_commitment,
            "unexpected call commitment"
        );
        preimage.binding_input = expected[0];
        let start = Instant::now();
        let (pk, vk) = block_on(circuit.keygen(&parameters))?;
        let key_ns = start.elapsed().as_nanos();
        let pk_bytes = size(&pk)?;
        let start = Instant::now();
        let (proof, statement, activity) =
            block_on(circuit.prove(OsRng, &parameters, pk, &preimage))?;
        let proof_ns = start.elapsed().as_nanos();
        ensure!(statement == expected, "{} statement mismatch", s.name);
        assert_eq!(activity, s.execution.activity_schedule);
        vk.verify(&PARAMS_VERIFIER, &proof, expected.iter().copied())?;
        expected[1] = expected[1] + Fr::from(1u64);
        match vk.verify(&PARAMS_VERIFIER, &proof, expected.into_iter()) {
            Ok(()) => anyhow::bail!("changed commitment accepted"),
            Err(error) if error.to_string() == "Invalid outer proof" => (),
            Err(error) => return Err(error).context("unexpected changed commitment refusal"),
        }
        metrics.push(json!({
            "name":s.name, "rows":circuit.model().rows(), "k":circuit.k(),
            "proof":size(&proof)?, "pk":pk_bytes, "vk":size(&vk)?, "state":size(&s.execution.after.state)?,
            "key_ns":key_ns, "proof_ns":proof_ns
        }));
    }
    let tx = Transaction::from_intents("offline", [(1, intent)].into_iter().collect());
    let fee = tx.fees(&INITIAL_PARAMETERS, true)?;
    println!("COST {}", json!({"entries":metrics,"specks":fee}));
    Ok(())
}
