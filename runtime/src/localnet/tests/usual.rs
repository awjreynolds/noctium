use super::*;
use crate::{
    CheckedCircuit, Plan,
    assembly::{CheckedNativeCall, NativeIntent, assemble_checked_calls},
    chain_view::encode,
    client::{CallOrigin, PublicTransactionReference},
    funding::{CONTRACT_SEGMENT, FeePolicy, SealedTransaction, UnsealedTransaction},
    proof::TrustedParameters,
};
use anyhow::{Context, Result, ensure};
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom};
use futures::executor::block_on;
use ledger::structure::{ContractAction, ContractDeploy, LedgerParameters};
use onchain_runtime::{
    context::QueryContext,
    ops::{LogEventType, VersionedLogItem},
    state::{ContractOperation, ContractState, EntryPointBuf, StateValue},
};
use rand::{SeedableRng, rngs::StdRng};
use std::{env, fs, path::PathBuf, time::Instant};
use transient_crypto::{
    curve::Fr,
    fab::AlignedValueExt,
    proofs::{KeyLocation, ProvingKeyMaterial, Resolver, VerifierKey, Zkir},
};

mod client;
mod live;
mod verify;

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Step {
    id: String,
    lane: String,
    contract: String,
    entry: String,
    inputs: BTreeMap<String, Json>,
    state: BTreeMap<String, Json>,
}

struct Relation {
    plan: Plan,
    circuit: CheckedCircuit,
    parameters: TrustedParameters,
    verifier: VerifierKey,
    material: ProvingKeyMaterial,
}

impl Resolver for Relation {
    async fn resolve_key(&self, key: KeyLocation) -> std::io::Result<Option<ProvingKeyMaterial>> {
        Ok(key
            .0
            .ends_with(&format!(":{}", self.plan.entrypoint))
            .then(|| self.material.clone()))
    }
}

type Relations = BTreeMap<String, BTreeMap<String, Relation>>;

fn root() -> Result<PathBuf> {
    Ok(env::var("NOCTIUM_USUAL_ROOT")?.into())
}

fn steps(deadline: u64) -> Result<Vec<Step>> {
    let text = fs::read_to_string(root()?.join("plan.json"))?;
    Ok(serde_json::from_str(
        &text.replace("\"D\"", &format!("\"{deadline}\"")),
    )?)
}

async fn relations(cache: &ProofCache) -> Result<Relations> {
    let mut all = Relations::new();
    for step in steps(1_900_000_000)? {
        let entries = all.entry(step.contract.clone()).or_default();
        if step.entry.is_empty() || entries.contains_key(&step.entry) {
            continue;
        }
        let stem = format!("{}.{}", step.contract, step.entry);
        let folder = root()?.join(&step.contract);
        let record = crate::CompilerRecord::from_metadata(
            &fs::read(folder.join("noctium.json"))?,
            &step.contract,
            &step.entry,
        )?;
        let (plan, circuit) = record.load(
            &fs::read(folder.join(format!("{stem}.impact.json")))?,
            &fs::read(folder.join(format!("{stem}.zkir")))?,
        )?;
        ensure!(plan.entrypoint == step.entry, "wrong operation {stem}");
        let parameters = cache.parameters(circuit.k().max(9)).await?;
        let (prover, verifier) = circuit.keygen(&parameters).await?;
        let material = ProvingKeyMaterial {
            prover_key: encode(&prover)?,
            verifier_key: encode(&verifier)?,
            ir_source: encode(circuit.as_ir())?,
        };
        entries.insert(
            step.entry,
            Relation {
                plan,
                circuit,
                parameters,
                verifier,
                material,
            },
        );
    }
    Ok(all)
}

fn materials(all: &Relations) -> Result<Json> {
    let mut pins = BTreeMap::new();
    for (contract, entries) in all {
        for (entry, relation) in entries {
            let stem = format!("{contract}.{entry}");
            let folder = root()?.join(contract);
            let digest = |data: &[u8]| hex::encode(sha2::Sha256::digest(data));
            let plan = fs::read(folder.join(format!("{stem}.impact.json")))?;
            let circuit = fs::read(folder.join(format!("{stem}.zkir")))?;
            pins.insert(
                stem,
                json!({
                    "plan": digest(&plan), "circuit":digest(&circuit),
                    "verifier":digest(&relation.material.verifier_key),
                    "srs":relation.parameters.sha256(), "k":relation.parameters.k()
                }),
            );
        }
    }
    Ok(serde_json::to_value(pins)?)
}

fn deploy(all: &Relations, step: &Step) -> Result<ContractDeploy<Db>> {
    let entries = &all[&step.contract];
    let first = &entries.values().next().context("empty contract")?.plan;
    let mut state = ContractState {
        data: crate::constructor::deployment_state(first, &step.inputs)?,
        ..Default::default()
    };
    for (name, relation) in entries {
        state.operations = state.operations.insert(
            EntryPointBuf(name.as_bytes().to_vec()),
            ContractOperation::new(Some(relation.verifier.clone()), None),
        );
    }
    verify::state(first, step, &state)?;
    Ok(ContractDeploy::new(&mut StdRng::from_entropy(), state))
}

fn host_result(plan: &Plan, execution: &crate::Execution, commitment: Fr) -> Result<Json> {
    let output = execution.call_output()?;
    let input = execution.call_input()?;
    let balance = plan.entrypoint == "balanceOf";
    let mut words = Vec::new();
    input.value_only_field_repr(&mut words);
    ensure!(
        words == execution.preimage.inputs,
        "host and proof inputs differ"
    );
    let mut result = Vec::new();
    output.value_only_field_repr(&mut result);
    if balance {
        let [declared] = plan.returns.as_slice() else {
            anyhow::bail!("missing balance type")
        };
        let [(name, value)] = execution.returns() else {
            anyhow::bail!("missing balance")
        };
        ensure!(
            declared.ty == "UIntRange<4294967296>"
                && name == "balance"
                && value.scalar_type() == crate::ScalarType::parse(&declared.ty)?
                && value.public_json() == "619",
            "expected UInt32 balance"
        );
        ensure!(
            output == crate::field_value(Fr::from(619u64)) && result == [Fr::from(619u64)],
            "wrong balance alignment, atoms or words"
        );
    } else {
        ensure!(
            plan.returns.is_empty()
                && execution.returns().is_empty()
                && output == AlignedValue::concat(std::iter::empty::<&AlignedValue>())
                && result.is_empty(),
            "expected unit"
        );
    }
    Ok(json!({
        "type": if balance { "UInt32" } else { "unit" },
        "alignment": if balance { vec!["Field"] } else { vec![] },
        "atoms": output.value.0.iter().map(|a| hex::encode(&a.0)).collect::<Vec<_>>(),
        "inputWords": words.into_iter().map(crate::field_decimal).collect::<Vec<_>>(),
        "outputWords": result.into_iter().map(crate::field_decimal).collect::<Vec<_>>(),
        "commitment": crate::field_decimal(commitment)
    }))
}

struct Prepared {
    intent: NativeIntent,
    host: Json,
    after: ContractState<Db>,
    event: Json,
}

fn prepare(
    all: &Relations,
    step: &Step,
    before: Option<&(ContractAddress, ContractState<Db>)>,
    parameters: &LedgerParameters,
    block: &BlockContext,
) -> Result<Prepared> {
    let mut rng = StdRng::from_entropy();
    let ttl = block.tblock.to_secs() + 3600;
    if step.entry.is_empty() {
        let deployment = deploy(all, step)?;
        return Ok(Prepared {
            after: deployment.initial_state.clone(),
            intent: NativeIntent::empty(&mut rng, Timestamp::from_secs(ttl)).add_deploy(deployment),
            host: Json::Null,
            event: Json::Null,
        });
    }
    let (address, state) = before.context("missing deployment")?;
    let relation = &all[&step.contract][&step.entry];
    let mut context = QueryContext::new(state.data.clone(), *address);
    context.call_context.tblock = block.tblock;
    context.call_context.tblock_err = block.tblock_err;
    context.call_context.last_block_time = block.last_block_time;
    context.call_context.parent_block_hash = block.parent_block_hash;
    let execution =
        crate::prepare_with_context(&relation.plan, &step.inputs, context.clone(), parameters)?;
    let local_logs = execution
        .logs
        .iter()
        .map(|item| FinalizedContractLog {
            address: *address,
            entry_point: EntryPointBuf(step.entry.as_bytes().to_vec()),
            item: item.clone(),
        })
        .collect::<Vec<_>>();
    let event = verify::event(step, &hex::encode(address.0.0), &local_logs)?;
    let checked = CheckedNativeCall {
        execution: &execution,
        circuit: &relation.circuit,
        initial_context: context,
        entry_point: EntryPointBuf(step.entry.as_bytes().to_vec()),
        communication_commitment_rand: Fr::from_le_bytes(
            &sha2::Sha256::digest(step.id.as_bytes())[..31],
        )
        .context("synthetic opening")?,
    };
    let intent = assemble_checked_calls(&[checked], parameters, ttl, &mut rng)?;
    let call = intent.calls().next().context("no native call")?;
    let host = host_result(&relation.plan, &execution, call.communication_commitment)?;
    let mut after = state.clone();
    after.data = execution.after.state;
    if step.id != "R.delay" {
        verify::state(&relation.plan, step, &after)?;
    }
    Ok(Prepared {
        intent,
        host,
        event,
        after,
    })
}

async fn prove(
    prepared: &Prepared,
    relation: &Relation,
    parameters: &LedgerParameters,
) -> Result<crate::proof::ProvedNativeIntent> {
    let prover = zswap::prove::zkir_v4::ZkirV4ProvingProvider {
        rng: StdRng::from_entropy(),
        resolver: relation,
        params: &relation.parameters,
    };
    let (_, proved) = prepared
        .intent
        .prove(
            CONTRACT_SEGMENT,
            prover,
            &parameters.cost_model.runtime_cost_model,
        )
        .await?;
    Ok(proved)
}

fn relation<'a>(all: &'a Relations, step: &Step) -> &'a Relation {
    let entries = &all[&step.contract];
    entries
        .get(&step.entry)
        .unwrap_or_else(|| entries.values().next().unwrap())
}

fn cache() -> Result<ProofCache> {
    Ok(ProofCache::new(
        env::var("MIDNIGHT_PP")?.into(),
        "https://srs.midnight.network/".parse()?,
    )?)
}

#[test]
#[ignore = "requires fresh usual contracts and pinned proving parameters"]
fn check_calls() -> Result<()> {
    block_on(async {
        let all = relations(&cache()?).await?;
        let mut states = BTreeMap::new();
        let mut rows: Vec<Json> = Vec::new();
        let deadline = 1_900_000_000;
        let parameters: &LedgerParameters = &native_decode(include_bytes!(
            "../../../tests/fixtures/ledger-parameters/development.params"
        ))?;
        let mut differences = Vec::new();
        let mut block = BlockContext {
            tblock: Timestamp::from_secs(deadline - 100),
            tblock_err: crate::client::BLOCK_TIME_ERROR,
            last_block_time: Timestamp::from_secs(deadline - 106),
            parent_block_hash: HashOutput([1; 32]),
        };
        for mut step in steps(deadline)? {
            if step.id == "R.replay" {
                continue;
            }
            println!("checking {}", step.id);
            let prior = states.get(&step.lane);
            let operation = relation(&all, &step);
            let client = client::Client::start(&mut step, operation, prior, false)?;
            let prepared = prepare(&all, &step, prior, parameters, &block)?;
            let proved = prove(&prepared, operation, parameters).await?;
            let address = match proved.actions.get(0).context("missing action")? {
                ContractAction::Deploy(deploy) => deploy.address(),
                ContractAction::Call(call) => {
                    let row = json!({
                        "proof": {"time": block.tblock.to_secs()},
                        "parameters": hex::encode(encode(parameters)?),
                        "host": prepared.host,
                        "event": prepared.event
                    });
                    let decoded = native_decode(&encode(&**call)?)?;
                    if let Err(error) =
                        verify::rebuild(&all, &step, &row, deadline, prior, Some(&decoded))
                    {
                        differences.push(format!("{}: {error:#}", step.id));
                    }
                    call.address
                }
                _ => anyhow::bail!("unexpected action"),
            };
            if step.id == "R.delay" {
                block.tblock = Timestamp::from_secs(deadline);
                verify::time_read(
                    proved.calls().next().context("release")?,
                    &states[&step.lane].1,
                    parameters,
                    deadline,
                )?;
            } else {
                states.insert(
                    step.lane.clone(),
                    (address, native_decode(&encode(&prepared.after)?)?),
                );
            }
            let state = &states[&step.lane].1;
            let mut row = json!({"id":step.id,"host":prepared.host,"event":prepared.event,
                "address":hex::encode(address.0.0),
                "state":crate::ledger_fields(&operation.plan, &state.data)?});
            if let Some(client) = client {
                let bytes = encode(state)?;
                row["stateSha256"] = json!(hex::encode(sha2::Sha256::digest(&bytes)));
                row["client"] = client.finish(
                    &json!({
                        "contractAddress":row["address"],"contractState":bytes
                    }),
                    &step,
                    operation,
                    &states[&step.lane],
                    parameters,
                )?;
            }
            rows.push(row);
        }
        ensure!(differences.is_empty(), "{}", differences.join("\n"));
        fs::write(root()?.join("calls.json"), serde_json::to_vec(&rows)?)?;
        Ok(())
    })
}
