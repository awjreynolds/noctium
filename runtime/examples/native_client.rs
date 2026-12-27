//! Explicit development-host example. No wallet seed or endpoint belongs to the SDK core.
use anyhow::{Result, anyhow, ensure};
use coin_structure::coin::TokenType;
use futures::{executor::block_on, future::pending};
use noctium_runtime::{
    Db, Plan,
    artifacts::{self, Role},
    client::{
        BoundTransaction, ChainAdapter, HostFailure, NetworkPolicy, Observation, ObservedReceipt,
        Snapshot, Submission, SubmissionAttempt, TransactionSource,
    },
    funding::FeePolicy,
    host,
    lifecycle::Phase,
    localnet::{
        DEVELOPMENT_GENESIS, DevelopmentFunding, ExplicitSeal, Node, ProofCache,
        journal::DirectoryJournal,
    },
    proof::{CurrentStateContext, LocalProver, PreparedProof, WitnessContractTarget},
    zkir::IrSource,
};
use onchain_runtime::state::ContractState;
use rand::{
    RngCore, SeedableRng,
    rngs::{OsRng, StdRng},
};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use serialize::tagged_deserialize;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    io::Read,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
use transient_crypto::proofs::Zkir;
use zeroize::Zeroizing;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Configuration {
    endpoint: String,
    policy: NetworkPolicy,
    bundle: PathBuf,
    manifest_sha256: String,
    private_config: PathBuf,
    parameter_cache: PathBuf,
    parameter_source: String,
    journal_directory: PathBuf,
    seed: Seed,
    approve: bool,
    wait_seconds: u64,
    resume_attempt: Option<String>,
    #[serde(default)]
    sequence: bool,
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "camelCase", deny_unknown_fields)]
enum Seed {
    PublicDevelopmentGenesis,
    File { path: PathBuf },
}
/// Name each token balance of a finalized contract by its kind and color.
fn balances(mut state: &[u8]) -> Result<BTreeMap<String, String>> {
    let state: ContractState<Db> = tagged_deserialize(&mut state)?;
    let mut named = BTreeMap::new();
    for entry in state.balance.iter() {
        let token = match *entry.0 {
            TokenType::Unshielded(color) => format!("unshielded:{}", hex::encode(color.0.0)),
            TokenType::Shielded(color) => format!("shielded:{}", hex::encode(color.0.0)),
            TokenType::Dust => "dust".into(),
        };
        named.insert(token, entry.1.to_string());
    }
    Ok(named)
}
fn read(path: &Path, limit: usize) -> Result<Zeroizing<Vec<u8>>> {
    let mut bytes = Zeroizing::new(Vec::new());
    std::fs::File::open(path)?
        .take(limit as u64 + 1)
        .read_to_end(&mut bytes)?;
    ensure!(bytes.len() <= limit, "host file exceeds configured bound");
    Ok(bytes)
}
fn fresh_runtime(
    attempt: &str,
    address: &str,
    entrypoint: &str,
    namespace: &str,
    base: &str,
) -> Result<host::Runtime> {
    let context = serde_json::from_value(
        json!({"protocolVersion":1,"namespace":namespace,"baseRevision":base,"attemptId":attempt,"capabilities":[{"id":"store","namespace":namespace,"keyPrefix":"claims/","operations":[host::STAGE,host::CAS]}],"operations":[],"providers":[],"commitCapability":"store"}),
    )?;
    let mut runtime =
        host::Runtime::new(context, &BTreeMap::new(), address.into(), entrypoint.into())?;
    runtime.stage(host::Stage {
        abi_version: 1,
        operation: host::STAGE.into(),
        capability: "store".into(),
        key: "claims/accepted".into(),
        ty: "Bool".into(),
        value: json!(true),
    })?;
    runtime.execution_finished(true)?;
    Ok(runtime)
}
fn recovered_runtime(attempt: &SubmissionAttempt) -> Result<host::Runtime> {
    let journal: Json = serde_json::from_slice(attempt.record().journal_bytes())?;
    let runtime = fresh_runtime(
        &attempt.record().identity().attempt_id,
        attempt.transaction().contract_address(),
        journal["entrypoint"]
            .as_str()
            .ok_or_else(|| anyhow!("invalid trusted journal"))?,
        journal["namespace"]
            .as_str()
            .ok_or_else(|| anyhow!("invalid trusted journal"))?,
        &attempt.record().identity().base_revision,
    )?;
    Ok(runtime)
}
type Fields = BTreeMap<String, Json>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Step {
    inputs: Fields,
    refused: bool,
    before: Fields,
    after: Fields,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sequence {
    state: Fields,
    calls: Vec<Step>,
}

struct SubmissionNode<'a> {
    node: &'a Node,
    lose_reply: bool,
}

impl ChainAdapter for SubmissionNode<'_> {
    async fn snapshot(&self) -> Result<Snapshot, HostFailure> {
        self.node.snapshot().await
    }

    async fn submit(&self, tx: &BoundTransaction) -> Result<Submission, HostFailure> {
        println!("{}", json!({"submitted":tx.transaction_id()}));
        let reply = self.node.submit(tx).await?;
        if self.lose_reply {
            Err(HostFailure)
        } else {
            Ok(reply)
        }
    }

    async fn observe(&self, tx: &BoundTransaction) -> Result<Observation, HostFailure> {
        self.node.observe(tx).await
    }
}

async fn finish(
    mut attempt: SubmissionAttempt,
    mut runtime: host::Runtime,
    node: &Node,
    store: &DirectoryJournal,
    wait: Duration,
    target: Option<&WitnessContractTarget>,
    lose_reply: bool,
) -> Result<Option<CurrentStateContext>> {
    println!(
        "{}",
        json!({"attemptId":attempt.record().identity().attempt_id,"transactionId":attempt.transaction().transaction_id(),"contractAddress":attempt.transaction().contract_address(),"phase":format!("{:?}",attempt.phase()?)})
    );
    if attempt.phase()? == Phase::Prepared {
        let transport = SubmissionNode { node, lose_reply };
        let result = attempt.submit_once(&mut runtime, &transport, store).await?;
        if lose_reply {
            let id = attempt.record().identity().attempt_id.clone();
            let transaction = attempt.transaction().transaction_id().to_owned();
            ensure!(
                matches!(result, Submission::Uncertain),
                "expected lost submission reply"
            );
            drop(attempt);
            drop(runtime);
            attempt = SubmissionAttempt::recover(store, &id).await?;
            ensure!(
                attempt.phase()? == Phase::Uncertain
                    && attempt.transaction().transaction_id() == transaction,
                "recovery mismatch"
            );
            runtime = recovered_runtime(&attempt)?;
            attempt.restore_runtime(&mut runtime)?;
            println!("{}", json!({"recovered":transaction,"attemptId":id}));
        }
    }
    let deadline = Instant::now() + wait;
    let receipt = loop {
        if let Some(receipt) = attempt.observe_once(&mut runtime, node, store).await? {
            match receipt {
                ObservedReceipt::Full(receipt) => break receipt,
                ObservedReceipt::Partial(partial) => {
                    let receipt = partial.receipt;
                    println!(
                        "{}",
                        json!({
                            "attemptId": attempt.record().identity().attempt_id,
                            "transactionId": receipt.transaction_id,
                            "contractAddress": receipt.contract_address,
                            "phase": "PartiallyAccepted",
                            "blockHash": receipt.block_hash,
                            "height": receipt.height,
                            "segments": partial.segments,
                            "entrypointHex": hex::encode(partial.entrypoint),
                            "stateSha256": hex::encode(Sha256::digest(&receipt.contract_state)),
                            "privateCommitted": false
                        })
                    );
                    return Err(anyhow!("partial acceptance"));
                }
            }
        }
        if Instant::now() >= deadline {
            let _ = attempt.deadline(&mut runtime, store).await;
            return Err(anyhow!(
                "submission outcome unresolved, resume the same durable attempt"
            ));
        }
        std::thread::sleep(Duration::from_millis(500));
    };
    let cas = attempt.commit_private(&mut runtime, store, 1).await?;
    println!(
        "{}",
        json!({
            "attemptId": attempt.record().identity().attempt_id,
            "transactionId": receipt.transaction_id,
            "contractAddress": receipt.contract_address,
            "event": format!("{:?}", receipt.event),
            "blockHash": receipt.block_hash,
            "height": receipt.height,
            "stateBytes": receipt.contract_state.len(),
            "stateSha256": hex::encode(Sha256::digest(&receipt.contract_state)),
            "balances": balances(&receipt.contract_state)?,
            "privateCommitted": cas.committed,
            "privateRevision": cas.revision,
        })
    );
    target
        .map(|target| attempt.committed_contract_state(target, &receipt))
        .transpose()
        .map_err(Into::into)
}
async fn run(configuration: Configuration) -> Result<()> {
    ensure!(configuration.approve, "explicit host approval is required");
    ensure!(
        (1..=300).contains(&configuration.wait_seconds),
        "waitSeconds must be between 1 and 300"
    );
    // Authenticate network and negotiated metadata before opening any wallet input.
    let node = Node::connect(
        &configuration.endpoint,
        configuration.policy.clone(),
        Duration::from_secs(30),
        64 * 1024 * 1024,
        100_000,
    )?;
    let store = DirectoryJournal::new(&configuration.journal_directory, Duration::from_secs(2))
        .map_err(|_| anyhow!("trusted journal unavailable"))?;
    if let Some(id) = configuration.resume_attempt {
        let attempt = SubmissionAttempt::recover(&store, &id).await?;
        let mut runtime = recovered_runtime(&attempt)?;
        attempt.restore_runtime(&mut runtime)?;
        return finish(
            attempt,
            runtime,
            &node,
            &store,
            Duration::from_secs(configuration.wait_seconds),
            None,
            false,
        )
        .await
        .map(|_| ());
    }
    let seed = match configuration.seed {
        Seed::PublicDevelopmentGenesis => {
            ensure!(
                configuration.policy.genesis == DEVELOPMENT_GENESIS,
                "public fixture requires the qualified isolated development genesis"
            );
            let mut value = Zeroizing::new(vec![0; 32]);
            value[31] = 1;
            value
        }
        Seed::File { path } => {
            let value = read(&path, 32)?;
            ensure!(
                matches!(value.len(), 16 | 32),
                "seed file must contain 16 or 32 raw bytes"
            );
            value
        }
    };
    node.attach_dust_seed(&seed)?;
    drop(seed);
    let snapshot = node.sync()?;
    let cache = ProofCache::new(
        configuration.parameter_cache,
        reqwest::Url::parse(&configuration.parameter_source)?,
    )?;
    let material = cache.dust().await?;
    let dust_srs = cache.parameters(material.k()).await?;
    let bundle = artifacts::verify(&configuration.bundle, Some(&configuration.manifest_sha256))?;
    let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    let k = IrSource::load(bundle.file(Role::Circuit)?)?.k();
    let call_srs = cache.parameters(k).await?;
    bundle.check_keys(&call_srs)?;
    let private = read(&configuration.private_config, 1_048_576)?;
    let provider = zswap::prove::zkir_v4::ZkirV4ProvingProvider {
        rng: StdRng::from_entropy(),
        resolver: &material,
        params: &dust_srs,
    };
    let ttl = snapshot.block.tblock.to_secs() + 1800;
    let prove_call = async |prepared: &PreparedProof| {
        prepared
            .prove(
                &LocalProver::new(StdRng::from_entropy()),
                &call_srs,
                1_048_576,
                pending(),
            )
            .await
    };
    let submit = async |source: TransactionSource<'_>,
                        target: Option<&WitnessContractTarget>,
                        lose_reply: bool|
           -> Result<Option<CurrentStateContext>> {
        let funding = DevelopmentFunding::new(
            &node,
            &material,
            &dust_srs,
            FeePolicy {
                max_dust: configuration.policy.max_dust,
                margin_blocks: 3,
                max_spends: 8,
            },
            StdRng::from_entropy(),
        );
        let signing = ExplicitSeal::new(
            |_: &noctium_runtime::funding::UnsealedTransaction, p: &NetworkPolicy| {
                *p == configuration.policy
            },
            StdRng::from_entropy(),
        );
        let bound = source
            .bind(configuration.policy.clone(), &node, &funding, &signing)
            .await?;
        let namespace = format!("native-client-{}", &bound.contract_address()[..16]);
        let base = store
            .revision(&namespace)
            .map_err(|_| anyhow!("private revision unavailable"))?;
        let mut entropy = [0; 32];
        OsRng.fill_bytes(&mut entropy);
        let id = hex::encode(entropy);
        let mut runtime = fresh_runtime(
            &id,
            bound.contract_address(),
            &plan.entrypoint,
            &namespace,
            &base,
        )?;
        let attempt = SubmissionAttempt::new(bound, &id, &mut runtime)?;
        finish(
            attempt,
            runtime,
            &node,
            &store,
            Duration::from_secs(configuration.wait_seconds),
            target,
            lose_reply,
        )
        .await
    };
    if !configuration.sequence {
        let prepared = PreparedProof::from_config_in_block(
            &bundle,
            &private,
            &snapshot.state.parameters,
            ttl,
            &snapshot.block,
            &mut OsRng,
        )?;
        let call = prove_call(&prepared).await?;
        let (_, deploy) = prepared
            .deployment_intent()
            .ok_or_else(|| anyhow!("deployment material missing"))?
            .prove(
                noctium_runtime::funding::CONTRACT_SEGMENT,
                provider,
                &snapshot.state.parameters.cost_model.runtime_cost_model,
            )
            .await?;
        submit(TransactionSource::Action(&deploy), None, false).await?;
        submit(TransactionSource::Call(&call), None, false).await?;
        return Ok(());
    }
    let Sequence {
        state,
        calls: steps,
    } = serde_json::from_slice(&private)?;
    ensure!(!steps.is_empty(), "empty localnet sequence");
    let target = WitnessContractTarget::from_state_config(
        artifacts::ContractBundleSet::new(vec![bundle])?,
        &serde_json::to_vec(&json!({"state": state}))?,
        ttl,
        &mut OsRng,
    )?;
    let operation = target.operation(&plan.entrypoint, &call_srs, ttl)?;
    let (_, deploy) = target
        .deployment_intent()?
        .prove(
            noctium_runtime::funding::CONTRACT_SEGMENT,
            provider,
            &snapshot.state.parameters.cost_model.runtime_cost_model,
        )
        .await?;
    let mut current: Option<CurrentStateContext> = None;
    let mut lose_reply = true;
    for (index, step) in std::iter::once(None)
        .chain(steps.iter().map(Some))
        .enumerate()
    {
        let call;
        let source = if let Some(step) = step {
            let snapshot = node.sync()?;
            let state = current
                .as_ref()
                .ok_or_else(|| anyhow!("missing committed state"))?;
            let data = operation.finalized_data(state, &snapshot)?;
            ensure!(
                data.get_ref() == noctium_runtime::replay_state(&plan, &step.before)?.get_ref(),
                "call {index} starting ledger state mismatch"
            );
            let ledger = noctium_runtime::ledger_fields(&plan, data)?;
            let prepared = operation.prepare_call_in_block(
                &mut current,
                &call_srs,
                step.inputs.clone(),
                &snapshot.state.parameters,
                &snapshot.block,
                &mut OsRng,
            );
            if step.refused {
                ensure!(
                    matches!(
                        prepared,
                        Err(noctium_runtime::proof::Error::InvalidPrivateInput)
                    ) && current.is_some()
                        && step.before == step.after,
                    "call {index} expected a local refusal"
                );
                println!("{}", json!({"refused":index,"ledger":ledger}));
                continue;
            }
            call = prove_call(&prepared?).await?;
            TransactionSource::Call(&call)
        } else {
            TransactionSource::Action(&deploy)
        };
        current = submit(source, Some(&target), step.is_some() && lose_reply).await?;
        if step.is_some() {
            lose_reply = false;
        }
        let expected = step.map_or(&steps[0].before, |step| &step.after);
        let snapshot = node.sync()?;
        let state = current
            .as_ref()
            .ok_or_else(|| anyhow!("missing finalized state"))?;
        let data = operation.finalized_data(state, &snapshot)?;
        ensure!(
            data.get_ref() == noctium_runtime::replay_state(&plan, expected)?.get_ref(),
            "step {index} finalized ledger state mismatch"
        );
        println!(
            "{}",
            json!({"step":index,"ledger":noctium_runtime::ledger_fields(&plan, data)?})
        );
    }
    Ok(())
}
fn main() {
    let result = (|| -> Result<()> {
        let mut args = std::env::args_os().skip(1);
        let path = args
            .next()
            .ok_or_else(|| anyhow!("usage: native_client HOST_CONFIG.json"))?;
        ensure!(
            args.next().is_none(),
            "usage: native_client HOST_CONFIG.json"
        );
        let bytes = read(Path::new(&path), 32_768)?;
        let configuration: Configuration =
            serde_json::from_slice(&bytes).map_err(|_| anyhow!("invalid host configuration"))?;
        block_on(run(configuration))
    })();
    if let Err(error) = result {
        eprintln!("native client failed: {error}");
        std::process::exit(1);
    }
}
