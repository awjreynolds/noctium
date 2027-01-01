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
    load_circuit,
    localnet::{
        DEVELOPMENT_GENESIS, DevelopmentFunding, ExplicitSeal, Node, ProofCache,
        journal::DirectoryJournal,
    },
    proof::{CurrentStateContext, LocalProver, PreparedProof, WitnessContractTarget},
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
    #[serde(default)]
    additional_bundles: Vec<BundlePath>,
    audit: Option<Json>,
    #[serde(default)]
    races: Vec<race::Rival>,
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct BundlePath {
    bundle: PathBuf,
    manifest_sha256: String,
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
    read_bounded(std::fs::File::open(path)?, limit)
}
fn read_bounded(input: impl Read, limit: usize) -> Result<Zeroizing<Vec<u8>>> {
    let mut bytes = Zeroizing::new(Vec::new());
    input.take(limit as u64 + 1).read_to_end(&mut bytes)?;
    ensure!(bytes.len() <= limit, "host file exceeds configured bound");
    Ok(bytes)
}
fn fresh_runtime(
    attempt: &str,
    address: &str,
    entrypoint: &str,
    namespace: &str,
    base: &str,
    writes: &Json,
) -> Result<host::Runtime> {
    let prefix = if writes.get("claims/accepted").is_some() {
        "claims/"
    } else {
        "noctium/"
    };
    let context = serde_json::from_value(
        json!({"protocolVersion":1,"namespace":namespace,"baseRevision":base,"attemptId":attempt,"capabilities":[{"id":"store","namespace":namespace,"keyPrefix":prefix,"operations":[host::STAGE,host::CAS]}],"operations":[],"providers":[],"commitCapability":"store"}),
    )?;
    let mut runtime =
        host::Runtime::new(context, &BTreeMap::new(), address.into(), entrypoint.into())?;
    for (key, write) in writes
        .as_object()
        .ok_or_else(|| anyhow!("invalid writes"))?
    {
        runtime.stage(host::Stage {
            abi_version: 1,
            operation: host::STAGE.into(),
            capability: "store".into(),
            key: key.clone(),
            ty: write["type"]
                .as_str()
                .ok_or_else(|| anyhow!("private type"))?
                .into(),
            value: write["value"].clone(),
        })?;
    }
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
        &journal["writes"],
    )?;
    Ok(runtime)
}
#[path = "native_client/either_key.rs"]
mod either_key;
#[path = "../src/bin/noctium-replay/hosted.rs"]
mod hosted;
#[path = "native_client/project.rs"]
mod project;
#[path = "native_client/race.rs"]
mod race;
type Fields = BTreeMap<String, Json>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Call {
    operation: String,
    #[serde(default, rename = "walletId")]
    wallet_id: usize,
    wallet: Fields,
    #[serde(rename = "walletAfter")]
    wallet_after: Fields,
    #[serde(default, rename = "walletCalls")]
    wallet_calls: Vec<Json>,
    #[serde(rename = "walletRule")]
    wallet_rule: Option<String>,
    inputs: Fields,
    refused: bool,
    before: Fields,
    after: Fields,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sequence {
    state: Fields,
    calls: Vec<Call>,
}

fn wallet_key(id: usize, key: &str) -> String {
    format!("noctium/{id}/{}", hex::encode(Sha256::digest(key)))
}

fn initial_wallets(steps: &[Call]) -> Result<BTreeMap<usize, &Fields>> {
    let mut wallets = BTreeMap::new();
    let mut latest = BTreeMap::new();
    for step in steps {
        let id = step.wallet_id;
        wallets.entry(id).or_insert(&step.wallet);
        ensure!(
            latest
                .insert(id, &step.wallet_after)
                .is_none_or(|prior| prior == &step.wallet)
                && (!step.refused || step.wallet == step.wallet_after),
            "private sequence mismatch"
        );
    }
    Ok(wallets)
}

fn initial_writes(
    wallets: &BTreeMap<usize, &Fields>,
    types: &BTreeMap<String, String>,
) -> Result<Json> {
    let mut writes = json!({});
    for (&id, &wallet) in wallets {
        for (key, value) in wallet {
            let ty = types
                .get(key)
                .ok_or_else(|| anyhow!("unknown private field {key}"))?;
            writes[wallet_key(id, key)] = json!({"type":ty,"value":value});
        }
    }
    Ok(writes)
}

fn caller_writes(step: &Call, writes: Json) -> Result<Json> {
    let mut scoped = json!({});
    for (key, write) in writes
        .as_object()
        .ok_or_else(|| anyhow!("invalid writes"))?
    {
        scoped[wallet_key(step.wallet_id, key)] = write.clone();
    }
    Ok(scoped)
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
        if let Some(receipt) = node
            .observe_attempt_once(&mut attempt, &mut runtime, store)
            .await?
        {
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
fn register_private_types(control: &Json, types: &mut BTreeMap<String, String>) -> Result<()> {
    let mut insert = |key: &Json, ty: &Json| -> Result<()> {
        let key = key.as_str().ok_or_else(|| anyhow!("private key"))?;
        let ty = ty.as_str().ok_or_else(|| anyhow!("private type"))?;
        ensure!(
            types
                .insert(key.to_owned(), ty.to_owned())
                .is_none_or(|old| old == ty),
            "conflicting private types for {key}"
        );
        Ok(())
    };
    for witness in control["witnesses"]
        .as_array()
        .ok_or_else(|| anyhow!("missing witnesses"))?
    {
        if witness["operation"] == host::READ {
            insert(&witness["privateKey"], &witness["resultType"])?;
        }
    }
    for function in control["functions"]
        .as_array()
        .ok_or_else(|| anyhow!("missing functions"))?
    {
        for statement in function["body"]
            .as_array()
            .ok_or_else(|| anyhow!("missing body"))?
        {
            if statement["tag"] == "stage" {
                insert(&statement["key"], &statement["type"])?;
            }
        }
    }
    Ok(())
}

#[cfg(target_os = "macos")]
fn resident_bytes() -> Result<u64> {
    let mut info = std::mem::MaybeUninit::<libc::proc_taskinfo>::uninit();
    let size = std::mem::size_of::<libc::proc_taskinfo>() as i32;
    let read = unsafe {
        libc::proc_pidinfo(
            std::process::id() as i32,
            libc::PROC_PIDTASKINFO,
            0,
            info.as_mut_ptr().cast(),
            size,
        )
    };
    ensure!(read == size, "memory measurement failed");
    Ok(unsafe { info.assume_init() }.pti_resident_size)
}

#[cfg(target_os = "linux")]
fn resident_bytes() -> Result<u64> {
    let status = std::fs::read_to_string("/proc/self/status")?;
    let kb = status
        .lines()
        .find_map(|line| line.strip_prefix("VmRSS:"))
        .and_then(|line| line.split_whitespace().next())
        .ok_or_else(|| anyhow!("missing VmRSS"))?;
    Ok(kb.parse::<u64>()? * 1024)
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn resident_bytes() -> Result<u64> {
    Err(anyhow!(
        "localnet memory measurement requires macOS or Linux"
    ))
}

struct ProofMemory {
    stop: std::sync::mpsc::Sender<()>,
    sampler: std::thread::JoinHandle<Result<u64>>,
}

impl ProofMemory {
    fn start() -> Result<Self> {
        let mut peak = resident_bytes()?;
        let (stop, receiver) = std::sync::mpsc::channel();
        let sampler = std::thread::spawn(move || {
            while let Err(std::sync::mpsc::RecvTimeoutError::Timeout) =
                receiver.recv_timeout(Duration::from_millis(5))
            {
                peak = peak.max(resident_bytes()?);
            }
            Ok(peak.max(resident_bytes()?))
        });
        Ok(Self { stop, sampler })
    }

    fn finish(self) -> Result<u64> {
        drop(self.stop);
        self.sampler
            .join()
            .map_err(|_| anyhow!("memory sampler stopped"))?
    }
}

struct Measurement {
    index: usize,
    elapsed: u128,
    rows: usize,
    k: u8,
    memory: u64,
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
    let seed = match &configuration.seed {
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
            let value = read(path, 32)?;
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
        configuration.parameter_cache.clone(),
        reqwest::Url::parse(&configuration.parameter_source)?,
    )?;
    let material = cache.dust().await?;
    let dust_srs = cache.parameters(material.k()).await?;
    let bundle = artifacts::verify(&configuration.bundle, Some(&configuration.manifest_sha256))?;

    let audit = configuration
        .audit
        .as_ref()
        .map(|expected| either_key::Audit::new(expected, &bundle))
        .transpose()?;
    let private = if configuration.sequence && configuration.private_config == Path::new("-") {
        read_bounded(std::io::stdin().lock(), 1_048_576)?
    } else {
        read(&configuration.private_config, 1_048_576)?
    };
    let provider = zswap::prove::zkir_v4::ZkirV4ProvingProvider {
        rng: StdRng::from_entropy(),
        resolver: &material,
        params: &dust_srs,
    };
    let ttl = snapshot.block.tblock.to_secs() + 1800;
    let prove_call =
        async |prepared: &PreparedProof, call_srs: &noctium_runtime::proof::TrustedParameters| {
            prepared
                .prove(
                    &LocalProver::new(StdRng::from_entropy()),
                    call_srs,
                    1_048_576,
                    pending(),
                )
                .await
        };
    let submit = async |source: TransactionSource<'_>,
                        target: Option<&WitnessContractTarget>,
                        lose_reply: bool,
                        entrypoint: &str,
                        writes: &Json,
                        measurement: Option<Measurement>,
                        landed: Option<either_key::Landed>|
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
        if let Some(Measurement {
            index,
            elapsed,
            rows,
            k,
            memory,
        }) = measurement
        {
            println!(
                "{}",
                json!({"call":index,"operation":entrypoint,"provingMs":elapsed,"rows":rows,"k":k,
                "fee":bound.dust_paid()?.to_string(),"memoryBytes":memory})
            );
        }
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
            entrypoint,
            &namespace,
            &base,
            writes,
        )?;
        let observed = audit.as_ref().map(|_| bound.clone());
        let attempt = SubmissionAttempt::new(bound, &id, &mut runtime)?;
        let current = finish(
            attempt,
            runtime,
            &node,
            &store,
            Duration::from_secs(configuration.wait_seconds),
            target,
            lose_reply,
        )
        .await?;
        if let (Some(check), Some(transaction)) = (&audit, observed) {
            check.observe(&node, &transaction, landed.as_ref())?;
        }
        Ok(current)
    };
    if !configuration.sequence {
        let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        let k = load_circuit(bundle.file(Role::Circuit)?)?.k();
        let call_srs = cache.parameters(k).await?;
        bundle.check_keys(&call_srs)?;
        let prepared = PreparedProof::from_config_in_block(
            &bundle,
            &private,
            &snapshot.state.parameters,
            ttl,
            &snapshot.block,
            &mut OsRng,
        )?;
        let call = prove_call(&prepared, &call_srs).await?;
        let (_, deploy) = prepared
            .deployment_intent()
            .ok_or_else(|| anyhow!("deployment material missing"))?
            .prove(
                noctium_runtime::funding::CONTRACT_SEGMENT,
                provider,
                &snapshot.state.parameters.cost_model.runtime_cost_model,
            )
            .await?;
        let accepted = json!({"claims/accepted":{"type":"Bool","value":true}});
        submit(
            TransactionSource::Action(&deploy),
            None,
            false,
            &plan.entrypoint,
            &accepted,
            None,
            None,
        )
        .await?;
        submit(
            TransactionSource::Call(&call),
            None,
            false,
            &plan.entrypoint,
            &accepted,
            None,
            None,
        )
        .await?;
        return Ok(());
    }
    let Sequence {
        state,
        calls: steps,
    } = serde_json::from_slice(&private)?;
    ensure!(!steps.is_empty(), "empty localnet sequence");
    let mut bundles = vec![bundle];
    for extra in &configuration.additional_bundles {
        bundles.push(artifacts::verify(
            &extra.bundle,
            Some(&extra.manifest_sha256),
        )?);
    }
    let bundles = artifacts::ContractBundleSet::new(bundles)?;
    let mut operations = BTreeMap::new();
    let mut types = BTreeMap::new();
    for (name, selected) in bundles.iter() {
        let ir = load_circuit(selected.file(Role::Circuit)?)?;
        let params = cache.parameters(ir.k()).await?;
        selected.check_keys(&params)?;
        let witness = if let Ok(bytes) = selected.file(Role::WitnessControl) {
            let control: Json = serde_json::from_slice(bytes)?;
            register_private_types(&control, &mut types)?;
            Some(hosted::Hosted::new(
                control,
                bundles.contract_name(),
                name,
                selected.file(Role::Circuit)?,
            )?)
        } else {
            None
        };
        let plan: Plan = serde_json::from_slice(selected.file(Role::Plan)?)?;
        operations.insert(
            name.to_owned(),
            (plan, params, ir.model().rows(), ir.k(), witness),
        );
    }
    let target = WitnessContractTarget::from_state_config(
        bundles,
        &serde_json::to_vec(&json!({"state": state}))?,
        ttl,
        &mut OsRng,
    )?;
    let mut wallets = initial_wallets(&steps)?;
    for step in &steps {
        if let Some((_, _, _, _, None)) = operations.get(&step.operation) {
            ensure!(step.wallet == step.wallet_after, "unexpected private write");
        }
        ensure!(
            operations.contains_key(&step.operation),
            "unknown operation"
        );
    }
    let initial_writes = initial_writes(&wallets, &types)?;
    let (_, deploy) = target
        .deployment_intent()?
        .prove(
            noctium_runtime::funding::CONTRACT_SEGMENT,
            provider,
            &snapshot.state.parameters.cost_model.runtime_cost_model,
        )
        .await?;
    let mut current: Option<CurrentStateContext> = None;
    let race = race::Race {
        config: &configuration,
        node: &node,
        material: &material,
        dust: &dust_srs,
    };
    let mut lose_reply = true;
    let mut accepted = 0;
    match &audit {
        Some(audit) => audit.check_rivals(&steps, &configuration.races)?,
        None => ensure!(configuration.races.is_empty(), "a rival without an audit"),
    }
    for (index, step) in std::iter::once(None)
        .chain(steps.iter().map(Some))
        .enumerate()
    {
        let name = step.unwrap_or(&steps[0]).operation.as_str();
        let (plan, call_srs, rows, k, witness) = &operations[name];
        let operation = target.operation(name, call_srs, ttl)?;
        let namespace = format!("native-client-{}", &operation.contract_address()[..16]);
        let mut competing = None;
        let mut measurement = None;
        let writes;
        let call;
        let source = if let Some(step) = step {
            for (key, expected) in &step.wallet {
                let saved = store
                    .private_value(&namespace, &wallet_key(step.wallet_id, key))
                    .map_err(|_| anyhow!("private read failed"))?
                    .ok_or_else(|| anyhow!("missing committed private state"))?;
                ensure!(&saved["value"] == expected, "private input mismatch");
            }
            let staged = match witness {
                Some(control) => control.check(
                    &hosted::WalletCall {
                        operation: &step.operation,
                        inputs: &step.inputs,
                        wallet: &step.wallet,
                        wallet_after: &step.wallet_after,
                        requests: &step.wallet_calls,
                        rule: step.wallet_rule.as_deref(),
                        reason: None,
                        refused: step.refused,
                    },
                    index,
                    operation.contract_address(),
                )?,
                None => json!({}),
            };
            let snapshot = node.observed_snapshot()?;
            let state = current
                .as_ref()
                .ok_or_else(|| anyhow!("missing committed state"))?;
            let data = operation.finalized_data(state, &snapshot)?;
            ensure!(
                data.get_ref() == noctium_runtime::replay_state(plan, &step.before)?.get_ref(),
                "call {index} starting ledger state mismatch"
            );
            let ledger = noctium_runtime::ledger_fields(plan, data)?;
            if let Some(rival) = configuration.races.iter().find(|rival| rival.call == index) {
                let inputs = &steps[rival.step - 1].inputs;
                let fingerprint = rival.identify(inputs, &ledger)?;
                let proved = race
                    .prepare(
                        operation.contract_address(),
                        &snapshot,
                        call_srs,
                        inputs,
                        ttl,
                    )
                    .await?;
                competing = Some((fingerprint, proved));
            }
            let prepared = operation.prepare_call_in_block(
                &mut current,
                call_srs,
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
            writes = caller_writes(step, staged)?;
            let memory = ProofMemory::start()?;
            let started = Instant::now();
            call = prove_call(&prepared?, call_srs).await?;
            measurement = Some(Measurement {
                index,
                elapsed: started.elapsed().as_millis(),
                rows: *rows,
                k: *k,
                memory: memory.finish()?,
            });
            TransactionSource::Call(&call)
        } else {
            writes = initial_writes.clone();
            TransactionSource::Action(&deploy)
        };
        let landed = match step {
            Some(step) => {
                accepted += 1;
                Some(either_key::Landed {
                    index: accepted - 1,
                    cells: serde_json::to_value(&step.after)?,
                })
            }
            None => None,
        };

        current = submit(
            source,
            Some(&target),
            step.is_some() && lose_reply,
            name,
            &writes,
            measurement,
            landed,
        )
        .await?;
        if let Some(step) = step {
            wallets.insert(step.wallet_id, &step.wallet_after);
        }
        for (&id, &wallet) in &wallets {
            for (key, expected) in wallet {
                ensure!(
                    store
                        .private_value(&namespace, &wallet_key(id, key))
                        .map_err(|_| anyhow!("private read failed"))?
                        .as_ref()
                        .and_then(|write| write.get("value"))
                        == Some(expected),
                    "private commit mismatch"
                );
            }
        }
        if let Some((fingerprint, proved)) = competing {
            race.submit(operation.contract_address(), index, &fingerprint, proved)
                .await?;
        }
        if step.is_some() {
            lose_reply = false;
        }
        let expected = step.map_or(&steps[0].before, |step| &step.after);
        let snapshot = node.observed_snapshot()?;
        let state = current
            .as_ref()
            .ok_or_else(|| anyhow!("missing finalized state"))?;
        let data = operation.finalized_data(state, &snapshot)?;
        ensure!(
            data.get_ref() == noctium_runtime::replay_state(plan, expected)?.get_ref(),
            "step {index} finalized ledger state mismatch"
        );
        println!(
            "{}",
            json!({"step":index,"ledger":noctium_runtime::ledger_fields(plan, data)?})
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
        if path == "--project" {
            ensure!(args.next().is_none(), "unexpected project argument");
            return project::command();
        }
        if path == "--project-network" {
            let project = args.next().ok_or_else(|| anyhow!("missing project"))?;
            ensure!(args.next().is_none(), "unexpected project argument");
            return project::network(Path::new(&project));
        }
        if path == "--project-source" {
            let session = args.next().ok_or_else(|| anyhow!("missing session"))?;
            let project = args.next().ok_or_else(|| anyhow!("missing project"))?;
            ensure!(args.next().is_none(), "unexpected project argument");
            return project::source(Path::new(&session), Path::new(&project));
        }
        if path == "--check-either-key" {
            let work = args
                .next()
                .ok_or_else(|| anyhow!("missing offline directory"))?;
            ensure!(args.next().is_none(), "unexpected audit argument");
            return either_key::check(Path::new(&work));
        }
        if path == "--project-record" {
            let directory = args
                .next()
                .ok_or_else(|| anyhow!("missing session directory"))?;
            ensure!(args.next().is_none(), "unexpected record argument");
            let record = block_on(
                noctium_runtime::localnet::journal::project_session::audit_record(Path::new(
                    &directory,
                )),
            )
            .map_err(|_| anyhow!("cannot validate deployment record"))?;
            println!("{record}");
            return Ok(());
        }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn independent_wallet_journals() -> Result<()> {
        let step = |id: usize, before: &str, after: &str, refused: bool| {
            serde_json::from_value::<Call>(json!({
                "operation":"mint", "inputs":{}, "before":{}, "after":{}, "refused":refused,
                "walletId":id, "wallet":{"noctium/Wallet/count":before},
                "walletAfter":{"noctium/Wallet/count":after}
            }))
        };
        let mut steps = [
            step(0, "51", "52", false)?,
            step(1, "51", "51", true)?,
            step(0, "52", "53", false)?,
            step(1, "51", "52", false)?,
        ];
        assert!(wallet_key(1, &"a".repeat(128)).len() <= 128);
        let key = "noctium/Wallet/count";
        let types = BTreeMap::from([(key.to_owned(), "UIntRange<256>".to_owned())]);
        let writes = initial_writes(&initial_wallets(&steps)?, &types)?;
        assert_eq!(writes.as_object().unwrap().len(), 2);
        for id in 0..2 {
            assert_eq!(writes[wallet_key(id, key)]["value"], "51");
        }
        let staged = json!({(key):{"type":"UIntRange<256>", "value":"52"}});
        let only_bob = caller_writes(&steps[3], staged.clone())?;
        assert_eq!(only_bob, json!({(wallet_key(1, key)):staged[key]}));
        let mut runtime = fresh_runtime(
            &"a".repeat(64),
            &"1".repeat(64),
            "mint",
            "test",
            "r1",
            &only_bob,
        )?;
        runtime.notify(host::Notice {
            abi_version: 1,
            event: "bind".into(),
            attempt_id: "a".repeat(64),
            transaction_id: "2".repeat(64),
        })?;
        assert_eq!(runtime.private_journal()?["writes"], only_bob);
        steps[2] = step(0, "51", "53", false)?;
        assert_eq!(
            initial_wallets(&steps).unwrap_err().to_string(),
            "private sequence mismatch"
        );
        steps[2] = step(0, "52", "53", false)?;
        steps[1] = step(1, "51", "52", true)?;
        assert_eq!(
            initial_wallets(&steps[..2]).unwrap_err().to_string(),
            "private sequence mismatch"
        );
        Ok(())
    }

    #[test]
    fn wallet_replies_are_inputs_and_never_private_cells() -> Result<()> {
        let control = json!({"witnesses":[{"name":"findSecret","operation":"secret.v1",
            "resultType":"Native","privateKey":null}], "functions":[]});
        let mut types = BTreeMap::new();
        register_private_types(&control, &mut types)?;
        assert!(types.is_empty());
        assert_eq!(&**read_bounded(&b"123"[..], 3)?, b"123");
        assert_eq!(
            read_bounded(&b"1234"[..], 3).unwrap_err().to_string(),
            "host file exceeds configured bound"
        );
        Ok(())
    }

    #[test]
    fn private_read_and_stage_types_must_agree() -> Result<()> {
        let mut types = BTreeMap::new();
        let mut control = json!({"witnesses":[{"operation":host::READ,"privateKey":"noctium/a","resultType":"Native"}],
            "functions":[{"body":[{"tag":"stage","key":"noctium/b","type":"Bool"}]}]});
        register_private_types(&control, &mut types)?;
        assert_eq!(types["noctium/a"], "Native");
        assert_eq!(types["noctium/b"], "Bool");
        control["functions"][0]["body"][0]["key"] = json!("noctium/a");
        assert_eq!(
            register_private_types(&control, &mut types)
                .unwrap_err()
                .to_string(),
            "conflicting private types for noctium/a"
        );
        Ok(())
    }

    #[test]
    fn bound_journal_keeps_private_values_and_operation() -> Result<()> {
        let id = "a".repeat(64);
        let writes = json!({"noctium/Wallet/nonce":{"type":"UIntRange<256>","value":"17"}});
        let mut runtime = fresh_runtime(&id, &"1".repeat(64), "transfer", "test", "r1", &writes)?;
        runtime.notify(host::Notice {
            abi_version: 1,
            event: "bind".into(),
            attempt_id: id,
            transaction_id: "2".repeat(64),
        })?;
        let journal = runtime.private_journal()?;
        assert_eq!(journal["writes"], writes);
        assert_eq!(journal["entrypoint"], "transfer");
        assert!(ProofMemory::start()?.finish()? > 0);
        Ok(())
    }
}
