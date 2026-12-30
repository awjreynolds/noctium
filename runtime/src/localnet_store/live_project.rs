use super::{
    project_session::{
        self, Anchor, Authority, Command, Deployment, EqualSource, Network, PreparationFailure,
        PrivateState, ProjectAdapter, Quote, Recorded, View, recorded_bundle,
    },
    retained_bundles,
    store::hash,
};
use crate::constructor::check_constructor_argument;
use crate::{
    Plan, ScalarType,
    artifacts::{self, ContractBundleSet, Role},
    client::{
        BoundTransaction, ChainAdapter, HostFailure, NetworkPolicy, Observation, Snapshot,
        Submission, SubmissionAttempt, TransactionSource,
    },
    funding::{CONTRACT_SEGMENT, DustMaterial, FeePolicy},
    host::{
        self, Context, Stage,
        private_json::{Private, wipe_json},
        private_reads::COMMIT,
    },
    localnet::{
        DevelopmentFunding, Error as NodeError, ExplicitSeal, Node, ProofCache,
        codec::hash_text,
        headers::block_number,
        image::{RELAY_IMAGE, ledger_release, node_image},
    },
    private_config::deserialize_unique_config_map,
    proof::{
        ContractOperationTarget, CurrentStateContext, Error as ProofError, LocalProver,
        PreparedProof, ProvedIntent, TrustedParameters, WitnessContractTarget,
    },
    value::input_value,
    witness_execution::{WitnessExecution, WitnessProof},
};
use rand::{SeedableRng, rngs::StdRng};
#[cfg(all(test, unix))]
pub(crate) use retained_bundles::{load as load_retained, save as save_retained};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use std::{
    cell::OnceCell,
    collections::BTreeMap,
    path::{Path, PathBuf},
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};
use transient_crypto::proofs::Zkir;
use zeroize::{Zeroize, Zeroizing};

const MAX_BLOCKS: u64 = 100_000;
const MAX_RESPONSE: usize = 64 * 1024 * 1024;
const MAX_PROOF_RESPONSE: usize = 1_048_576;
const MAX_DUST: u128 = 10u128.pow(22);
const CALL_LIFETIME_SECONDS: u64 = 300;
const FINALITY_WAIT: Duration = Duration::from_secs(120);
const POLL: Duration = Duration::from_millis(500);
const CURRENT_SECONDS: u64 = 60;
const RESUME_WAIT: Duration = Duration::from_secs(90);
const NO_DEPLOYMENT: &str = "0000000000000000000000000000000000000000000000000000000000000000";
const CHAIN_VOLUME: &str = "noctium-local-chain";
const PRIVATE_PREFIX: &str = "noctium/";

type Fields = BTreeMap<String, Json>;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Request {
    project: PathBuf,
    session: PathBuf,
    arguments: Vec<String>,
    bundles: Vec<BuiltBundle>,
    inputs: String,
    parameters: PathBuf,
}

impl Drop for Request {
    fn drop(&mut self) {
        self.inputs.zeroize();
    }
}

#[derive(Deserialize)]
struct Inputs(#[serde(deserialize_with = "deserialize_unique_config_map")] Fields);

struct Operation {
    plan: Plan,
    control: Option<Json>,
    k: u8,
}

struct Contract {
    bundles: ContractBundleSet,
    operations: BTreeMap<String, Operation>,
}

struct Proving {
    dust: DustMaterial,
    dust_parameters: TrustedParameters,
    circuits: BTreeMap<u8, TrustedParameters>,
}

struct Prepared {
    contract: Contract,
    sources: Vec<(String, PathBuf)>,
    inputs: Private<Fields>,
    initial: Vec<(String, String, Json)>,
    proving: Proving,
}

impl Drop for Prepared {
    fn drop(&mut self) {
        for (_, _, value) in &mut self.initial {
            wipe_json(value);
        }
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct NodeIdentity {
    endpoint: String,
    node: String,
    node_image: String,
    relay: String,
    relay_image: String,
    volume: String,
}

pub trait ProjectHost {
    fn node(&self) -> Result<NodeIdentity, String>;
    fn approve(&self, quote: &Json) -> bool;
    /// Bundles of the present Contract.lean, empty without a build and none after a failed one.
    fn build(&self) -> Option<Vec<BuiltBundle>>;
}

struct Changes {
    verifiers: Json,
    callers: Vec<String>,
}

struct LiveProject<Host> {
    managed: Option<NodeIdentity>,
    source: Option<String>,
    equal_source: Option<EqualSource>,
    fields: OnceCell<Fields>,
    changes: OnceCell<Changes>,
    node: Node,
    network: Network,
    session: PathBuf,
    prepared: Option<Prepared>,
    assertion: OnceCell<String>,
    host: Host,
}

enum Refusal {
    Assertion(String),
    Coins(String),
    Internal,
}

fn internal<E>(_: E) -> Refusal {
    Refusal::Internal
}

fn policy(network: &Network) -> NetworkPolicy {
    NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: network.genesis.clone(),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
        max_dust: MAX_DUST,
    }
}

fn node_message(error: NodeError) -> String {
    match error {
        NodeError::Transport => "The local node does not answer. Run noctium node start.".into(),
        NodeError::Limit => format!(
            "The local chain has more than {MAX_BLOCKS} blocks. This version cannot replay it."
        ),
        NodeError::Policy
        | NodeError::Response
        | NodeError::Network
        | NodeError::Metadata
        | NodeError::State
        | NodeError::Replay
        | NodeError::ReceiptRejected(_)
        | NodeError::Proof
        | NodeError::Storage => "The local node does not match the pinned network.".into(),
    }
}

fn wait_until_current(
    mut observe: impl FnMut() -> Result<(u64, u64), String>,
    mut wait: impl FnMut() -> bool,
) -> Result<(), String> {
    loop {
        let (block, now) = observe()?;
        if now.abs_diff(block) < CURRENT_SECONDS {
            return Ok(());
        }
        if !wait() {
            return Err("The local node has no current finalized block. Check the clock, then run noctium node stop and start.".into());
        }
    }
}

fn wait_for_current_block(node: &Node) -> Result<(), String> {
    let deadline = Instant::now() + RESUME_WAIT;
    let observe = || {
        let block = node.sync().map_err(node_message)?.block.tblock.to_secs();
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|_| "The host clock is before 1970.")?;
        Ok((block, now.as_secs()))
    };
    wait_until_current(observe, || {
        std::thread::sleep(POLL);
        Instant::now() < deadline
    })
}

fn private_name(key: &str) -> String {
    let parts = key.trim_start_matches(PRIVATE_PREFIX).split('/');
    let names: Vec<_> = parts
        .map(|part| part.rsplit('.').next().unwrap_or(part))
        .collect();
    names.join("_")
}

fn rows<'a>(plan: &'a Json, field: &str) -> &'a [Json] {
    plan[field].as_array().map_or(&[], Vec::as_slice)
}

fn text(row: &Json, field: &str) -> String {
    row[field].as_str().unwrap_or_default().to_owned()
}

impl Contract {
    fn new(bundles: ContractBundleSet) -> Result<Self, String> {
        let unreadable = |_| "Cannot read the contract bundle.".to_owned();
        let mut operations = BTreeMap::new();
        for (name, bundle) in bundles.iter() {
            let plan = serde_json::from_slice(bundle.file(Role::Plan).map_err(unreadable)?)
                .map_err(|_| "Cannot read the contract plan.")?;
            let circuit = crate::load_circuit(bundle.file(Role::Circuit).map_err(unreadable)?)
                .map_err(|_| "Cannot read the contract circuit.")?;
            let control = bundle
                .file(Role::WitnessControl)
                .ok()
                .map(serde_json::from_slice)
                .transpose()
                .map_err(|_| "Cannot read the contract control plan.")?;
            let operation = Operation {
                plan,
                control,
                k: circuit.k(),
            };
            operations.insert(name.to_owned(), operation);
        }
        Ok(Self {
            bundles,
            operations,
        })
    }

    fn reload(&self, sources: &[(String, PathBuf)]) -> Result<ContractBundleSet, Refusal> {
        let mut bundles = Vec::new();
        for (name, directory) in sources {
            let bundle = self.bundles.operation(name).ok_or(Refusal::Internal)?;
            let pin = bundle.authenticated_manifest_sha256();
            bundles.push(artifacts::verify(directory, pin).map_err(internal)?);
        }
        ContractBundleSet::new(bundles).map_err(internal)
    }

    fn operation(&self, name: &str) -> Result<&Operation, String> {
        self.operations.get(name).ok_or_else(|| {
            let known: Vec<_> = self.operations.keys().map(String::as_str).collect();
            format!(
                "Unknown operation {name}. This contract has {}.",
                known.join(", ")
            )
        })
    }

    /// Refuses an operation that only a later text of Contract.lean can have.
    fn check_present(&self, name: &str, recorded: &Recorded, project: &Path) -> Result<(), String> {
        let text = std::fs::read(project.join("Contract.lean"))
            .map_err(|_| "Cannot read Contract.lean.")?;
        if self.operations.contains_key(name) || recorded.knows(&hash(&text)) {
            return Ok(());
        }
        let known: Vec<_> = self.operations.keys().map(String::as_str).collect();
        Err(format!(
            "The deployed contract is of an earlier text of Contract.lean. It has no operation \
             {name}. It has {}.",
            known.join(", ")
        ))
    }

    fn first(&self) -> Result<(&str, &Operation), String> {
        self.operations
            .iter()
            .next()
            .map(|(name, operation)| (name.as_str(), operation))
            .ok_or_else(|| "The contract has no operation.".into())
    }

    fn private_cells(&self) -> Result<BTreeMap<String, String>, String> {
        let mut cells = BTreeMap::new();
        for control in self
            .operations
            .values()
            .filter_map(|op| op.control.as_ref())
        {
            let reads = rows(control, "witnesses").iter().map(|read| {
                if read["operation"] != host::READ {
                    let name = text(read, "name");
                    return Err(format!("This client has no provider for witness {name}."));
                }
                Ok((text(read, "privateKey"), text(read, "resultType")))
            });
            let stages = host::private_reads::private_stages(control)
                .map_err(|_| "Cannot read private stages.")?
                .into_iter()
                .map(|stage| Ok(stage.cell));
            for cell in reads.chain(stages) {
                let (key, ty) = cell?;
                if let Some(other) = cells.insert(key.clone(), ty.clone())
                    && other != ty
                {
                    let name = private_name(&key);
                    return Err(format!("Private value {name} has two types."));
                }
            }
        }
        Ok(cells)
    }

    fn call_inputs(&self, name: &str) -> Result<BTreeMap<String, String>, String> {
        let operation = self.operation(name)?;
        self.private_cells()?;
        Ok(match &operation.control {
            Some(control) => rows(control, "inputs")
                .iter()
                .map(|input| (text(input, "name"), text(input, "type")))
                .collect(),
            None => {
                let inputs = operation.plan.circuit.inputs.iter();
                inputs
                    .map(|input| (input.name.clone(), input.ty.clone()))
                    .collect()
            }
        })
    }

    fn constructor_inputs(&self) -> Result<BTreeMap<String, String>, String> {
        let (_, operation) = self.first()?;
        let Some(constructor) = &operation.plan.constructor else {
            return Ok(BTreeMap::new());
        };
        if constructor.witness.is_some() {
            return Err("This client has no provider for a constructor witness.".into());
        }
        Ok(constructor
            .parameters
            .iter()
            .map(|parameter| (parameter.name.clone(), parameter.ty.clone()))
            .collect())
    }
}

fn parse_inputs(text: &str) -> Result<Private<Fields>, String> {
    let text = if text.is_empty() { "{}" } else { text };
    serde_json::from_str::<Inputs>(text)
        .map(|inputs| Private::new(inputs.0))
        .map_err(|_| "Inputs must be one JSON object with unique names.".into())
}

fn check_names(given: &Fields, expected: &BTreeMap<String, String>) -> Result<(), String> {
    if let Some(name) = expected.keys().find(|name| !given.contains_key(*name)) {
        return Err(format!("Missing input {name}."));
    }
    if let Some(name) = given.keys().find(|name| !expected.contains_key(*name)) {
        return Err(format!("Unknown input {name}."));
    }
    Ok(())
}

fn check_values(
    given: &Fields,
    expected: &BTreeMap<String, String>,
    check: fn(&str, &Json) -> anyhow::Result<()>,
) -> Result<(), String> {
    for (name, ty) in expected {
        if ScalarType::parse(ty).is_ok() {
            check(ty, &given[name]).map_err(|error| {
                crate::OversizedCell::within(name, &error).map_or_else(
                    || format!("Input {name} is not a {ty} value."),
                    |oversized| format!("Input {oversized}."),
                )
            })?;
        }
    }
    Ok(())
}

fn check_inputs(given: &Fields, expected: &BTreeMap<String, String>) -> Result<(), String> {
    check_names(given, expected)?;
    check_values(given, expected, |ty, value| {
        input_value(ty, value).map(|_| ())
    })
}

fn check_deploy_inputs(
    given: &Fields,
    arguments: &BTreeMap<String, String>,
    cells: &[(String, String)],
) -> Result<(), String> {
    let mut expected = arguments.clone();
    let mut private = BTreeMap::new();
    for (key, ty) in cells {
        let name = private_name(key);
        if expected.insert(name.clone(), ty.clone()).is_some() {
            return Err(format!("Input name {name} has two meanings."));
        }
        private.insert(name, ty.clone());
    }
    check_names(given, &expected)?;
    check_values(given, arguments, check_constructor_argument)?;
    check_values(given, &private, |ty, value| {
        input_value(ty, value).map(|_| ())
    })
}

impl Prepared {
    async fn new(
        contract: Contract,
        command: &Command,
        request: &Request,
        sources: Vec<(String, PathBuf)>,
    ) -> Result<Self, String> {
        let mut inputs = parse_inputs(&request.inputs)?;
        let mut initial = Vec::new();
        let needed: Vec<u8> = match command {
            Command::Call(name) | Command::Preview(name) => {
                check_inputs(&inputs, &contract.call_inputs(name)?)?;
                vec![contract.operation(name)?.k]
            }
            Command::Upgrade => {
                check_inputs(&inputs, &BTreeMap::new())?;
                contract.operations.values().map(|op| op.k).collect()
            }
            Command::Deploy { .. } => {
                let cells: Vec<_> = contract.private_cells()?.into_iter().collect();
                check_deploy_inputs(&inputs, &contract.constructor_inputs()?, &cells)?;
                for (key, ty) in cells {
                    let value = inputs.remove(&private_name(&key)).unwrap_or_default();
                    initial.push((key, ty, value));
                }
                contract.operations.values().map(|op| op.k).collect()
            }
            Command::Start | Command::Stop | Command::Status | Command::Read => {
                return Err("This command takes no contract inputs.".into());
            }
        };
        Ok(Self {
            contract,
            sources,
            inputs,
            initial,
            proving: Proving::load(&request.parameters, &needed).await?,
        })
    }
}

impl Proving {
    async fn load(directory: &Path, degrees: &[u8]) -> Result<Self, String> {
        let unavailable = reqwest::Url::parse("http://127.0.0.1:1/").map_err(|e| e.to_string())?;
        let cache =
            ProofCache::new(directory.to_owned(), unavailable).map_err(|e| e.to_string())?;
        let missing = |path: PathBuf| format!("Missing proving file {}.", path.display());
        let changed = |_| format!("A proving file in {} is changed.", directory.display());
        if let Some(path) = cache.missing_dust() {
            return Err(missing(path));
        }
        let dust = cache.dust().await.map_err(changed)?;
        let needed: Vec<u8> = degrees.iter().copied().chain([dust.k()]).collect();
        if let Some(path) = cache.missing_parameters(&needed) {
            return Err(missing(path));
        }
        let dust_parameters = cache.parameters(dust.k()).await.map_err(changed)?;
        let mut circuits = BTreeMap::new();
        for k in degrees {
            circuits.insert(*k, cache.parameters(*k).await.map_err(changed)?);
        }
        Ok(Self {
            dust,
            dust_parameters,
            circuits,
        })
    }

    fn circuit(&self, k: u8) -> Result<&TrustedParameters, Refusal> {
        self.circuits.get(&k).ok_or(Refusal::Internal)
    }
}

impl<Host> ChainAdapter for LiveProject<Host> {
    async fn snapshot(&self) -> Result<Snapshot, HostFailure> {
        self.node.snapshot().await
    }
    async fn submit(&self, transaction: &BoundTransaction) -> Result<Submission, HostFailure> {
        self.node.submit(transaction).await
    }
    async fn observe(&self, transaction: &BoundTransaction) -> Result<Observation, HostFailure> {
        let deadline = Instant::now() + FINALITY_WAIT;
        loop {
            let observation = self.node.observe(transaction).await?;
            if !matches!(observation, Observation::Pending) || Instant::now() >= deadline {
                return Ok(observation);
            }
            std::thread::sleep(POLL);
        }
    }
}

fn approved_for(host: &impl ProjectHost, managed: Option<&NodeIdentity>, quote: &Json) -> bool {
    host.approve(quote) && managed.is_some() && host.node().ok().as_ref() == managed
}

impl<Host: ProjectHost> ProjectAdapter for LiveProject<Host> {
    fn network(&self) -> project_session::Result<Network> {
        Ok(Network {
            genesis: self.node.policy.genesis.clone(),
            rpc: self.network.rpc.clone(),
            ledger: ledger_release().ok_or("Missing Ledger release.")?,
            zkir: crate::profile::RELEASE.into(),
        })
    }
    fn runtime_hashes(&self) -> project_session::Result<(String, String)> {
        Ok(self.node.runtime_fingerprint())
    }
    fn finalized_hash(&self, height: u64) -> project_session::Result<String> {
        let missing = "Missing history.";
        let rpc = &self.node.rpc;
        let head = rpc
            .call("chain_getFinalizedHead", json!([]))
            .and_then(|head| hash_text(&head))
            .map_err(|_| missing)?;
        let header = rpc
            .call("chain_getHeader", json!([format!("0x{head}")]))
            .map_err(|_| missing)?;
        if height > block_number(&header).map_err(|_| missing)? {
            return Err(missing);
        }
        rpc.call("chain_getBlockHash", json!([height]))
            .and_then(|hash| hash_text(&hash))
            .map_err(|_| missing)
    }
    fn public_state(&self, deployment: &Deployment) -> project_session::Result<Vec<u8>> {
        let bytes = self
            .node
            .contract_state_at(&deployment.address, &deployment.finalized.hash)
            .map_err(|_| "The local node has no state of this contract.")?;
        let revision = deployment.revisions.last().ok_or("No revision.")?;
        let bundles = retained_bundles::load(&self.session, &revision.bundle)?;
        WitnessContractTarget::check_revision(&bundles, &bytes, &revision.authority.native()?)?;
        let fields = Contract::new(bundles)
            .and_then(|contract| public_fields(&contract, &bytes))
            .map_err(|_| "Cannot read the contract state.")?;
        self.fields
            .set(fields)
            .map_err(|_| "The contract state was read twice.")?;
        Ok(bytes)
    }
    fn source(&self) -> project_session::Result<String> {
        self.source.clone().ok_or("No built contract.")
    }
    fn equal_source(&self) -> Option<&EqualSource> {
        self.equal_source.as_ref()
    }
    fn retain(&self, session: &Path) -> project_session::Result<()> {
        let prepared = self.prepared.as_ref().ok_or("No built contract.")?;
        retained_bundles::save(session, &prepared.contract.bundles, &prepared.sources)
    }
    async fn prepare(
        &self,
        command: &Command,
        _: &str,
        deployment: Option<&Deployment>,
        journal: PrivateState<'_>,
    ) -> Result<(SubmissionAttempt, host::Runtime), PreparationFailure<'_>> {
        let prepared = self.prepared.as_ref().ok_or(PreparationFailure::Internal)?;
        let result = match (command, deployment) {
            (Command::Deploy { authority, .. }, None) => {
                self.deploy(prepared, authority, &journal).await
            }
            (Command::Upgrade, Some(deployment)) => {
                self.upgrade(prepared, deployment, &journal).await
            }
            (Command::Call(operation), Some(deployment)) => {
                self.call(prepared, operation, deployment, &journal).await
            }
            _ => Err(Refusal::Internal),
        };
        result.map_err(|refusal| match refusal {
            Refusal::Assertion(message) | Refusal::Coins(message) => {
                PreparationFailure::Assertion(self.assertion.get_or_init(|| message))
            }
            Refusal::Internal => PreparationFailure::Internal,
        })
    }
    fn approve(&self, quote: Quote<'_>) -> bool {
        approved_for(
            &self.host,
            self.managed.as_ref(),
            &public_quote(quote, self.changes.get()),
        )
    }
}

fn public_quote(quote: Quote<'_>, changes: Option<&Changes>) -> Json {
    json!({
        "account": quote.account,
        "address": quote.address,
        "source": quote.source,
        "equalSource": quote.equal_source,
        "authority": quote.authority,
        "changes": changes.map(|changes| &changes.verifiers),
        "callers": changes.map(|changes| &changes.callers),
        "transaction": quote.transaction,
        "dust": quote.dust.to_string(),
        "cap": quote.cap.to_string(),
    })
}

impl<Host> LiveProject<Host> {
    fn expires(snapshot: &Snapshot) -> u64 {
        snapshot.block.tblock.to_secs() + CALL_LIFETIME_SECONDS
    }

    async fn deploy(
        &self,
        prepared: &Prepared,
        authority: &Authority,
        journal: &PrivateState<'_>,
    ) -> Result<(SubmissionAttempt, host::Runtime), Refusal> {
        let bundles = checked_bundles(prepared)?;
        let snapshot = self.node.sync().map_err(internal)?;
        let ttl = Self::expires(&snapshot);
        let mut rng = StdRng::from_entropy();
        let arguments = Private::new(json!({"state": &*prepared.inputs}));
        let arguments = Zeroizing::new(serde_json::to_vec(&*arguments).map_err(internal)?);
        let target = WitnessContractTarget::from_state_config(bundles, &arguments, ttl, &mut rng)
            .and_then(|target| {
                let authority = authority
                    .native()
                    .map_err(|_| ProofError::BindingMismatch)?;
                target.with_authority(authority, ttl, &mut rng)
            })
            .map_err(internal)?;
        let provider = zswap::prove::zkir_v4::ZkirV4ProvingProvider {
            rng: StdRng::from_entropy(),
            resolver: &prepared.proving.dust,
            params: &prepared.proving.dust_parameters,
        };
        let (_, deployment) = target
            .deployment_intent()
            .map_err(internal)?
            .prove(
                CONTRACT_SEGMENT,
                provider,
                &snapshot.state.parameters.cost_model.runtime_cost_model,
            )
            .await
            .map_err(internal)?;
        let bound = self
            .bind(TransactionSource::Action(&deployment), &prepared.proving)
            .await?;
        let (entrypoint, _) = prepared.contract.first().map_err(internal)?;
        let (attempt, namespace) = (attempt_id(), namespace(bound.contract_address()));
        let base = journal.revision(&namespace).map_err(internal)?;
        let mut runtime = host::Runtime::new(
            Context::for_initial_writes(&namespace, &base, &attempt),
            &BTreeMap::new(),
            bound.contract_address().into(),
            entrypoint.into(),
        )
        .map_err(internal)?;
        for (key, ty, value) in &prepared.initial {
            let stage = Stage {
                abi_version: 1,
                operation: host::STAGE.into(),
                capability: COMMIT.into(),
                key: key.clone(),
                ty: ty.clone(),
                value: value.clone(),
            };
            runtime.stage(stage).map_err(internal)?;
        }
        finish(bound, &attempt, runtime)
    }

    async fn call(
        &self,
        prepared: &Prepared,
        name: &str,
        deployment: &Deployment,
        journal: &PrivateState<'_>,
    ) -> Result<(SubmissionAttempt, host::Runtime), Refusal> {
        let snapshot = self.node.sync().map_err(internal)?;
        let (attempt, frozen, _) = self
            .prepare_call(prepared, name, deployment, journal, &snapshot)
            .await?;
        let parameters = prepared
            .proving
            .circuit(prepared.contract.operation(name).map_err(internal)?.k)?;
        let (proved, runtime) = frozen.prove(parameters).await?;
        let bound = self
            .bind(TransactionSource::Call(&proved), &prepared.proving)
            .await?;
        finish(bound, &attempt, runtime)
    }

    async fn preview(
        &self,
        name: &str,
        deployment: &Deployment,
        journal: &PrivateState<'_>,
    ) -> Result<Json, String> {
        let prepared = self.prepared.as_ref().ok_or("No deployment.")?;
        let snapshot = self.node.sync().map_err(node_message)?;
        let height = snapshot.height;
        let (_, frozen, tokens) = self
            .prepare_call(prepared, name, deployment, journal, &snapshot)
            .await
            .map_err(|error| preview_refusal(height, error))?;
        let (before, after) = frozen
            .prepared()
            .and_then(PreparedProof::public_transition)
            .ok_or("Missing public transition.")?;
        let before = decode_state(before)?;
        let after = decode_state(after)?;
        let (_, operation) = prepared.contract.first()?;
        preview::report(&operation.plan, height, &before, &after, tokens)
    }

    async fn prepare_call(
        &self,
        prepared: &Prepared,
        name: &str,
        deployment: &Deployment,
        journal: &PrivateState<'_>,
        snapshot: &Snapshot,
    ) -> Result<(String, Frozen, Vec<String>), Refusal> {
        let ttl = Self::expires(snapshot);
        let mut rng = StdRng::from_entropy();
        let bundles = retained_bundles::load(&self.session, prepared.contract.bundles.identity())
            .map_err(internal)?;
        let original = journal
            .attempt(&deployment.attempt)
            .await
            .map_err(internal)?;
        let latest = journal
            .attempt(&deployment.last_attempt)
            .await
            .map_err(internal)?;
        let revision = deployment.revisions.last().ok_or(Refusal::Internal)?;
        let target = WitnessContractTarget::project_revision(
            bundles,
            &revision.bundle,
            &original,
            &latest,
            revision.authority.native().map_err(internal)?,
            ttl,
            &mut rng,
        )
        .map_err(refusal)?;
        let current = committed_state(&target, &latest, &deployment.latest, snapshot)?;
        let operation = prepared.contract.operation(name).map_err(internal)?;
        let parameters = prepared.proving.circuit(operation.k)?;
        let call = Call {
            target: target.operation(name, parameters, ttl).map_err(internal)?,
            parameters,
            snapshot,
            current: Some(current),
            attempt: attempt_id(),
            namespace: namespace(&deployment.address),
        };
        let attempt = call.attempt.clone();
        let frozen = match &operation.control {
            Some(control) => self.hosted(call, prepared, control, journal)?,
            None => call.direct(&prepared.inputs, journal)?,
        };
        let coins = frozen
            .prepared()
            .ok_or(Refusal::Internal)?
            .coins()
            .map_err(internal)?;
        let tokens = preview::project_coins(coins).map_err(Refusal::Coins)?;
        Ok((attempt, frozen, tokens))
    }

    fn hosted(
        &self,
        mut call: Call<'_>,
        prepared: &Prepared,
        control: &Json,
        journal: &PrivateState<'_>,
    ) -> Result<Frozen, Refusal> {
        let base = journal.revision(&call.namespace).map_err(internal)?;
        let context = Context::for_control_plan(control, &call.namespace, &base, &call.attempt)
            .map_err(internal)?;
        let mut execution = WitnessExecution::begin_contract_operation(
            &call.target,
            &mut call.current,
            prepared.inputs.clone(),
            context,
            call.parameters,
            &call.snapshot.state.parameters,
        )
        .map_err(internal)?;
        answer_private_reads(&mut execution, &call, journal)?;
        let proof = execution
            .prepare_contract_proof_with_snapshot(
                call.snapshot,
                &policy(&self.network),
                &mut StdRng::from_entropy(),
            )
            .map_err(|_| match execution.refused_assertion(call.snapshot) {
                Some(message) => Refusal::Assertion(message),
                None => Refusal::Internal,
            })?;
        Ok(Frozen::Hosted(Box::new(proof)))
    }

    async fn bind(
        &self,
        source: TransactionSource<'_>,
        proving: &Proving,
    ) -> Result<BoundTransaction, Refusal> {
        let policy = policy(&self.network);
        let funding = DevelopmentFunding::new(
            &self.node,
            &proving.dust,
            &proving.dust_parameters,
            FeePolicy {
                max_dust: MAX_DUST,
                margin_blocks: 3,
                max_spends: 8,
            },
            StdRng::from_entropy(),
        );
        let signing = ExplicitSeal::new(
            |_: &crate::funding::UnsealedTransaction, signed: &NetworkPolicy| *signed == policy,
            StdRng::from_entropy(),
        );
        source
            .bind(policy.clone(), &self.node, &funding, &signing)
            .await
            .map_err(internal)
    }
}

struct Call<'a> {
    target: ContractOperationTarget,
    parameters: &'a TrustedParameters,
    snapshot: &'a Snapshot,
    current: Option<CurrentStateContext>,
    attempt: String,
    namespace: String,
}

impl Call<'_> {
    fn direct(mut self, inputs: &Fields, journal: &PrivateState<'_>) -> Result<Frozen, Refusal> {
        let current = self.current.as_ref().ok_or(Refusal::Internal)?;
        crate::proof::ensure_current_state_matches_verified_snapshot(
            &self.target,
            current,
            self.snapshot,
        )
        .map_err(internal)?;
        let prepared = self
            .target
            .prepare_call_in_block(
                &mut self.current,
                self.parameters,
                inputs.clone(),
                &self.snapshot.state.parameters,
                &self.snapshot.block,
                &mut StdRng::from_entropy(),
            )
            .map_err(|_| {
                let current = self.current.as_ref();
                current
                    .and_then(|state| self.target.refused_assertion(state, inputs, self.snapshot))
                    .map_or(Refusal::Internal, Refusal::Assertion)
            })?;
        let base = journal.revision(&self.namespace).map_err(internal)?;
        let runtime = host::Runtime::new(
            Context::for_initial_writes(&self.namespace, &base, &self.attempt),
            &BTreeMap::new(),
            self.target.contract_address().into(),
            self.target.operation().into(),
        )
        .map_err(internal)?;
        Ok(Frozen::Direct(Box::new((prepared, runtime))))
    }
}

enum Frozen {
    Hosted(Box<WitnessProof>),
    Direct(Box<(PreparedProof, host::Runtime)>),
}

impl Frozen {
    fn prepared(&self) -> Option<&PreparedProof> {
        match self {
            Self::Hosted(proof) => proof.prepared_call(),
            Self::Direct(pair) => Some(&pair.0),
        }
    }

    async fn prove(
        self,
        parameters: &TrustedParameters,
    ) -> Result<(ProvedIntent, host::Runtime), Refusal> {
        let prover = LocalProver::new(StdRng::from_entropy());
        match self {
            Self::Hosted(mut proof) => proof
                .prove(
                    &prover,
                    parameters,
                    MAX_PROOF_RESPONSE,
                    futures::future::pending(),
                )
                .await
                .and_then(crate::witness_execution::WitnessProvedCall::into_session_parts)
                .map_err(internal),
            Self::Direct(pair) => {
                let (proof, runtime) = *pair;
                let proved = proof
                    .prove(
                        &prover,
                        parameters,
                        MAX_PROOF_RESPONSE,
                        futures::future::pending(),
                    )
                    .await
                    .map_err(internal)?;
                Ok((proved, runtime))
            }
        }
    }
}

fn preview_refusal(height: u64, error: Refusal) -> String {
    let reason = match error {
        Refusal::Assertion(message) | Refusal::Coins(message) => message,
        Refusal::Internal => "Preparation refused.".into(),
    };
    format!("finalized height {height}: {reason}")
}

fn finish(
    bound: BoundTransaction,
    attempt: &str,
    mut runtime: host::Runtime,
) -> Result<(SubmissionAttempt, host::Runtime), Refusal> {
    if runtime.public_status()["phase"] == "open" {
        runtime.execution_finished(true).map_err(internal)?;
    }
    let attempt = SubmissionAttempt::new(bound, attempt, &mut runtime).map_err(internal)?;
    Ok((attempt, runtime))
}

fn attempt_id() -> String {
    hex::encode(rand::random::<[u8; 32]>())
}

fn namespace(address: &str) -> String {
    format!("contract-{address}")
}

fn committed_state(
    target: &WitnessContractTarget,
    latest: &SubmissionAttempt,
    anchor: &Anchor,
    snapshot: &Snapshot,
) -> Result<CurrentStateContext, Refusal> {
    let transaction = latest.transaction();
    let binding = target.recovery_binding(latest).map_err(internal)?;
    let state = transaction.expected_state();
    binding
        .admit_committed_state_on_chain(
            state,
            state,
            &anchor.hash,
            transaction.event() == crate::client::ContractEvent::Deploy,
            &snapshot.chain,
        )
        .map_err(internal)
}

fn answer_private_reads(
    execution: &mut WitnessExecution,
    call: &Call<'_>,
    journal: &PrivateState<'_>,
) -> Result<(), Refusal> {
    loop {
        let status = execution.advance().map_err(internal)?;
        match status["status"].as_str() {
            Some("completed") => return Ok(()),
            Some("need_host") => {
                let request = &status["request"];
                let private = execution.private_request().map_err(internal)?;
                let key = private["arguments"]["key"]
                    .as_str()
                    .ok_or(Refusal::Internal)?;
                let mut saved = journal
                    .value(&call.namespace, key)
                    .map_err(internal)?
                    .map(Private::new)
                    .ok_or(Refusal::Internal)?;
                let response = json!({
                    "protocolVersion": 2, "requestId": request["requestId"],
                    "attemptId": call.attempt, "outcome": "value",
                    "operation": request["operation"], "capability": request["capability"],
                    "schema": request["schema"], "value": saved["value"].take(),
                });
                let response = serde_json::from_value(response).map_err(internal)?;
                execution.resume_typed(response).map_err(internal)?;
            }
            Some("failed") => {
                return Err(match status["error"]["message"].as_str() {
                    Some(message) => Refusal::Assertion(message.to_owned()),
                    None => Refusal::Internal,
                });
            }
            _ => return Err(Refusal::Internal),
        }
    }
}

fn report(view: &View, state: &Fields, managed: bool) -> Json {
    let deployment = &view.deployment;
    let anchor =
        |anchor: &Anchor| json!({"height": anchor.height.to_string(), "hash": anchor.hash});
    json!({
        "address": deployment.address,
        "source": deployment.revisions.last().map(|revision| &revision.source),
        "equalSource": view.equal_source,
        "authority": deployment.revisions.last().map(|revision| &revision.authority),
        "transaction": deployment.transaction,
        "latestTransaction": view.latest_transaction,
        "deployed": anchor(&deployment.origin),
        "latest": anchor(&deployment.latest),
        "finalized": anchor(&deployment.finalized),
        "managed": managed,
        "state": state,
    })
}

type State = onchain_runtime::state::ContractState<crate::Db>;

fn decode_state(mut bytes: &[u8]) -> Result<State, String> {
    serialize::tagged_deserialize(&mut bytes).map_err(|_| "Cannot read the state.".into())
}

fn public_fields(contract: &Contract, bytes: &[u8]) -> Result<Fields, String> {
    let (_, operation) = contract.first()?;
    let state = decode_state(bytes)?;
    crate::ledger_fields(&operation.plan, &state.data).map_err(|error| error.to_string())
}

impl NodeIdentity {
    fn check(self, network: &Network) -> Result<Self, String> {
        let container =
            |id: &str| id.len() == 64 && id.bytes().all(|byte| byte.is_ascii_hexdigit());
        let known = self.endpoint == network.rpc
            && Some(&self.node_image) == node_image().as_ref()
            && self.relay_image == RELAY_IMAGE
            && self.volume == CHAIN_VOLUME
            && container(&self.node)
            && container(&self.relay)
            && self.node != self.relay;
        known
            .then_some(self)
            .ok_or_else(|| "The managed local node has another identity.".into())
    }
}

pub fn check_network(project: &Path) -> Result<(), String> {
    Network::load(project).map(|_| ()).map_err(str::to_owned)
}

fn connect(network: &Network) -> Result<Node, String> {
    Node::connect(
        &network.rpc,
        policy(network),
        Duration::from_secs(30),
        MAX_RESPONSE,
        MAX_BLOCKS,
    )
    .map_err(node_message)
}

pub async fn run(request: Request, host: impl ProjectHost) -> Result<Json, String> {
    run_on(request, host, connect).await
}

struct Selected {
    identity: String,
    prepared: Option<Prepared>,
    recorded: Option<Recorded>,
}

impl Selected {
    fn no_deployment() -> Self {
        Self {
            identity: NO_DEPLOYMENT.to_owned(),
            prepared: None,
            recorded: None,
        }
    }
}

async fn select(command: &Command, request: &Request) -> Result<Selected, String> {
    let (contract, sources, recorded) = match command {
        Command::Upgrade | Command::Deploy { .. } => {
            let (bundles, sources) = built_bundles(&request.bundles)?;
            (Contract::new(bundles)?, sources, None)
        }
        Command::Call(operation) | Command::Preview(operation) => {
            match recorded_bundle(&request.session, matches!(command, Command::Preview(_)))? {
                Some(recorded) => {
                    let bundles = retained_bundles::load(&request.session, &recorded.bundle)?;
                    let contract = Contract::new(bundles)?;
                    contract.check_present(operation, &recorded, &request.project)?;
                    (contract, Vec::new(), Some(recorded))
                }
                None => return Ok(Selected::no_deployment()),
            }
        }
        Command::Read => {
            return Ok(Selected {
                recorded: recorded_bundle(&request.session, true).ok().flatten(),
                ..Selected::no_deployment()
            });
        }
        Command::Start | Command::Stop | Command::Status => {
            return Ok(Selected::no_deployment());
        }
    };
    let identity = contract.bundles.identity().to_owned();
    let prepared = Prepared::new(contract, command, request, sources).await?;
    Ok(Selected {
        identity,
        prepared: Some(prepared),
        recorded,
    })
}

fn sync_project(
    command: &Command,
    prepared: bool,
    attach: impl FnOnce(&[u8; 32]) -> Result<(), String>,
    wait: impl FnOnce() -> Result<(), String>,
    sync: impl FnOnce() -> Result<(), String>,
) -> Result<(), String> {
    if !prepared {
        return sync();
    }
    if !matches!(command, Command::Preview(_)) {
        let mut seed = [0; 32];
        seed[31] = 1;
        attach(&seed)?;
    }
    wait()
}

/// Returns the equal text, or for a call or preview the reason why there is none.
fn settled(
    command: &Command,
    compared: Result<Option<EqualSource>, String>,
) -> Result<Option<EqualSource>, String> {
    if *command == Command::Read {
        return Ok(compared.unwrap_or(None));
    }
    compared
}

async fn run_on(
    request: Request,
    host: impl ProjectHost,
    connect: impl FnOnce(&Network) -> Result<Node, String>,
) -> Result<Json, String> {
    let arguments: Vec<_> = request.arguments.iter().map(String::as_str).collect();
    let network = Network::load(&request.project)?;
    if let ["verify-report", address, owner] = arguments.as_slice() {
        return verify_report(&request, &host, &network, address, owner, connect).await;
    }
    let command = Command::parse(&arguments)?;
    let Selected {
        identity,
        prepared,
        recorded,
    } = select(&command, &request).await?;
    let managed = host.node().and_then(|node| node.check(&network));
    let managed = if command == Command::Read {
        managed.ok()
    } else {
        Some(managed.map_err(|reason| format!("Nothing signed or sent. {reason}"))?)
    };
    let compared = recorded.as_ref().map_or(Ok(None), |recorded| {
        equal_source(recorded, &request.session, &request.project, || {
            host.build()
        })
    });
    let equal_source = settled(&command, compared)?;
    let node = connect(&network)?;
    let source = prepared
        .as_ref()
        .map(|prepared| source_digest(&prepared.contract.bundles))
        .transpose()?;
    sync_project(
        &command,
        prepared.is_some(),
        |seed| node.attach_dust_seed(seed).map_err(node_message),
        || wait_for_current_block(&node),
        || node.sync().map(|_| ()).map_err(node_message),
    )?;
    let live = LiveProject {
        managed,
        source,
        equal_source,
        fields: OnceCell::new(),
        changes: OnceCell::new(),
        node,
        network,
        session: request.session.clone(),
        prepared,
        assertion: OnceCell::new(),
        host,
    };
    if let Command::Preview(operation) = command {
        return project_session::preview(
            &request.project,
            &request.session,
            &identity,
            &operation,
            &live,
            async |deployment, journal| live.preview(&operation, deployment, &journal).await,
        )
        .await?;
    }
    let view = project_session::run(
        &request.project,
        &request.session,
        &identity,
        &arguments,
        &live,
    )
    .await?;
    let fields = live.fields.get().ok_or("The contract state is missing.")?;
    Ok(report(&view, fields, live.managed.is_some()))
}

fn refusal(reason: impl Into<String>) -> Refusal {
    Refusal::Assertion(reason.into())
}

fn compatible(prior: &Contract, next: &Contract) -> Result<Vec<String>, String> {
    for (left, right, action) in [(prior, next, "removed"), (next, prior, "added")] {
        for name in left.operations.keys() {
            if !right.operations.contains_key(name) {
                return Err(format!(
                    "Operation {name} {action}. Restore the operation list or use deploy --new."
                ));
            }
        }
    }
    let mut callers = Vec::new();
    for (name, old) in prior.bundles.iter() {
        let new = next
            .bundles
            .operation(name)
            .ok_or("Missing operation. Rebuild the project.")?;
        let invalid = |_| "Missing compiled plan. Rebuild the project.";
        for role in [Role::Plan, Role::Metadata] {
            upgrade::compare_declarations(
                old.file(role).map_err(invalid)?,
                new.file(role).map_err(invalid)?,
            )?;
        }
        callers.extend(upgrade::caller_changes(
            name,
            &upgrade::Interface {
                plan: old.file(Role::Plan).map_err(invalid)?,
                control: prior.operation(name)?.control.as_ref(),
            },
            &upgrade::Interface {
                plan: new.file(Role::Plan).map_err(invalid)?,
                control: next.operation(name)?.control.as_ref(),
            },
        )?);
        if old.file(Role::Profile).map_err(invalid)? != new.file(Role::Profile).map_err(invalid)? {
            return Err("Target profile changed. Restore the target or use deploy --new.".into());
        }
    }
    if prior.private_cells()? != next.private_cells()? {
        return Err(
            "Private names or types changed. Restore the private declarations or use deploy --new."
                .into(),
        );
    }
    Ok(callers)
}

fn checked_bundles(prepared: &Prepared) -> Result<ContractBundleSet, Refusal> {
    let bundles = prepared.contract.reload(&prepared.sources)?;
    for (name, bundle) in bundles.iter() {
        let k = prepared.contract.operation(name).map_err(internal)?.k;
        bundle
            .check_keys(prepared.proving.circuit(k)?)
            .map_err(|_| refusal("Verifier differs from its circuit. Rebuild the project."))?;
    }
    Ok(bundles)
}

impl<Host> LiveProject<Host> {
    async fn upgrade(
        &self,
        prepared: &Prepared,
        deployment: &Deployment,
        journal: &PrivateState<'_>,
    ) -> Result<(SubmissionAttempt, host::Runtime), Refusal> {
        let revision = deployment.revisions.last().ok_or(Refusal::Internal)?;
        let prior = Contract::new(
            retained_bundles::load(&self.session, &revision.bundle).map_err(refusal)?,
        )
        .map_err(refusal)?;
        let callers = compatible(&prior, &prepared.contract).map_err(refusal)?;
        let next = checked_bundles(prepared)?;
        let original = journal
            .attempt(&deployment.attempt)
            .await
            .map_err(internal)?;
        let latest = journal
            .attempt(&deployment.last_attempt)
            .await
            .map_err(internal)?;
        let mut rng = StdRng::from_entropy();
        let snapshot = self.node.sync().map_err(internal)?;
        let ttl = Self::expires(&snapshot);
        let target = WitnessContractTarget::project_revision(
            prior.bundles,
            &revision.bundle,
            &original,
            &latest,
            revision.authority.native().map_err(refusal)?,
            ttl,
            &mut rng,
        )
        .map_err(refusal)?;
        let current = committed_state(&target, &latest, &deployment.latest, &snapshot)?;
        let (intent, expected, changes) = target
            .project_update(
                current,
                &snapshot,
                &next,
                ttl,
                &Authority::owner(),
                &mut rng,
            )
            .map_err(refusal)?;
        let action = crate::native_client::proofless_maintenance(&intent).map_err(internal)?;
        let bound = self
            .bind(TransactionSource::Action(&action), &prepared.proving)
            .await?;
        if bound.expected_state() != expected {
            return Err(refusal(
                "The predicted update changed. Check the deployment and retry.",
            ));
        }
        self.changes
            .set(Changes {
                verifiers: changes,
                callers,
            })
            .map_err(internal)?;
        let id = attempt_id();
        let namespace = namespace(&deployment.address);
        let base = journal.revision(&namespace).map_err(internal)?;
        let runtime = host::Runtime::new(
            Context::for_initial_writes(&namespace, &base, &id),
            &BTreeMap::new(),
            deployment.address.clone(),
            "__noctium_maintenance".into(),
        )
        .map_err(internal)?;
        finish(bound, &id, runtime)
    }
}

async fn verify_report(
    request: &Request,
    host: &impl ProjectHost,
    network: &Network,
    address: &str,
    owner: &str,
    connect: impl FnOnce(&Network) -> Result<Node, String>,
) -> Result<Json, String> {
    if !crate::client::canonical_hash(address) {
        return Err("Invalid contract address. Check the report.".into());
    }
    let authority: Authority =
        serde_json::from_str(owner).map_err(|_| "Invalid report authority.")?;
    let authority = authority.native()?;
    let (bundles, sources) = built_bundles(&request.bundles)?;
    let contract = Contract::new(bundles)?;
    let prepared = Prepared::new(contract, &Command::Upgrade, request, sources).await?;
    let bundles = checked_bundles(&prepared)
        .map_err(|_| "Cannot derive the reported verifier keys. Rebuild the project.")?;
    host.node()?.check(network)?;
    let node = connect(network)?;
    wait_for_current_block(&node)?;
    let head = node
        .finalized_contract_state(address)
        .map_err(node_message)?;
    WitnessContractTarget::check_revision(&bundles, &head.bytes, &authority)?;
    Ok(json!({"height":head.height.to_string(),"hash":head.block_hash}))
}

#[cfg(test)]
#[path = "live_project_tests.rs"]
mod tests;

#[path = "built_contract.rs"]
mod built;
pub use built::{BuiltBundle, compared_source};
use built::{built_bundles, equal_source, source_digest};

#[path = "project_preview.rs"]
mod preview;

#[path = "project_upgrade.rs"]
mod upgrade;
