//! Drive the synthetic K9 PrivateClaim through the native development SDK.
//! Usage: sdk_private_claim_localnet [--drop-call-submit] ABSOLUTE_FIXTURE_DIR
//! Run only against the disposable public development node on loopback.

use anyhow::{Context, Result, bail, ensure};
use futures::executor::block_on;
use noctium_runtime::{
    artifacts::digest,
    client::{ChainAdapter, ContractEvent, NetworkPolicy, Submission, SubmissionAttempt},
    lifecycle::Phase,
    localnet::{DEVELOPMENT_GENESIS, Node, journal::DirectoryJournal},
    localnet_ffi as localnet, native_ffi as ffi,
};
use rand::{RngCore, rngs::OsRng};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    fs::{self, File},
    io::{self, Read},
    path::Path,
    ptr,
    thread::sleep,
    time::{Duration, Instant},
};
use zeroize::Zeroizing;

const ENDPOINT: &str = "http://127.0.0.1:39944";
const PROFILE: &str = "midnight-ledger-10-zkir-4.0.0-rc.2";
const MANIFEST: &str = include_str!("../../scripts/record-pins/private-claim-manifest.sha256");
const SRS: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
const DUST_SRS: &str = "ef08eb3fcf62df8f72c515cffa027e681808b530cb016eea104115545ef6d5c8";
const SYNTHETIC: &str = "fbfa0601bb2e7abaf46f0be096407fdbf887ba0ca3c9fdc6d2df58231fe67c80";
const DEPLOY_STATE: &str = "0f206d51701b46958af098d2d026cdc4358d09c67ade02da1b1787c30fdb0edb";
const CLAIM_STATE: &str = "843a8cbaa90dfd3a5846586091e068e8b2c293622b6eb693a360c9691a2950a3";

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Receipt {
    event: ContractEvent,
    height: String,
    block_hash: String,
    finalized_height: String,
    finalized_hash: String,
    extrinsic_hash: String,
    extrinsic_index: u32,
    transaction_id: String,
    intent_id: String,
    contract_address: String,
    contract_state_bytes: usize,
    contract_state_sha256: String,
}

struct Handle(u64, extern "C" fn(u64) -> i32);

impl Handle {
    fn new(free: extern "C" fn(u64) -> i32, open: impl FnOnce(&mut u64) -> i32) -> Result<Self> {
        let mut id = 0;
        ensure!(open(&mut id) == ffi::OK && id != 0, "SDK request failed");
        Ok(Self(id, free))
    }

    fn close(mut self) -> Result<()> {
        ensure!((self.1)(self.0) == ffi::OK, "SDK handle close failed");
        self.0 = 0;
        Ok(())
    }
}

impl Drop for Handle {
    fn drop(&mut self) {
        if self.0 != 0 {
            let _ = (self.1)(self.0);
        }
    }
}

fn take_result(call: impl FnOnce(&mut u64) -> i32) -> Result<Zeroizing<Vec<u8>>> {
    copy_buffer(
        Handle::new(ffi::noctium_native_result_free, call)?,
        ffi::noctium_native_result_length,
        ffi::noctium_native_result_copy,
    )
}

fn copy_buffer(
    token: Handle,
    length: unsafe extern "C" fn(u64, *mut usize) -> i32,
    copy: unsafe extern "C" fn(u64, *mut u8, usize, *mut usize) -> i32,
) -> Result<Zeroizing<Vec<u8>>> {
    let mut len = 0;
    ensure!(
        unsafe { length(token.0, &mut len) } == ffi::OK && (1..=ffi::MAX_BYTES).contains(&len),
        "SDK result length"
    );
    let mut bytes = Zeroizing::new(vec![0; len]);
    let mut written = 0;
    ensure!(
        unsafe { copy(token.0, bytes.as_mut_ptr(), len, &mut written) } == ffi::OK
            && written == len,
        "SDK result copy"
    );
    Ok(bytes)
}

fn value_result(call: impl FnOnce(&mut u64) -> i32) -> Result<Value> {
    Ok(serde_json::from_slice(&take_result(call)?)?)
}

fn read(path: &Path, cap: usize) -> Result<Zeroizing<Vec<u8>>> {
    ensure!(
        path.is_file() && path.canonicalize()? == path,
        "fixture file"
    );
    let mut bytes = Zeroizing::new(Vec::new());
    File::open(path)?
        .take(cap as u64 + 1)
        .read_to_end(&mut bytes)?;
    ensure!((1..=cap).contains(&bytes.len()), "fixture file size");
    Ok(bytes)
}

fn entropy() -> Zeroizing<[u8; 32]> {
    let mut bytes = Zeroizing::new([0; 32]);
    OsRng.fill_bytes(&mut *bytes);
    bytes
}

fn prove(proof: &Handle) -> Result<()> {
    let pending = value_result(|out| unsafe { ffi::noctium_native_advance(proof.0, out) })?;
    ensure!(
        pending["status"] == "need_proof"
            && pending["operation"] == "native.prove.v1"
            && pending["capability"] == "host.prover"
            && pending["profile"] == PROFILE
            && pending["k"] == 9
            && pending["srsSha256"] == SRS
            && pending["sourceManifestSha256"] == MANIFEST,
        "K9 proof request"
    );
    let reply = serde_json::to_vec(&json!({
        "abiVersion": pending["abiVersion"], "requestId": pending["requestId"],
        "operation": pending["operation"], "capability": pending["capability"], "profile": pending["profile"]
    }))?;
    let payload = Handle::new(ffi::noctium_native_private_free, |out| unsafe {
        ffi::noctium_native_private_request(proof.0, out)
    })?;
    let coins = entropy();
    let response = take_result(|out| unsafe {
        ffi::noctium_native_local_prove(payload.0, coins.as_ptr(), coins.len(), out)
    })?;
    payload.close()?;
    let proved = value_result(|out| unsafe {
        ffi::noctium_native_resume(
            proof.0,
            reply.as_ptr(),
            reply.len(),
            response.as_ptr(),
            response.len(),
            out,
        )
    })?;
    ensure!(
        proved["status"] == "proved"
            && proved["profile"] == PROFILE
            && proved["funded"] == false
            && proved["submitted"] == false,
        "K9 proof"
    );
    Ok(())
}

fn check_wallet_subject(
    pending: &Value,
    command: &str,
    signed: bool,
    attempt: &str,
    address: &str,
    event: ContractEvent,
) -> Result<()> {
    ensure!(
        command == "prepare"
            && !signed
            && pending["attemptId"].as_str() == Some(attempt)
            && pending["contractAddress"].as_str() == Some(address)
            && pending["event"] == serde_json::to_value(event)?,
        "wallet decision subject"
    );
    Ok(())
}

fn check_submit_request(pending: &Value, command: &str, submitted: bool, lost: bool) -> Result<()> {
    ensure!(command == "submit" && !submitted, "unexpected dispatch");
    if lost {
        let valid_id = pending["requestId"].as_str().is_some_and(|id| {
            id.parse::<u64>()
                .is_ok_and(|value| value != 0 && value.to_string() == id)
        });
        ensure!(
            valid_id
                && pending["abiVersion"] == 1
                && pending["capability"] == "localnet"
                && pending["schema"] == "native.submission.v1"
                && pending["profile"] == PROFILE
                && pending["hasPrivateArguments"] == false,
            "development submit request"
        );
    }
    Ok(())
}

struct Transaction {
    client: Handle,
    attempt: String,
    address: String,
    intent_sha256: String,
    event: ContractEvent,
}

struct LostCallSubmit<'a> {
    node: &'a Node,
    journal: &'a DirectoryJournal,
    policy: &'a NetworkPolicy,
    id: &'a str,
    sealed: &'a [u8],
}

impl LostCallSubmit<'_> {
    fn dispatch(&self, call: &Transaction) -> Result<()> {
        // The client persists Submitted before requesting dispatch. Use the
        // same typed node service as the FFI adapter so we can verify Broadcast
        // before withholding the reply from the driver.
        let attempt = block_on(SubmissionAttempt::recover(self.journal, &call.attempt))?;
        let bound = attempt.transaction();
        ensure!(
            attempt.phase()? == Phase::Submitted
                && bound.bytes() == self.sealed
                && bound.transaction_id() == self.id
                && bound.contract_address() == call.address
                && bound.event() == ContractEvent::Call
                && bound.policy() == self.policy,
            "durable call dispatch identity"
        );
        ensure!(
            block_on(self.node.submit(&bound)).ok() == Some(Submission::Broadcast),
            "development node did not acknowledge the exact dispatch"
        );
        Ok(())
    }
}

impl Transaction {
    fn start(proof: &Handle, descriptor: &[u8], event: ContractEvent) -> Result<Self> {
        let kind = match event {
            ContractEvent::Deploy => 0,
            ContractEvent::Call => 1,
            _ => bail!("unsupported development action"),
        };
        let attempt = hex::encode(*entropy());
        let namespace = format!("rust-claim-{}", &attempt[..16]);
        let setup = serde_json::to_vec(&json!({
            "hostContext": {
                "protocolVersion": 1, "namespace": namespace, "baseRevision": "r0",
                "attemptId": attempt, "operations": [], "providers": [], "commitCapability": "store",
                "capabilities": [{"id": "store", "namespace": namespace, "keyPrefix": "fixture/",
                    "operations": ["private_state.stage.v1", "private_state.compare_exchange.v1"]}]
            },
            "stages": []
        }))?;
        let client = Handle::new(ffi::noctium_client_detach, |out| unsafe {
            ffi::noctium_client_start(
                proof.0,
                kind,
                descriptor.as_ptr(),
                descriptor.len(),
                setup.as_ptr(),
                setup.len(),
                out,
            )
        })?;
        let status = value_result(|out| unsafe { ffi::noctium_client_advance(client.0, out) })?;
        let address = status["contractAddress"]
            .as_str()
            .context("contract address")?;
        ensure!(
            status["status"] == "ready" && status["entrypoint"] == "claim" && address.len() == 64,
            "client start"
        );
        Ok(Self {
            client,
            attempt,
            address: address.into(),
            intent_sha256: status["intentSha256"]
                .as_str()
                .context("missing_intent_sha256")?
                .into(),
            event,
        })
    }

    fn command(&self, command: &str) -> Result<Value> {
        value_result(|out| unsafe {
            ffi::noctium_client_command(self.client.0, command.as_ptr(), command.len(), out)
        })
    }

    fn drive(&self, adapter: &Handle, command: &str) -> Result<Value> {
        self.drive_pending(adapter, command, self.command(command)?, None)
    }

    fn drive_pending(
        &self,
        adapter: &Handle,
        command: &str,
        mut pending: Value,
        lost: Option<&LostCallSubmit<'_>>,
    ) -> Result<Value> {
        let mut submitted = false;
        let mut signed = false;
        let mut loaded = false;
        for _ in 0..128 {
            if pending["status"] != "need_host" {
                ensure!(
                    pending["status"] == "step_done"
                        && submitted == (command == "submit")
                        && loaded == (command == "reload"),
                    "development command failed"
                );
                return Ok(pending);
            }
            let op = pending["operation"].as_str().context("service operation")?;
            if op == "journal.load.v1" || command == "reload" {
                ensure!(
                    op == "journal.load.v1" && command == "reload" && !loaded,
                    "unexpected journal reload service"
                );
                loaded = true;
            }
            let signing = op == "approval.sign.v1";
            let funding = op == "funding.native.v1";
            if signing || funding {
                let digest = pending["intentSha256"]
                    .as_str()
                    .context("missing_intent_sha256")?;
                ensure!(digest == self.intent_sha256, "intent_sha256_mismatch");
                check_wallet_subject(
                    &pending,
                    command,
                    signed,
                    &self.attempt,
                    &self.address,
                    self.event,
                )?;
                signed = signing;
            } else if op == "chain.submit.v1" {
                check_submit_request(&pending, command, submitted, lost.is_some())?;
                submitted = true;
            } else {
                ensure!(
                    matches!(
                        op,
                        "chain.snapshot.v1"
                            | "chain.observe.v1"
                            | "journal.load.v1"
                            | "journal.persist.v1"
                            | "private_state.compare_exchange.v1"
                    ),
                    "unexpected service"
                );
            }
            let metadata = serde_json::to_vec(&json!({
                "abiVersion": pending["abiVersion"], "requestId": pending["requestId"],
                "operation": pending["operation"], "capability": pending["capability"],
                "schema": pending["schema"], "profile": pending["profile"],
                "intentSha256": pending["intentSha256"]
            }))?;
            let request = Handle::new(ffi::noctium_client_service_free, |out| unsafe {
                ffi::noctium_client_request(self.client.0, out)
            })?;
            let coins = (signing || funding).then(entropy);
            let (pointer, size) = coins
                .as_ref()
                .map_or((ptr::null(), 0), |bytes| (bytes.as_ptr(), bytes.len()));
            let reply = if let Some(lost) = lost.filter(|_| op == "chain.submit.v1") {
                lost.dispatch(self)?;
                Handle::new(ffi::noctium_client_service_free, |out| unsafe {
                    ffi::noctium_client_service_failure(request.0, out)
                })?
            } else {
                Handle::new(ffi::noctium_client_service_free, |out| unsafe {
                    localnet::noctium_localnet_resolve(
                        adapter.0,
                        request.0,
                        u32::from(signing),
                        pointer,
                        size,
                        out,
                    )
                })?
            };
            pending = value_result(|out| unsafe {
                ffi::noctium_client_resume(
                    self.client.0,
                    metadata.as_ptr(),
                    metadata.len(),
                    reply.0,
                    out,
                )
            })?;
        }
        bail!("service limit")
    }

    fn prepare(&self, adapter: &Handle) -> Result<String> {
        let prepared = self.drive(adapter, "prepare")?;
        ensure!(prepared["phase"] == "Prepared", "prepare phase");
        Ok(prepared["transactionId"]
            .as_str()
            .context("prepared transaction")?
            .into())
    }

    fn finalize(self, adapter: &Handle, expected: &str, state_size: usize) -> Result<Receipt> {
        let id = self.prepare(adapter)?;
        let submitted = self.drive(adapter, "submit")?;
        ensure!(
            submitted["phase"] == "Submitted"
                && submitted["durableAcknowledged"] == true
                && submitted["transactionId"].as_str() == Some(&id),
            "durable submission"
        );
        self.finish(adapter, expected, state_size, &id, "Submitted")
    }

    fn check_uncertain(&self, status: &Value, id: &str) -> Result<()> {
        ensure!(
            status["phase"] == "Uncertain"
                && status["durableAcknowledged"] == true
                && status["transactionId"].as_str() == Some(id)
                && status["attemptId"].as_str() == Some(&self.attempt)
                && status["contractAddress"].as_str() == Some(&self.address)
                && status["event"] == "Call"
                && status.get("receipt").is_none(),
            "durable uncertain call identity"
        );
        Ok(())
    }

    fn finalize_lost_call(
        self,
        adapter: Handle,
        descriptor: &[u8],
        mut settings: Value,
        policy: NetworkPolicy,
        journal_path: &Path,
    ) -> Result<Receipt> {
        ensure!(
            self.event == ContractEvent::Call,
            "only call submission may lose a reply"
        );
        let id = self.prepare(&adapter)?;
        let sealed =
            take_result(|out| unsafe { ffi::noctium_client_transaction(self.client.0, out) })?;
        let context = copy_buffer(
            Handle::new(ffi::noctium_native_private_free, |out| unsafe {
                ffi::noctium_client_recovery_context(self.client.0, out)
            })?,
            ffi::noctium_native_private_length,
            ffi::noctium_native_private_copy,
        )?;
        let timeout =
            Duration::from_millis(settings["timeoutMillis"].as_u64().context("node timeout")?);
        let response_bytes = usize::try_from(
            settings["maxResponseBytes"]
                .as_u64()
                .context("node response size")?,
        )?;
        let replay_blocks = settings["maxReplayBlocks"]
            .as_str()
            .context("node replay window")?
            .parse()?;
        let node = Node::connect(
            ENDPOINT,
            policy.clone(),
            timeout,
            response_bytes,
            replay_blocks,
        )?;
        let journal = DirectoryJournal::new(journal_path, Duration::from_secs(2))
            .map_err(|_| anyhow::anyhow!("open dispatch journal"))?;
        let loss = LostCallSubmit {
            node: &node,
            journal: &journal,
            policy: &policy,
            id: &id,
            sealed: &sealed,
        };
        let uncertain =
            self.drive_pending(&adapter, "submit", self.command("submit")?, Some(&loss))?;
        self.check_uncertain(&uncertain, &id)?;

        let Self {
            client,
            attempt,
            address,
            intent_sha256,
            event,
        } = self;
        client.close()?;
        adapter.close()?;
        let config = settings
            .as_object_mut()
            .context("recovery adapter configuration")?;
        for key in ["parameterCache", "parameterSource", "dustSrsSha256"] {
            config.remove(key);
        }
        let config = serde_json::to_vec(&settings)?;
        let adapter = Handle::new(localnet::noctium_localnet_free, |out| unsafe {
            localnet::noctium_localnet_open(config.as_ptr(), config.len(), ptr::null(), 0, out)
        })?;
        let client = Handle::new(ffi::noctium_client_detach, |out| unsafe {
            ffi::noctium_client_recover_checked(
                descriptor.as_ptr(),
                descriptor.len(),
                context.as_ptr(),
                context.len(),
                id.as_ptr(),
                id.len(),
                out,
            )
        })?;
        drop(context);
        let recovered = Self {
            client,
            attempt,
            address,
            intent_sha256,
            event,
        };
        let pending =
            value_result(|out| unsafe { ffi::noctium_client_advance(recovered.client.0, out) })?;
        let restored = recovered.drive_pending(&adapter, "reload", pending, None)?;
        recovered.check_uncertain(&restored, &id)?;
        let bytes =
            take_result(|out| unsafe { ffi::noctium_client_transaction(recovered.client.0, out) })?;
        ensure!(
            bytes.as_slice() == sealed.as_slice(),
            "recovered sealed call differs"
        );
        recovered.finish(&adapter, CLAIM_STATE, 1_878, &id, "Uncertain")
    }

    fn finish(
        self,
        adapter: &Handle,
        expected: &str,
        state_size: usize,
        id: &str,
        pending_phase: &str,
    ) -> Result<Receipt> {
        let deadline = Instant::now() + Duration::from_secs(90);
        let receipt = loop {
            let observed = self.drive(adapter, "observe")?;
            if let Some(receipt) = observed.get("receipt") {
                break serde_json::from_value::<Receipt>(receipt.clone())?;
            }
            ensure!(
                observed["phase"] == pending_phase && Instant::now() < deadline,
                "finalization unavailable"
            );
            sleep(Duration::from_millis(500));
        };
        ensure!(
            receipt.event == self.event
                && receipt.contract_address == self.address
                && receipt.transaction_id == id
                && receipt.contract_state_sha256 == expected
                && receipt.contract_state_bytes == state_size,
            "finalized receipt identity"
        );
        let bytes =
            take_result(|out| unsafe { ffi::noctium_client_receipt_state(self.client.0, out) })?;
        ensure!(
            bytes.len() == state_size && digest(&bytes) == expected,
            "finalized state"
        );
        let committed = self.drive(adapter, "commit")?;
        ensure!(
            committed["phase"] == "Committed"
                && committed["durableAcknowledged"] == true
                && committed["transactionId"].as_str() == Some(id),
            "receipt commit"
        );
        self.client.close()?;
        Ok(receipt)
    }
}

fn run(root: &Path, drop_call_submit: bool) -> Result<Value> {
    ensure!(
        root.is_absolute() && root.is_dir() && root.canonicalize()? == root,
        "owned fixture path"
    );
    let mut target: Value = serde_json::from_slice(&read(&root.join("target.json"), 65_536)?)?;
    let client = read(&root.join("client.json"), 65_536)?;
    let config = read(&root.join("localnet.json"), 65_536)?;
    let client_json: Value = serde_json::from_slice(&client)?;
    let local_config: Value = serde_json::from_slice(&config)?;
    let network = NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 3000000,
        transaction_version: 4,
        profile: PROFILE.into(),
        max_dust: 10_000_000_000_000_000_000_000,
    };
    let policy = json!({"networkId": network.network_id, "genesis": network.genesis,
        "specVersion": network.spec_version, "transactionVersion": network.transaction_version,
        "profile": network.profile, "maxDust": network.max_dust.to_string()});
    let capabilities = json!({"chain": "localnet", "funding": "development", "signing": "approval", "journal": "store"});
    for descriptor in [&client_json, &local_config] {
        ensure!(
            descriptor["abiVersion"] == 1
                && descriptor["policy"] == policy
                && descriptor["capabilities"] == capabilities,
            "development policy"
        );
    }
    let journal = root.join("journal");
    ensure!(
        fs::symlink_metadata(&journal).is_err_and(|e| e.kind() == io::ErrorKind::NotFound),
        "fresh development journal"
    );
    let params = root.join("params");
    ensure!(
        params.is_dir()
            && params.canonicalize()? == params
            && local_config["endpoint"] == ENDPOINT
            && local_config["parameterSource"] == ENDPOINT
            && local_config["publicDevelopmentGenesis"] == true
            && local_config["dustSrsSha256"] == DUST_SRS
            && local_config["journalDirectory"] == serde_json::to_value(&journal)?
            && local_config["parameterCache"] == serde_json::to_value(&params)?,
        "development fixture"
    );
    let bundle = root.join("bundle");
    ensure!(
        bundle.is_dir() && bundle.canonicalize()? == bundle,
        "reviewed bundle directory"
    );
    ensure!(
        target["abiVersion"] == 1
            && target["profile"] == PROFILE
            && target["k"] == 9
            && target["ttl"] == 1
            && target["bundleDirectory"] == serde_json::to_value(&bundle)?
            && target["trustedManifestSha256"] == MANIFEST
            && target["proofParametersSha256"] == SRS
            && target["proofServiceCapability"] == "host.prover"
            && target["maxResponseBytes"] == ffi::MAX_BYTES,
        "reviewed K9 descriptor"
    );
    let srs = read(&root.join("srs"), 98_692)?;
    let inputs = read(&root.join("synthetic-claim.json"), ffi::MAX_BYTES)?;
    ensure!(
        digest(&srs) == SRS && digest(&inputs) == SYNTHETIC,
        "reviewed synthetic inputs"
    );

    let mut seed = Zeroizing::new([0u8; 32]);
    seed[31] = 1; // Public development genesis fixture.
    let adapter = Handle::new(localnet::noctium_localnet_free, |out| unsafe {
        localnet::noctium_localnet_open(
            config.as_ptr(),
            config.len(),
            seed.as_ptr(),
            seed.len(),
            out,
        )
    })?;
    drop(seed);
    let context =
        value_result(|out| unsafe { localnet::noctium_localnet_context(adapter.0, out) })?;
    ensure!(
        context["profile"] == PROFILE && context["genesis"] == DEVELOPMENT_GENESIS,
        "ledger context"
    );
    let timestamp = context["blockTime"]
        .as_str()
        .context("block time")?
        .parse::<u64>()?;
    let chain_parameters = hex::decode(
        context["chainParameters"]
            .as_str()
            .context("chain parameters")?,
    )?;
    target["ttl"] = json!(timestamp.checked_add(1800).context("development TTL")?);
    let target = serde_json::to_vec(&target)?;
    let open_proof = |config: &[u8], out: &mut u64| {
        let coins = entropy();
        unsafe {
            ffi::noctium_native_begin(
                target.as_ptr(),
                target.len(),
                config.as_ptr(),
                config.len(),
                chain_parameters.as_ptr(),
                chain_parameters.len(),
                srs.as_ptr(),
                srs.len(),
                coins.as_ptr(),
                coins.len(),
                out,
            )
        }
    };
    let mut wrong: Value = serde_json::from_slice(&inputs)?;
    wrong["inputs"]["secret"] = json!("0");
    let altered = Zeroizing::new(serde_json::to_vec(&wrong)?);
    let mut bad = 0;
    let rejected = open_proof(&altered, &mut bad);
    if bad != 0 {
        let _ = ffi::noctium_native_free(bad);
    }
    ensure!(
        rejected == ffi::INVALID_ARGUMENT && bad == 0,
        "changed claim secret"
    );
    let proof = Handle::new(ffi::noctium_native_free, |out| open_proof(&inputs, out))?;
    prove(&proof)?;

    let deployed = Transaction::start(&proof, &client, ContractEvent::Deploy)?.finalize(
        &adapter,
        DEPLOY_STATE,
        1_693,
    )?;
    let call = Transaction::start(&proof, &client, ContractEvent::Call)?;
    ensure!(
        call.address == deployed.contract_address,
        "crossed deployment"
    );
    let called = if drop_call_submit {
        call.finalize_lost_call(adapter, &client, local_config, network, &journal)?
    } else {
        call.finalize(&adapter, CLAIM_STATE, 1_878)?
    };
    ensure!(
        deployed.transaction_id != called.transaction_id
            && deployed.intent_id != called.intent_id
            && deployed.finalized_height.parse::<u64>()? < called.height.parse::<u64>()?,
        "receipt order"
    );
    let mut report = json!({"deployment": deployed, "call": called});
    if drop_call_submit {
        report["recovery"] = json!({"boundary": "lostSubmitAcknowledgement",
            "callSubmitDispatches": 1, "recoveredSameTransaction": true, "seedless": true});
    }
    Ok(report)
}

fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let mode = match args.as_slice() {
        [root] => Some((root, false)),
        [flag, root] if flag == "--drop-call-submit" => Some((root, true)),
        _ => None,
    };
    if let Some((root, drop_call_submit)) = mode
        && let Ok(report) = run(Path::new(root), drop_call_submit)
    {
        println!("{report}");
        return;
    }
    eprintln!("PrivateClaim K9 Rust development replay failed");
    std::process::exit(1);
}

#[cfg(test)]
#[path = "../tests/common/refusal.rs"]
mod refusal;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::refusal::{refused, refused_in};

    const ATTEMPT: &str = "development-attempt";
    const ADDRESS: &str = "development-contract";

    fn deployment_subject() -> Value {
        json!({
            "attemptId": ATTEMPT,
            "contractAddress": ADDRESS,
            "event": "Deploy",
        })
    }

    #[test]
    fn wallet_decision_checks_attempt_address_and_event() {
        let subject = deployment_subject();
        let check = |pending: &Value| {
            check_wallet_subject(
                pending,
                "prepare",
                false,
                ATTEMPT,
                ADDRESS,
                ContractEvent::Deploy,
            )
        };
        assert!(check(&subject).is_ok());

        for (field, wrong) in [
            ("attemptId", json!("different-attempt")),
            ("contractAddress", json!("different-contract")),
            ("event", json!("Call")),
        ] {
            let mut mutated = subject.clone();
            mutated[field] = wrong;
            refused_in(
                format_args!("accepted mismatched {field}"),
                check(&mutated),
                "wallet decision subject",
            );
        }
    }

    #[test]
    fn wallet_decision_requires_prepare_before_signing() {
        let subject = deployment_subject();
        for (command, signed) in [("submit", false), ("prepare", true)] {
            refused_in(
                format_args!("accepted wallet decision for command={command}, signed={signed}"),
                check_wallet_subject(
                    &subject,
                    command,
                    signed,
                    ATTEMPT,
                    ADDRESS,
                    ContractEvent::Deploy,
                ),
                "wallet decision subject",
            );
        }
    }

    fn call_subject() -> Transaction {
        Transaction {
            client: Handle(0, ffi::noctium_client_detach),
            attempt: ATTEMPT.into(),
            address: ADDRESS.into(),
            intent_sha256: "9".repeat(64),
            event: ContractEvent::Call,
        }
    }

    #[test]
    fn durable_uncertainty_binds_the_call_identity() {
        let call = call_subject();
        let id = "original-transaction";
        let status = json!({
            "phase": "Uncertain", "durableAcknowledged": true,
            "attemptId": ATTEMPT, "contractAddress": ADDRESS, "event": "Call", "transactionId": id,
        });
        assert!(call.check_uncertain(&status, id).is_ok());
        for (key, value) in [
            ("phase", json!("Submitted")),
            ("durableAcknowledged", json!(false)),
            ("attemptId", json!("different-attempt")),
            ("contractAddress", json!("different-address")),
            ("event", json!("Deploy")),
            ("transactionId", json!("different-transaction")),
            ("receipt", json!({"transactionId": id})),
        ] {
            let mut changed = status.clone();
            changed[key] = value;
            refused_in(
                format_args!("accepted {key}"),
                call.check_uncertain(&changed, id),
                "durable uncertain call identity",
            );
        }
    }

    #[test]
    fn submit_request_is_refused_in_other_commands_before_opening_a_service() {
        let call = call_subject();
        let adapter = Handle(0, localnet::noctium_localnet_free);
        for command in ["prepare", "observe", "commit"] {
            let pending = json!({"status": "need_host", "operation": "chain.submit.v1"});
            let error = call
                .drive_pending(&adapter, command, pending, None)
                .unwrap_err();
            assert_eq!(error.to_string(), "unexpected dispatch");
        }
    }

    #[test]
    fn dropped_submit_requires_one_correlated_dispatch_request() {
        let pending = json!({
            "operation": "chain.submit.v1", "abiVersion": 1, "requestId": "3",
            "capability": "localnet", "schema": "native.submission.v1",
            "profile": PROFILE, "hasPrivateArguments": false,
        });
        assert!(check_submit_request(&pending, "submit", false, true).is_ok());
        let repeated = check_submit_request(&pending, "submit", true, true).unwrap_err();
        assert_eq!(repeated.to_string(), "unexpected dispatch");
        for (key, value) in [
            ("abiVersion", json!(2)),
            ("requestId", json!(3)),
            ("requestId", json!("0")),
            ("requestId", json!("03")),
            ("capability", json!("wrong-chain")),
            ("schema", json!("native.observation.v1")),
            ("profile", json!("wrong-profile")),
            ("hasPrivateArguments", json!(true)),
        ] {
            let mut changed = pending.clone();
            changed[key] = value;
            let error = check_submit_request(&changed, "submit", false, true).unwrap_err();
            assert_eq!(
                error.to_string(),
                "development submit request",
                "accepted {key}"
            );
        }
    }

    #[test]
    fn recovery_refuses_wallet_and_dispatch_requests_before_resolution() {
        let call = call_subject();
        let adapter = Handle(0, localnet::noctium_localnet_free);
        for op in ["chain.submit.v1", "approval.sign.v1", "funding.native.v1"] {
            let pending = json!({"status": "need_host", "operation": op});
            let err = call
                .drive_pending(&adapter, "reload", pending, None)
                .unwrap_err();
            assert_eq!(err.to_string(), "unexpected journal reload service");
        }
        let no_load = json!({"status": "step_done"});
        refused(
            call.drive_pending(&adapter, "reload", no_load, None),
            "development command failed",
        );
    }
}
