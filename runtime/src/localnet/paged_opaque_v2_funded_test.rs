use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role},
    client::{
        BoundTransaction, ContractEvent, JournalStore, ObservedReceipt, Submission,
        SubmissionAttempt,
    },
    proof::{ProofRequest, ProofService, ServiceError, WitnessContractTarget},
    zkir::IrSource,
};
use anyhow::{Context, ensure};
use coin_structure::coin::{NIGHT, UserAddress};
use futures::executor::block_on;
use ledger::structure::{ProofPreimageVersioned, ProofVersioned, SigningKey, UtxoSpend};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use rand::{Rng, RngCore, SeedableRng, rngs::StdRng};
use serde::{Deserialize, Serialize};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env,
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, ProvingKeyMaterial, VerifierKey, WrappedIr, Zkir},
};
use zeroize::Zeroizing;

const RAW_LENGTH: usize = 1_048_576;
const PAGE_WIDTH: usize = 1_023;
const STAGE_WIDTH: usize = 4 * PAGE_WIDTH;
const STAGE_COUNT: usize = 256;
const FINAL_TAIL_LENGTH: usize = 1_024;
const STAGE_CIRCUIT_K: u8 = 15;
const PROOF_RESPONSE_LIMIT: usize = 1_048_576;
const PREFLIGHT_RESPONSE_LIMIT: usize = 32;
const DEPLOYMENT_JOURNAL_NAMESPACE: &str = "v2_opaque_deployment";
const DIAGNOSTIC_JOURNAL_KIND: &str = "synthetic_empty_test_runtime";
const PRIVATE_CHECKPOINT_LIMIT: usize = 64 * 1024;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum V2CheckpointPhase {
    Prepared,
    Committed,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct V2DeploymentCheckpoint {
    version: u32,
    phase: V2CheckpointPhase,
    target_ttl: u64,
    attempt_id: String,
    transaction_id: String,
    contract_address: String,
    network_id: String,
    genesis: String,
    journal_digest: String,
    attempt_immutable_sha256: String,
    expected_state_sha256: String,
    journal_kind: String,
    receipt_inclusion_sha256: Option<String>,
    finalized_height: Option<u64>,
    finalized_hash: Option<String>,
}

fn canonical_sha256(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}

fn finalized_receipt_inclusion_sha256(receipt: &FinalizedReceipt) -> anyhow::Result<String> {
    let encoded = Zeroizing::new(serde_json::to_vec(&(
        &receipt.chain,
        &receipt.block_hash,
        receipt.height,
        &receipt.extrinsic_hash,
        receipt.extrinsic_index,
        &receipt.transaction_id,
        &receipt.intent_id,
        &receipt.contract_address,
        receipt.event,
        &receipt.contract_state,
        &receipt.secondary_states,
    ))?);
    let mut digest = Sha256::new();
    digest.update(b"noctium.v2-deployment-inclusion-checkpoint.v1\0");
    digest.update(&*encoded);
    Ok(hex::encode(digest.finalize()))
}

fn checkpoint_for_attempt(
    attempt: &SubmissionAttempt,
    target_ttl: u64,
    receipt: Option<&FinalizedReceipt>,
) -> anyhow::Result<V2DeploymentCheckpoint> {
    let transaction = attempt.transaction();
    ensure!(
        transaction.event() == ContractEvent::Deploy && target_ttl > 0,
        "V2 checkpoint requires a deployment attempt and positive TTL"
    );
    let (receipt_inclusion_sha256, finalized_height, finalized_hash) =
        if let Some(receipt) = receipt {
            (
                Some(finalized_receipt_inclusion_sha256(receipt)?),
                Some(receipt.finalized_height),
                Some(receipt.finalized_hash.clone()),
            )
        } else {
            (None, None, None)
        };
    let policy = transaction.policy();
    let checkpoint = V2DeploymentCheckpoint {
        version: 1,
        phase: if receipt_inclusion_sha256.is_some() {
            V2CheckpointPhase::Committed
        } else {
            V2CheckpointPhase::Prepared
        },
        target_ttl,
        attempt_id: attempt.record().identity().attempt_id.clone(),
        transaction_id: transaction.transaction_id().to_owned(),
        contract_address: transaction.contract_address().to_owned(),
        network_id: policy.network_id.clone(),
        genesis: policy.genesis.clone(),
        journal_digest: attempt.record().identity().journal_digest.clone(),
        attempt_immutable_sha256: attempt.record().immutable_digest()?,
        expected_state_sha256: hex::encode(Sha256::digest(transaction.expected_state())),
        journal_kind: DIAGNOSTIC_JOURNAL_KIND.into(),
        receipt_inclusion_sha256,
        finalized_height,
        finalized_hash,
    };
    validate_checkpoint(&checkpoint, attempt)?;
    if let Some(receipt) = receipt {
        validate_checkpoint_receipt(
            &checkpoint,
            &transaction,
            receipt,
            &receipt.finalized_hash,
            receipt.finalized_height,
            receipt.finalized_height,
        )?;
    }
    Ok(checkpoint)
}

fn validate_checkpoint(
    checkpoint: &V2DeploymentCheckpoint,
    attempt: &SubmissionAttempt,
) -> anyhow::Result<()> {
    let transaction = attempt.transaction();
    ensure!(
        checkpoint.version == 1
            && checkpoint.target_ttl > 0
            && canonical_sha256(&checkpoint.attempt_id)
            && canonical_sha256(&checkpoint.transaction_id)
            && canonical_sha256(&checkpoint.contract_address)
            && canonical_sha256(&checkpoint.genesis)
            && canonical_sha256(&checkpoint.journal_digest)
            && canonical_sha256(&checkpoint.attempt_immutable_sha256)
            && canonical_sha256(&checkpoint.expected_state_sha256)
            && checkpoint.journal_kind == DIAGNOSTIC_JOURNAL_KIND,
        "V2 private checkpoint metadata is invalid"
    );
    ensure!(
        transaction.event() == ContractEvent::Deploy
            && checkpoint.attempt_id == attempt.record().identity().attempt_id
            && checkpoint.transaction_id == transaction.transaction_id()
            && checkpoint.contract_address == transaction.contract_address()
            && checkpoint.network_id == transaction.policy().network_id
            && checkpoint.genesis == transaction.policy().genesis
            && checkpoint.journal_digest == attempt.record().identity().journal_digest
            && checkpoint.attempt_immutable_sha256 == attempt.record().immutable_digest()?
            && checkpoint.expected_state_sha256
                == hex::encode(Sha256::digest(transaction.expected_state())),
        "V2 checkpoint does not match its bound deployment attempt"
    );
    let journal: Json = serde_json::from_slice(attempt.record().journal_bytes())?;
    ensure!(
        journal["contractAddress"] == transaction.contract_address()
            && journal["entrypoint"] == "begin"
            && journal["writes"]
                .as_object()
                .is_some_and(|writes| writes.is_empty()),
        "V2 diagnostic deployment journal is not the expected empty begin journal"
    );
    match checkpoint.phase {
        V2CheckpointPhase::Prepared => ensure!(
            checkpoint.receipt_inclusion_sha256.is_none()
                && checkpoint.finalized_height.is_none()
                && checkpoint.finalized_hash.is_none(),
            "prepared V2 checkpoint unexpectedly includes a receipt"
        ),
        V2CheckpointPhase::Committed => {
            ensure!(
                attempt.record().phase() == crate::lifecycle::Phase::Committed,
                "committed V2 checkpoint lacks a committed attempt record"
            );
            let receipt_inclusion_sha256 = checkpoint
                .receipt_inclusion_sha256
                .as_deref()
                .context("committed V2 checkpoint has no inclusion digest")?;
            let finalized_height = checkpoint
                .finalized_height
                .context("committed V2 checkpoint has no finalized height")?;
            let finalized_hash = checkpoint
                .finalized_hash
                .as_deref()
                .context("committed V2 checkpoint has no finality hash")?;
            ensure!(
                canonical_sha256(receipt_inclusion_sha256)
                    && finalized_height > transaction.after_height()
                    && canonical_sha256(finalized_hash),
                "V2 committed checkpoint receipt digest or finality is invalid"
            );
        }
    }
    Ok(())
}

fn validate_checkpoint_receipt(
    checkpoint: &V2DeploymentCheckpoint,
    transaction: &BoundTransaction,
    receipt: &FinalizedReceipt,
    canonical_anchor_hash: &str,
    canonical_anchor_height: u64,
    current_finalized_height: u64,
) -> anyhow::Result<()> {
    ensure!(
        checkpoint.phase == V2CheckpointPhase::Committed,
        "V2 receipt requires a committed deployment checkpoint"
    );
    transaction.check_receipt(receipt)?;
    let receipt_inclusion_sha256 = checkpoint
        .receipt_inclusion_sha256
        .as_deref()
        .context("committed V2 checkpoint has no inclusion digest")?;
    let anchor_hash = checkpoint
        .finalized_hash
        .as_deref()
        .context("committed V2 checkpoint has no finality hash")?;
    let anchor_height = checkpoint
        .finalized_height
        .context("committed V2 checkpoint has no finalized height")?;
    let actual_receipt_inclusion_sha256 = finalized_receipt_inclusion_sha256(receipt)?;
    ensure!(
        receipt_inclusion_sha256 == actual_receipt_inclusion_sha256.as_str()
            && receipt.height <= anchor_height
            && anchor_height == canonical_anchor_height
            && anchor_hash == canonical_anchor_hash
            && canonical_sha256(canonical_anchor_hash)
            && canonical_sha256(anchor_hash)
            && anchor_height <= receipt.finalized_height
            && receipt.finalized_height <= current_finalized_height,
        "V2 checkpoint differs from the verified deployment inclusion or finality anchor"
    );
    Ok(())
}

fn checkpoint_root() -> anyhow::Result<PathBuf> {
    let root = env::var_os("NOCTIUM_V2_DEPLOYMENT_CHECKPOINT_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .ancestors()
                .nth(4)
                .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")))
                .join("build/experiments/target330-v2-funded/private")
        });
    ensure!(
        root.is_absolute(),
        "V2 checkpoint directory must be absolute"
    );
    Ok(root)
}

#[cfg(unix)]
fn verify_private_checkpoint_directory(root: &Path) -> anyhow::Result<()> {
    use std::os::unix::fs::PermissionsExt;

    let metadata = fs::symlink_metadata(root)?;
    ensure!(
        metadata.file_type().is_dir() && metadata.permissions().mode() & 0o777 == 0o700,
        "V2 checkpoint directory must be a private mode0700 directory"
    );
    Ok(())
}

#[cfg(not(unix))]
fn verify_private_checkpoint_directory(_: &Path) -> anyhow::Result<()> {
    anyhow::bail!("V2 private checkpoints require Unix filesystem permissions")
}

fn checkpoint_filename(checkpoint: &V2DeploymentCheckpoint) -> String {
    let phase = match checkpoint.phase {
        V2CheckpointPhase::Prepared => "prepared",
        V2CheckpointPhase::Committed => "committed",
    };
    format!("v2-deployment-{}-{phase}.json", checkpoint.attempt_id)
}

#[cfg(unix)]
fn write_private_checkpoint(
    root: &Path,
    checkpoint: &V2DeploymentCheckpoint,
) -> anyhow::Result<PathBuf> {
    use std::os::unix::fs::OpenOptionsExt;

    verify_private_checkpoint_directory(root)?;
    let path = root.join(checkpoint_filename(checkpoint));
    let temporary = root.join(format!(
        ".v2-checkpoint-{}-{}.tmp",
        std::process::id(),
        rand::random::<u64>()
    ));
    let encoded = Zeroizing::new(serde_json::to_vec(checkpoint)?);
    let mut options = OpenOptions::new();
    options
        .write(true)
        .create_new(true)
        .mode(0o600)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    let mut file = options.open(&temporary)?;
    let result = (|| -> anyhow::Result<()> {
        use std::os::unix::fs::PermissionsExt;
        let metadata = file.metadata()?;
        ensure!(
            metadata.file_type().is_file() && metadata.permissions().mode() & 0o777 == 0o600,
            "V2 checkpoint temporary file must be mode0600"
        );
        ensure!(
            encoded.len() <= PRIVATE_CHECKPOINT_LIMIT,
            "V2 checkpoint exceeds its size limit"
        );
        file.write_all(&encoded)?;
        file.sync_all()?;
        fs::hard_link(&temporary, &path)?;
        Ok(())
    })();
    drop(file);
    let _ = fs::remove_file(&temporary);
    result?;
    File::open(root)?.sync_all()?;
    Ok(path)
}

#[cfg(not(unix))]
fn write_private_checkpoint(_: &Path, _: &V2DeploymentCheckpoint) -> anyhow::Result<PathBuf> {
    anyhow::bail!("V2 private checkpoints require Unix filesystem permissions")
}

#[cfg(unix)]
fn read_private_checkpoint(
    root: &Path,
    attempt_id: &str,
) -> anyhow::Result<V2DeploymentCheckpoint> {
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};

    verify_private_checkpoint_directory(root)?;
    ensure!(
        canonical_sha256(attempt_id),
        "V2 checkpoint attempt id is invalid"
    );
    let committed = root.join(format!("v2-deployment-{attempt_id}-committed.json"));
    let prepared = root.join(format!("v2-deployment-{attempt_id}-prepared.json"));
    let path = if committed.exists() {
        committed
    } else {
        prepared
    };
    let mut options = OpenOptions::new();
    options
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    let mut file = options.open(&path)?;
    let metadata = file.metadata()?;
    ensure!(
        metadata.file_type().is_file() && metadata.permissions().mode() & 0o777 == 0o600,
        "V2 checkpoint file must be a private mode0600 regular file"
    );
    let mut bytes = Zeroizing::new(Vec::new());
    Read::by_ref(&mut file)
        .take(PRIVATE_CHECKPOINT_LIMIT as u64 + 1)
        .read_to_end(&mut bytes)?;
    ensure!(
        bytes.len() <= PRIVATE_CHECKPOINT_LIMIT,
        "V2 checkpoint exceeds its size limit"
    );
    let checkpoint: V2DeploymentCheckpoint = serde_json::from_slice(&bytes)?;
    ensure!(
        checkpoint.attempt_id == attempt_id,
        "V2 checkpoint attempt id differs from its file name"
    );
    Ok(checkpoint)
}

#[cfg(not(unix))]
fn read_private_checkpoint(_: &Path, _: &str) -> anyhow::Result<V2DeploymentCheckpoint> {
    anyhow::bail!("V2 private checkpoints require Unix filesystem permissions")
}

/// This adapter sends the same SCALE payload as the local continuation server `/prove` API.
/// The supplied endpoint must use loopback so witness material stays on the local host.
struct LoopbackProofServer {
    client: reqwest::blocking::Client,
    endpoint: reqwest::Url,
}

fn validated_loopback_endpoint(raw: &str) -> anyhow::Result<reqwest::Url> {
    let endpoint = reqwest::Url::parse(raw)?;
    ensure!(
        endpoint.scheme() == "http",
        "V2 proof server must use loopback HTTP"
    );
    ensure!(
        matches!(endpoint.host_str(), Some("127.0.0.1" | "[::1]" | "::1")),
        "V2 proof server endpoint must be loopback"
    );
    ensure!(
        endpoint.port().is_some_and(|port| port != 0)
            && endpoint.username().is_empty()
            && endpoint.password().is_none()
            && endpoint.path() == "/"
            && endpoint.query().is_none()
            && endpoint.fragment().is_none(),
        "V2 proof server endpoint must be an origin without credentials or path"
    );
    Ok(endpoint)
}

impl LoopbackProofServer {
    fn new() -> anyhow::Result<Self> {
        let endpoint = validated_loopback_endpoint(&setting("NOCTIUM_V2_PROOF_SERVER_URL")?)?;
        Ok(Self {
            client: reqwest::blocking::Client::builder()
                .no_proxy()
                .redirect(reqwest::redirect::Policy::none())
                .timeout(Duration::from_secs(120))
                .build()?,
            endpoint,
        })
    }

    fn url(&self, route: &str) -> anyhow::Result<reqwest::Url> {
        Ok(self.endpoint.join(route)?)
    }

    fn post_bounded(
        &self,
        route: &str,
        payload: Vec<u8>,
        response_limit: usize,
    ) -> anyhow::Result<(reqwest::StatusCode, Vec<u8>)> {
        ensure!(
            response_limit > 0 && response_limit <= PROOF_RESPONSE_LIMIT,
            "V2 proof server response limit is out of bounds"
        );
        let response = self
            .client
            .post(self.url(route)?)
            .header(reqwest::header::CONTENT_TYPE, "application/octet-stream")
            .body(payload)
            .send()
            .with_context(|| format!("V2 proof server {route} request failed"))?;
        let status = response.status();
        ensure!(
            response
                .content_length()
                .is_none_or(|length| length <= response_limit as u64),
            "V2 proof server {route} response exceeds its declared limit"
        );
        let mut bytes = Vec::new();
        response
            .take(response_limit as u64 + 1)
            .read_to_end(&mut bytes)
            .with_context(|| format!("V2 proof server {route} response read failed"))?;
        ensure!(
            bytes.len() <= response_limit,
            "V2 proof server {route} response exceeds its limit"
        );
        Ok((status, bytes))
    }

    fn prove_payload(
        &self,
        payload: Vec<u8>,
        response_limit: usize,
    ) -> std::result::Result<(reqwest::StatusCode, Vec<u8>), ServiceError> {
        if payload.is_empty() || response_limit == 0 || response_limit > PROOF_RESPONSE_LIMIT {
            eprintln!("V2_PROOF_CLIENT phase=validate result=error class=request_bounds");
            return Err(ServiceError);
        }
        let url = self.url("prove").map_err(|_| {
            eprintln!("V2_PROOF_CLIENT phase=url result=error class=invalid_route");
            ServiceError
        })?;
        let response = self
            .client
            .post(url)
            .header(reqwest::header::CONTENT_TYPE, "application/octet-stream")
            .body(payload)
            .send()
            .map_err(|_| {
                eprintln!("V2_PROOF_CLIENT phase=http result=error class=transport");
                ServiceError
            })?;
        let status = response.status();
        eprintln!("V2_PROOF_CLIENT phase=http status_code={}", status.as_u16());
        if !status.is_success() {
            eprintln!("V2_PROOF_CLIENT phase=http result=error class=status");
            return Err(ServiceError);
        }
        if response
            .content_length()
            .is_some_and(|length| length > response_limit as u64)
        {
            eprintln!("V2_PROOF_CLIENT phase=response result=error class=declared_size");
            return Err(ServiceError);
        }
        let mut bytes = Vec::new();
        response
            .take(response_limit as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|_| {
                eprintln!("V2_PROOF_CLIENT phase=response result=error class=read");
                ServiceError
            })?;
        if bytes.is_empty() || bytes.len() > response_limit {
            eprintln!("V2_PROOF_CLIENT phase=response result=error class=size");
            return Err(ServiceError);
        }
        eprintln!(
            "V2_PROOF_CLIENT phase=response result=ok status_code={} response_bytes={}",
            status.as_u16(),
            bytes.len()
        );
        Ok((status, bytes))
    }

    /// `/k` must parse the exact authenticated circuit and report its K before use.
    fn preflight(&self, circuit: &[u8], expected_k: u8) -> anyhow::Result<()> {
        let ir = IrSource::load(circuit)?;
        ensure!(
            ir.k() == expected_k,
            "V2 stage circuit K changed after verification"
        );
        let mut tagged_ir = Vec::new();
        serialize::tagged_serialize(&ir, &mut tagged_ir)?;
        let (status, bytes) = self.post_bounded("k", tagged_ir, PREFLIGHT_RESPONSE_LIMIT)?;
        ensure!(
            status.is_success(),
            "proof server rejected the V2 continuation circuit"
        );
        ensure!(
            !bytes.is_empty() && bytes.len() <= PREFLIGHT_RESPONSE_LIMIT,
            "invalid proof server K preflight response length"
        );
        let reported_k: u8 = std::str::from_utf8(&bytes)?
            .trim()
            .parse()
            .context("proof server K preflight response is not a decimal K")?;
        ensure!(
            reported_k == expected_k,
            "proof server K differs from the authenticated stage circuit"
        );
        eprintln!(
            "V2_PROOF_PREFLIGHT route=k http_status={} response_bytes={} reported_k={}",
            status.as_u16(),
            bytes.len(),
            reported_k
        );
        Ok(())
    }
}

impl ProofService for LoopbackProofServer {
    async fn prove(&self, request: ProofRequest<'_>) -> std::result::Result<Vec<u8>, ServiceError> {
        let payload = request.private_wire_payload().map_err(|_| {
            eprintln!("V2_PROOF_CLIENT phase=serialize result=error class=encoding");
            ServiceError
        })?;
        eprintln!(
            "V2_PROOF_CLIENT phase=serialize result=ok request_bytes={}",
            payload.len()
        );
        let (_, bytes) = self.prove_payload(payload.to_vec(), request.max_response_bytes)?;
        Ok(bytes)
    }
}

fn setting(name: &str) -> anyhow::Result<String> {
    env::var(name).with_context(|| format!("missing {name}"))
}

fn bytes_json(bytes: &[u8]) -> Json {
    json!({"kind":"bytes", "values":bytes})
}

fn set_bytes_json_byte(value: &mut Json, index: usize, byte: u8) -> anyhow::Result<()> {
    ensure!(
        value.get("kind").and_then(Json::as_str) == Some("bytes"),
        "V2 negative input is not bytes"
    );
    let values = value
        .get_mut("values")
        .and_then(Json::as_array_mut)
        .context("V2 negative byte input has no values")?;
    let slot = values
        .get_mut(index)
        .context("V2 negative byte index is out of range")?;
    *slot = Json::from(byte);
    Ok(())
}

fn assert_rejected_without_state_change(
    current: &Option<crate::proof::CurrentStateContext>,
    before: &ChargedState<Db>,
    rejected: bool,
    label: &str,
) -> anyhow::Result<()> {
    ensure!(rejected, "V2 invalid {label} call prepared successfully");
    let current = current
        .as_ref()
        .with_context(|| format!("V2 invalid {label} call consumed the current-state token"))?;
    ensure!(
        current.data_for_test() == before,
        "V2 invalid {label} call changed current state"
    );
    Ok(())
}

fn dust_wallet_balance(
    funded: &FundedLedgerTest,
    snapshot: &crate::client::Snapshot,
) -> anyhow::Result<u128> {
    let cache = funded.node.cache.borrow();
    let cache = cache
        .as_ref()
        .context("V2 node has no retained DUST wallet state")?;
    Ok(cache.dust.wallet_balance(snapshot.block.tblock))
}

fn signed_dust_spend(
    bound: &crate::client::BoundTransaction,
    receipt: &crate::client::FinalizedReceipt,
) -> anyhow::Result<u128> {
    bound.check_receipt(receipt)?;
    let transaction: crate::funding::SealedTransaction = native_decode(bound.bytes())?;
    let ledger::structure::Transaction::Standard(transaction) = transaction else {
        anyhow::bail!("V2 finalized transaction is not a standard transaction")
    };
    let spent = transaction.intents.iter().try_fold(0u128, |total, item| {
        item.1.dust_actions.as_ref().map_or(Ok(total), |dust| {
            dust.spends.iter_deref().try_fold(total, |sum, spend| {
                sum.checked_add(spend.v_fee)
                    .context("V2 signed DUST spend overflow")
            })
        })
    })?;
    ensure!(
        spent > 0,
        "V2 finalized transaction has no signed DUST spend"
    );
    ensure!(
        spent <= bound.policy().max_dust,
        "V2 signed DUST spend exceeds the transaction policy"
    );
    Ok(spent)
}

fn projected_dust_reserve(
    signed_stage_spend: u128,
    remaining_transactions: u128,
) -> anyhow::Result<u128> {
    ensure!(
        signed_stage_spend > 0,
        "V2 signed stage DUST spend must be positive"
    );
    signed_stage_spend
        .checked_mul(remaining_transactions)
        .and_then(|required| required.checked_mul(2))
        .context("V2 projected DUST reserve overflow")
}

fn ensure_dust_reserve(
    available_specks: u128,
    signed_stage_spend: u128,
    remaining_transactions: u128,
) -> anyhow::Result<u128> {
    let required = projected_dust_reserve(signed_stage_spend, remaining_transactions)?;
    ensure!(
        available_specks >= required,
        "V2 remaining DUST balance is below twice the measured first-stage run rate"
    );
    Ok(required)
}

#[test]
fn v2_dust_projection_uses_signed_spend_when_wallet_balance_changes() {
    let signed_spend = 7u128;
    let remaining_transactions = 3u128;
    let required = 42u128;
    let wallet_balance_before_stage = 100u128;
    let wallet_balance_after_generation = 125u128;
    let wallet_balance_after_decay = 90u128;

    assert!(wallet_balance_after_generation > wallet_balance_before_stage);
    assert_eq!(
        ensure_dust_reserve(
            wallet_balance_after_generation,
            signed_spend,
            remaining_transactions
        )
        .unwrap(),
        required,
        "DUST generation must not change the signed-spend projection"
    );

    assert!(wallet_balance_after_decay < wallet_balance_before_stage);
    assert_eq!(
        ensure_dust_reserve(
            wallet_balance_after_decay,
            signed_spend,
            remaining_transactions
        )
        .unwrap(),
        required,
        "DUST decay must not change the signed-spend projection"
    );

    assert!(
        ensure_dust_reserve(required - 1, signed_spend, remaining_transactions).is_err(),
        "available DUST reserve below the signed-spend projection must reject"
    );
}

#[cfg(unix)]
fn synthetic_deployment_bound(nonce_byte: u8) -> anyhow::Result<BoundTransaction> {
    use base_crypto::{hash::HashOutput, time::Timestamp};
    use ledger::structure::{ContractAction, ContractDeploy, Intent};
    let mut rng = StdRng::from_seed([7; 32]);
    let initial_state = ContractState::<Db>::default();
    let deploy = ContractDeploy {
        initial_state: initial_state.clone(),
        nonce: HashOutput([nonce_byte; 32]),
    };
    let contract: crate::proof::ProvedNativeIntent = Intent {
        actions: vec![ContractAction::Deploy(storage::arena::Sp::new(deploy))].into(),
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        dust_actions: None,
        binding_commitment: rng.r#gen(),
        ttl: Timestamp::from_secs(2_000_000_000),
    };
    let sealed =
        crate::funding::one_intent("undeployed", crate::funding::CONTRACT_SEGMENT, contract)
            .seal(rng);
    let mut transaction_bytes = Vec::new();
    serialize::tagged_serialize(&sealed, &mut transaction_bytes)?;
    let mut state_bytes = Vec::new();
    serialize::tagged_serialize(&initial_state, &mut state_bytes)?;
    let policy = crate::client::NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 2_001_100,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    };
    let reference = crate::client::PublicTransactionReference::from_bytes(
        policy,
        &transaction_bytes,
        20,
        &state_bytes,
    )?;
    reference
        .development_submission_view()
        .map_err(|_| anyhow::anyhow!("test deployment reference was rejected"))
}

fn synthetic_deployment_receipt(transaction: &BoundTransaction) -> FinalizedReceipt {
    let policy = transaction.policy();
    let height = transaction.after_height() + 1;
    FinalizedReceipt {
        chain: crate::client::ChainIdentity {
            network_id: policy.network_id.clone(),
            genesis: policy.genesis.clone(),
            spec_version: policy.spec_version,
            transaction_version: policy.transaction_version,
            profile: policy.profile.clone(),
        },
        block_hash: "a".repeat(64),
        height,
        finalized_hash: "b".repeat(64),
        finalized_height: height + 1,
        extrinsic_hash: "c".repeat(64),
        extrinsic_index: 0,
        transaction_id: transaction.transaction_id().into(),
        intent_id: transaction.intent_id().into(),
        contract_address: transaction.contract_address().into(),
        event: ContractEvent::Deploy,
        contract_state: transaction.expected_state().to_vec(),
        secondary_states: transaction.secondary_states().clone(),
    }
}

#[cfg(unix)]
#[test]
fn v2_private_deployment_checkpoint_round_trips_and_rejects_mismatches() -> anyhow::Result<()> {
    use std::os::unix::fs::PermissionsExt;

    let root = std::env::temp_dir().join(format!(
        "noctium-v2-checkpoint-{}-{}",
        std::process::id(),
        rand::random::<u64>()
    ));
    let result = (|| -> anyhow::Result<()> {
        let store = crate::localnet::journal::DirectoryJournal::new(
            &root.join("deployment-journal"),
            Duration::from_secs(2),
        )
        .map_err(|_| anyhow::anyhow!("test deployment journal is unavailable"))?;
        verify_private_checkpoint_directory(&root)?;
        let base_revision = store
            .revision(DEPLOYMENT_JOURNAL_NAMESPACE)
            .map_err(|_| anyhow::anyhow!("test deployment journal revision is unavailable"))?;
        let bound = synthetic_deployment_bound(3)?;
        let attempt_id = deployment_attempt_id(&bound);
        let address = bound.contract_address().to_owned();
        let mut runtime = empty_deployment_runtime(&attempt_id, &address, base_revision.clone())?;
        let attempt = SubmissionAttempt::new(bound, &attempt_id, &mut runtime)?;
        let ack = block_on(store.persist(attempt.record(), None))
            .map_err(|_| anyhow::anyhow!("test recovery record was not retained"))?;
        ensure!(ack.revision == 1, "test recovery record revision changed");
        let recovered = block_on(SubmissionAttempt::recover(&store, &attempt_id))?;
        ensure!(
            recovered.record().identity().attempt_id == attempt_id
                && recovered.transaction().transaction_id()
                    == attempt.record().identity().transaction_id,
            "recovered deployment attempt identity changed"
        );

        let checkpoint = checkpoint_for_attempt(&recovered, 1_234, None)?;
        let path = write_private_checkpoint(&root, &checkpoint)?;
        ensure!(
            fs::symlink_metadata(path)?.permissions().mode() & 0o777 == 0o600,
            "V2 checkpoint file mode is not 0600"
        );
        let loaded = read_private_checkpoint(&root, &attempt_id)?;
        validate_checkpoint(&loaded, &recovered)?;
        ensure!(
            loaded.phase == V2CheckpointPhase::Prepared,
            "V2 checkpoint round-trip changed its phase"
        );

        let transaction = recovered.transaction();
        let receipt = synthetic_deployment_receipt(&transaction);
        let mut committed = checkpoint_for_attempt(&recovered, 1_234, None)?;
        committed.phase = V2CheckpointPhase::Committed;
        committed.receipt_inclusion_sha256 = Some(finalized_receipt_inclusion_sha256(&receipt)?);
        committed.finalized_height = Some(receipt.finalized_height);
        committed.finalized_hash = Some(receipt.finalized_hash.clone());
        let mut advanced_receipt = receipt.clone();
        advanced_receipt.finalized_height += 10;
        advanced_receipt.finalized_hash = "d".repeat(64);
        validate_checkpoint_receipt(
            &committed,
            &transaction,
            &advanced_receipt,
            &receipt.finalized_hash,
            receipt.finalized_height,
            advanced_receipt.finalized_height,
        )?;

        let mut wrong = committed.clone();
        wrong.receipt_inclusion_sha256 = Some("9".repeat(64));
        ensure!(
            validate_checkpoint_receipt(
                &wrong,
                &transaction,
                &advanced_receipt,
                &receipt.finalized_hash,
                receipt.finalized_height,
                advanced_receipt.finalized_height,
            )
            .is_err(),
            "checkpoint accepted an altered deployment inclusion digest"
        );
        let mut wrong = committed.clone();
        wrong.finalized_height = Some(receipt.finalized_height + 1);
        ensure!(
            validate_checkpoint_receipt(
                &wrong,
                &transaction,
                &advanced_receipt,
                &receipt.finalized_hash,
                receipt.finalized_height,
                advanced_receipt.finalized_height,
            )
            .is_err(),
            "checkpoint accepted an altered canonical anchor height"
        );
        let mut wrong = committed.clone();
        wrong.finalized_hash = Some("8".repeat(64));
        ensure!(
            validate_checkpoint_receipt(
                &wrong,
                &transaction,
                &advanced_receipt,
                &receipt.finalized_hash,
                receipt.finalized_height,
                advanced_receipt.finalized_height,
            )
            .is_err(),
            "checkpoint accepted an altered canonical anchor hash"
        );
        let mut changed_inclusion = advanced_receipt.clone();
        changed_inclusion.block_hash = "9".repeat(64);
        ensure!(
            validate_checkpoint_receipt(
                &committed,
                &transaction,
                &changed_inclusion,
                &receipt.finalized_hash,
                receipt.finalized_height,
                advanced_receipt.finalized_height,
            )
            .is_err(),
            "checkpoint accepted changed deployment inclusion"
        );
        let mut wrong_chain = advanced_receipt.clone();
        wrong_chain.chain.genesis = "f".repeat(64);
        ensure!(
            validate_checkpoint_receipt(
                &committed,
                &transaction,
                &wrong_chain,
                &receipt.finalized_hash,
                receipt.finalized_height,
                advanced_receipt.finalized_height,
            )
            .is_err(),
            "checkpoint accepted a receipt from a different chain"
        );
        ensure!(
            validate_checkpoint_receipt(
                &committed,
                &transaction,
                &advanced_receipt,
                &"e".repeat(64),
                receipt.finalized_height,
                advanced_receipt.finalized_height,
            )
            .is_err(),
            "checkpoint accepted a noncanonical retained finality anchor"
        );

        let mut wrong = checkpoint_for_attempt(&recovered, 1_234, None)?;
        wrong.attempt_id = "f".repeat(64);
        ensure!(
            validate_checkpoint(&wrong, &recovered).is_err(),
            "checkpoint accepted a different attempt id"
        );
        let mut wrong = checkpoint_for_attempt(&recovered, 1_234, None)?;
        wrong.transaction_id = "e".repeat(64);
        ensure!(
            validate_checkpoint(&wrong, &recovered).is_err(),
            "checkpoint accepted a different transaction id"
        );
        let mut wrong = checkpoint_for_attempt(&recovered, 1_234, None)?;
        wrong.journal_digest = "d".repeat(64);
        ensure!(
            validate_checkpoint(&wrong, &recovered).is_err(),
            "checkpoint accepted a different journal digest"
        );
        let mut wrong = checkpoint_for_attempt(&recovered, 1_234, None)?;
        wrong.expected_state_sha256 = "c".repeat(64);
        ensure!(
            validate_checkpoint(&wrong, &recovered).is_err(),
            "checkpoint accepted a different expected deployment state"
        );
        let mut wrong = checkpoint_for_attempt(&recovered, 1_234, None)?;
        wrong.journal_kind = "production_runtime".into();
        ensure!(
            validate_checkpoint(&wrong, &recovered).is_err(),
            "checkpoint accepted a non-diagnostic journal kind"
        );

        let changed_bound = synthetic_deployment_bound(4)?;
        let changed_id = deployment_attempt_id(&changed_bound);
        let mut changed_runtime =
            empty_deployment_runtime(&changed_id, changed_bound.contract_address(), base_revision)?;
        let changed_attempt =
            SubmissionAttempt::new(changed_bound, &changed_id, &mut changed_runtime)?;
        let changed_ack = block_on(store.persist(changed_attempt.record(), None))
            .map_err(|_| anyhow::anyhow!("altered deployment control was not retained"))?;
        ensure!(
            changed_ack.revision == 1,
            "altered control revision changed"
        );
        let changed_recovered = block_on(SubmissionAttempt::recover(&store, &changed_id))?;
        ensure!(
            validate_checkpoint(&loaded, &changed_recovered).is_err(),
            "checkpoint accepted an altered deployment identity"
        );
        Ok(())
    })();
    let _ = fs::remove_dir_all(&root);
    result
}

#[test]
#[ignore = "sends the retained begin fixture to loopback proof endpoints; submits no ledger transaction"]
fn v2_private_begin_fixture_passes_loopback_proof_preflight() -> anyhow::Result<()> {
    let bundle_root = Path::new(&setting("NOCTIUM_PAGED_V2_BUNDLE_DIR")?).to_path_buf();
    let pins: BTreeMap<String, String> =
        serde_json::from_str(&setting("NOCTIUM_PAGED_V2_BUNDLE_MANIFESTS")?)?;
    let begin_bundle = artifacts::verify(&bundle_root.join("begin"), Some(&pins["begin"]))?;
    let begin_circuit = begin_bundle.file(Role::Circuit)?;
    let parsed_circuit = IrSource::load(begin_circuit)?;
    ensure!(
        parsed_circuit.k() == 11,
        "authenticated begin circuit is not K11"
    );

    let proof_server = LoopbackProofServer::new()?;
    proof_server.preflight(begin_circuit, 11)?;

    let cache_root = Path::new(&setting("NOCTIUM_PAGED_V2_PARAMETER_CACHE")?).to_path_buf();
    let cache = ProofCache::new(cache_root.clone(), "https://srs.midnight.network/".parse()?)?;
    let _trusted_parameters = block_on(cache.parameters(11))?;

    let request_bytes = std::fs::read(setting("NOCTIUM_V2_BEGIN_PROVE_REQUEST")?)?;
    ensure!(
        !request_bytes.is_empty() && request_bytes.len() <= 64 * 1024 * 1024,
        "retained begin prove request exceeds the bounded request size"
    );
    let mut request_reader = request_bytes.as_slice();
    let (preimage_versioned, material, binding_input): (
        ProofPreimageVersioned,
        Option<ProvingKeyMaterial>,
        Option<Fr>,
    ) = serialize::tagged_deserialize(&mut request_reader)?;
    ensure!(
        request_reader.is_empty(),
        "retained begin request has trailing bytes"
    );
    ensure!(
        binding_input.is_none(),
        "retained begin request overrides its binding"
    );
    let preimage = match preimage_versioned {
        ProofPreimageVersioned::V2(preimage) => preimage,
        _ => anyhow::bail!("retained begin request uses an unsupported proof version"),
    };
    let material = material.context("retained begin request omitted proof key material")?;
    let request_ir = IrSource::load_ir_from_tagged(std::io::Cursor::new(&material.ir_source[..]))?;
    let request_ir_sha256 = hex::encode(Sha256::digest(&material.ir_source));
    let bundle_ir_sha256 = hex::encode(Sha256::digest(begin_circuit));
    let request_ir_matches_bundle = request_ir == parsed_circuit;
    eprintln!(
        "V2_PROOF_PREFLIGHT fixture_ir_matches_bundle={} request_ir_bytes={} request_ir_sha256={} bundle_ir_bytes={} bundle_ir_sha256={}",
        request_ir_matches_bundle,
        material.ir_source.len(),
        request_ir_sha256,
        begin_circuit.len(),
        bundle_ir_sha256
    );
    ensure!(
        request_ir_matches_bundle,
        "retained begin request IR differs from the authenticated bundle"
    );
    ensure!(
        material.prover_key.as_slice() == begin_bundle.file(Role::ProverKey)?,
        "retained begin prover key differs from the authenticated bundle"
    );
    ensure!(
        material.verifier_key.as_slice() == begin_bundle.file(Role::VerifierKey)?,
        "retained begin verifier key differs from the authenticated bundle"
    );
    let ir = request_ir;
    ensure!(ir.k() == 11, "retained begin key material is not K11");

    let check_payload = {
        let check_request = (
            ProofPreimageVersioned::V2(std::sync::Arc::clone(&preimage)),
            Some(WrappedIr(material.ir_source.clone())),
        );
        let mut bytes = Vec::new();
        serialize::tagged_serialize(&check_request, &mut bytes)?;
        bytes
    };
    let (check_status, check_response) =
        proof_server.post_bounded("check", check_payload, 64 * 1024)?;
    let check_sha256 = hex::encode(Sha256::digest(&check_response));
    eprintln!(
        "V2_PROOF_PREFLIGHT route=check http_status={} response_bytes={} response_sha256={}",
        check_status.as_u16(),
        check_response.len(),
        check_sha256
    );
    ensure!(
        check_status.is_success(),
        "proof server rejected retained begin check"
    );
    let check_activity: Vec<Option<u64>> =
        serialize::tagged_deserialize(check_response.as_slice())?;
    let expected_activity = preimage
        .check(&ir)?
        .into_iter()
        .map(|slot| slot.map(|slot| slot as u64))
        .collect::<Vec<_>>();
    ensure!(
        check_activity == expected_activity,
        "proof server begin check differs from local runtime check"
    );

    let (prove_status, proof_response) = proof_server
        .prove_payload(request_bytes, PROOF_RESPONSE_LIMIT)
        .map_err(|_| anyhow::anyhow!("loopback begin proof preflight failed"))?;
    let proof_sha256 = hex::encode(Sha256::digest(&proof_response));
    eprintln!(
        "V2_PROOF_PREFLIGHT route=prove http_status={} response_bytes={} response_sha256={}",
        prove_status.as_u16(),
        proof_response.len(),
        proof_sha256
    );
    ensure!(
        prove_status.is_success(),
        "proof server rejected retained begin proof"
    );
    ensure!(
        !proof_response.is_empty() && proof_response.len() <= PROOF_RESPONSE_LIMIT,
        "proof server begin response exceeds its bound"
    );

    let versioned_proof: ProofVersioned = serialize::tagged_deserialize(proof_response.as_slice())?;
    let proof = match versioned_proof {
        ProofVersioned::V2(proof) => proof,
        _ => anyhow::bail!("proof server returned an unsupported proof version"),
    };
    let statement_bytes = std::fs::read(setting("NOCTIUM_V2_BEGIN_STATEMENT")?)?;
    let statement: Vec<Fr> = serialize::tagged_deserialize(statement_bytes.as_slice())?;
    let verifier: VerifierKey = serialize::tagged_deserialize(material.verifier_key.as_slice())?;
    let srs_bytes = std::fs::read(cache_root.join("bls_midnight_2p11"))?;
    let srs_sha256 = hex::encode(Sha256::digest(&srs_bytes));
    ensure!(
        srs_sha256 == "9901589d7956ff58be0d85569b2f455b77b58c3758026ffb5bbe4807000b96d1",
        "proof server K11 SRS differs from the pinned authenticated parameter"
    );
    let verifier_parameters = ParamsVerifier::read(srs_bytes.as_slice())?;
    verifier
        .verify(&verifier_parameters, &proof, statement.iter().copied())
        .map_err(|_| {
            anyhow::anyhow!("retained begin proof failed verifier-key/K11 verification")
        })?;
    eprintln!(
        "V2_PROOF_PREFLIGHT route=prove verification=ok k=11 verifier=authenticated_bundle srs_sha256={}",
        srs_sha256
    );
    Ok(())
}

fn state_value_json(value: crate::Value) -> anyhow::Result<Json> {
    Ok(match value {
        crate::Value::Native(field) => Json::String(crate::field_decimal(field)),
        crate::Value::Bool(value) => Json::Bool(value),
        crate::Value::UInt { number, .. } => Json::String(number.to_string()),
        crate::Value::Bytes(bytes) => bytes_json(&bytes),
        _ => anyhow::bail!("unsupported V2 continuation state value"),
    })
}

fn state_cell_json(
    current: &crate::proof::CurrentStateContext,
    plan: &crate::Plan,
    name: &str,
    ty: &str,
    alignment: &str,
) -> anyhow::Result<Json> {
    let slot = plan
        .state
        .iter()
        .position(|declaration| declaration.name == name)
        .with_context(|| format!("V2 plan lacks state field {name}"))?;
    let StateValue::Array(values) = current.data_for_test().get_ref() else {
        anyhow::bail!("V2 continuation state is not an array")
    };
    let Some(StateValue::Cell(cell)) = values.get(slot) else {
        anyhow::bail!("V2 continuation state field {name} is not a cell")
    };
    state_value_json(crate::decode_state_cell(cell, ty, alignment)?)
}

fn stage_bytes(raw: &[u8], cursor: usize) -> anyhow::Result<&[u8]> {
    ensure!(raw.len() == RAW_LENGTH, "V2 source value is not one MiB");
    ensure!(cursor < STAGE_COUNT, "V2 stage cursor is out of range");
    let start = FINAL_TAIL_LENGTH + (STAGE_COUNT - cursor - 1) * STAGE_WIDTH;
    raw.get(start..start + STAGE_WIDTH)
        .context("V2 stage byte range exceeds source")
}

fn final_tail_pages(raw: &[u8]) -> anyhow::Result<[Vec<u8>; 4]> {
    ensure!(raw.len() == RAW_LENGTH, "V2 source value is not one MiB");
    let pages = (0..4)
        .map(|offset| {
            let mut page = vec![0; PAGE_WIDTH];
            let start = offset * 256;
            page[..256].copy_from_slice(&raw[start..start + 256]);
            page
        })
        .collect::<Vec<_>>();
    pages
        .try_into()
        .map_err(|_| anyhow::anyhow!("V2 final tail page count differs"))
}

fn stage_inputs(
    raw: &[u8],
    cursor: usize,
    owner: &[u8; 32],
    session: &[u8; 32],
    current: &crate::proof::CurrentStateContext,
    plan: &crate::Plan,
) -> anyhow::Result<BTreeMap<String, Json>> {
    let stage = stage_bytes(raw, cursor)?;
    let mut inputs = BTreeMap::from([
        ("ownerArg".into(), bytes_json(owner)),
        ("sessionArg".into(), bytes_json(session)),
        (
            "cursorArg".into(),
            state_cell_json(
                current,
                plan,
                "cursor",
                "UIntRange<18446744073709551616>",
                "field",
            )?,
        ),
        (
            "lengthArg".into(),
            state_cell_json(
                current,
                plan,
                "logicalLength",
                "UIntRange<18446744073709551616>",
                "field",
            )?,
        ),
        (
            "lane0Arg".into(),
            state_cell_json(current, plan, "lane0", "Native", "field")?,
        ),
        (
            "lane1Arg".into(),
            state_cell_json(current, plan, "lane1", "Native", "field")?,
        ),
        (
            "lane2Arg".into(),
            state_cell_json(current, plan, "lane2", "Native", "field")?,
        ),
        (
            "pendingPresentArg".into(),
            state_cell_json(current, plan, "pendingPresent", "Bool", "field")?,
        ),
        (
            "pendingRateArg".into(),
            state_cell_json(current, plan, "pendingRate", "Native", "field")?,
        ),
        (
            "carryArg".into(),
            state_cell_json(current, plan, "rawCarry", "Bytes<30>", "bytes:30")?,
        ),
        (
            "carryLengthArg".into(),
            state_cell_json(current, plan, "carryLength", "UIntRange<256>", "field")?,
        ),
        (
            "rootArg".into(),
            state_cell_json(current, plan, "expectedRoot", "Native", "field")?,
        ),
    ]);
    for (offset, name) in ["chunk0", "chunk1", "chunk2", "chunk3"]
        .into_iter()
        .enumerate()
    {
        let begin = offset * PAGE_WIDTH;
        inputs.insert(name.into(), bytes_json(&stage[begin..begin + PAGE_WIDTH]));
    }
    Ok(inputs)
}

fn synthetic_v2_post_begin_state_config(
    owner: &[u8; 32],
    session: &[u8; 32],
    expected_root: &str,
) -> Json {
    let mut carry = [0u8; 30];
    carry[0] = 1;
    let sponge_fields = 1 + (RAW_LENGTH + 1 + 30) / 31;
    json!({
        "state": {
            "root": {"kind":"opaqueBytes", "values": []},
            "pages": [],
            "published": false,
            "owner": bytes_json(owner),
            "ownerIsContract": false,
            "session": bytes_json(session),
            "cursor": "0",
            "logicalLength": RAW_LENGTH.to_string(),
            "lane0": "0",
            "lane1": "0",
            "lane2": sponge_fields.to_string(),
            "pendingPresent": true,
            "pendingRate": (RAW_LENGTH + 1).to_string(),
            "rawCarry": bytes_json(&carry),
            "carryLength": "1",
            "expectedRoot": expected_root
        }
    })
}

fn verified_v2_bundles(
    bundle_root: &Path,
    pins: &BTreeMap<String, String>,
) -> anyhow::Result<ContractBundleSet> {
    let bundles = ["begin", "stage", "finalize"]
        .into_iter()
        .map(|name| artifacts::verify(&bundle_root.join(name), Some(&pins[name])))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    Ok(ContractBundleSet::new(bundles)?)
}

fn synthetic_v2_target(
    bundle_root: &Path,
    pins: &BTreeMap<String, String>,
    state_config: &Json,
    ttl: u64,
) -> anyhow::Result<WitnessContractTarget> {
    WitnessContractTarget::from_state_config(
        verified_v2_bundles(bundle_root, pins)?,
        &serde_json::to_vec(state_config)?,
        ttl,
        &mut StdRng::seed_from_u64(0x3300_2026_1215_0002),
    )
    .map_err(Into::into)
}

fn admitted_synthetic_deployment_state(
    target: &WitnessContractTarget,
    operation: &str,
) -> anyhow::Result<(ContractState<Db>, crate::proof::CurrentStateContext)> {
    let binding = target.deployment_binding(operation)?;
    let state_bytes = binding.expected_state().to_vec();
    let decoded = native_decode(&state_bytes)?;
    let current =
        binding.admit_committed_state(&state_bytes, &state_bytes, &"a".repeat(64), true)?;
    Ok((decoded, current))
}

fn reject_synthetic_v2_initial_state(
    bundle_root: &Path,
    pins: &BTreeMap<String, String>,
    state_config: &Json,
    ttl: u64,
    label: &str,
) -> anyhow::Result<()> {
    ensure!(
        synthetic_v2_target(bundle_root, pins, state_config, ttl).is_err(),
        "V2 noncanonical synthetic initial state {label} was accepted"
    );
    eprintln!("V2_DEPLOY_INIT_PROBE case={label} result=rejected_at_initialization");
    Ok(())
}

fn reject_synthetic_v2_stage_without_caller(
    target: &WitnessContractTarget,
    stage: &crate::proof::ContractOperationTarget,
    parameters: &crate::proof::TrustedParameters,
    inputs: BTreeMap<String, Json>,
    label: &str,
) -> anyhow::Result<()> {
    let binding = target.deployment_binding("stage")?;
    let state_bytes = binding.expected_state().to_vec();
    let mut current =
        Some(binding.admit_committed_state(&state_bytes, &state_bytes, &"a".repeat(64), true)?);
    let before = current
        .as_ref()
        .context("V2 synthetic stage state token missing")?
        .data_for_test()
        .clone();
    let rejected = stage
        .prepare_call(
            &mut current,
            parameters,
            inputs,
            &mut StdRng::from_entropy(),
        )
        .is_err();
    assert_rejected_without_state_change(&current, &before, rejected, label)?;
    eprintln!("V2_DEPLOY_INIT_PROBE case={label} result=rejected_without_caller");
    Ok(())
}

fn report_v2_candidate_metrics(
    label: &str,
    bound: &BoundTransaction,
    parameters: &ledger::structure::LedgerParameters,
) -> anyhow::Result<()> {
    let transaction: crate::funding::SealedTransaction = native_decode(bound.bytes())?;
    let validation = transaction.validation_cost(&parameters.cost_model);
    let (guaranteed, total) = transaction.application_cost(parameters)?;
    println!(
        "V2_DEPLOY_INIT_PROBE {}",
        json!({
            "candidate": label,
            "result": "prepared",
            "submit": "skipped",
            "transactionBytes": bound.bytes().len(),
            "expectedStateBytes": bound.expected_state().len(),
            "validationCost": format!("{validation:?}"),
            "guaranteedApplicationCost": format!("{guaranteed:?}"),
            "totalApplicationCost": format!("{total:?}")
        })
    );
    Ok(())
}

async fn prepare_v2_deployment_candidate(
    funded: &FundedLedgerTest,
    target: &WitnessContractTarget,
    snapshot: &crate::client::Snapshot,
) -> anyhow::Result<()> {
    use crate::funding::{CONTRACT_SEGMENT, FeePolicy, UnsealedTransaction};

    let (_, proved) = target
        .deployment_intent()
        .prove(
            CONTRACT_SEGMENT,
            builtin_zkir::LocalProvingProvider {
                rng: StdRng::from_entropy(),
                resolver: &funded.dust,
                params: &funded.dust_parameters,
            },
            &snapshot.state.parameters.cost_model.runtime_cost_model,
        )
        .await
        .context("synthetic V2 deployment proof failed")?;
    let policy = &funded.node.policy;
    let funding = DevelopmentFunding::new(
        &funded.node,
        &funded.dust,
        &funded.dust_parameters,
        FeePolicy {
            max_dust: policy.max_dust,
            margin_blocks: 3,
            max_spends: 8,
        },
        StdRng::from_entropy(),
    );
    let approve = |_: &UnsealedTransaction, candidate: &NetworkPolicy| candidate == policy;
    let signer = ExplicitSeal::new(approve, StdRng::from_entropy());
    crate::client::start_v2_prepare_rejection_capture();
    let candidate =
        BoundTransaction::prepare(&proved, policy.clone(), &funded.node, &funding, &signer).await;
    let rejection = crate::client::take_v2_prepare_rejection();
    match candidate {
        Ok(bound) => report_v2_candidate_metrics("deployment", &bound, &snapshot.state.parameters)?,
        Err(crate::client::Error::InvalidTransaction)
            if rejection == Some(crate::client::V2PrepareRejection::OutsideTimeToDismiss) =>
        {
            eprintln!(
                "V2_DEPLOY_INIT_PROBE candidate=deployment result=invalid_transaction reason=outside_time_to_dismiss submit=skipped"
            );
        }
        Err(error) => anyhow::bail!("synthetic V2 deployment candidate failed: {error:?}"),
    }
    Ok(())
}

async fn run_v2_deploy_init_probe(
    funded: &FundedLedgerTest,
    target: WitnessContractTarget,
    stage_parameters: &crate::proof::TrustedParameters,
    plan: &crate::Plan,
    verified_plan: &crate::client::VerifiedV2Plan,
    owner: &base_crypto::schnorr::VerifyingKey,
    address: &UserAddress,
    session: &[u8; 32],
    raw: &[u8],
    expected_root: &str,
    bundle_root: &Path,
    pins: &BTreeMap<String, String>,
    ttl: u64,
) -> anyhow::Result<()> {
    let stage = target.operation("stage", stage_parameters, ttl)?;
    let snapshot = funded.node.sync()?;
    let spend = caller_spend(&snapshot, owner, address)?;
    let (decoded, current_state) = admitted_synthetic_deployment_state(&target, "stage")?;
    verified_plan.validate_decoded_state(&decoded)?;
    let current = Some(current_state);
    let valid_inputs = stage_inputs(
        raw,
        0,
        &address.0.0,
        session,
        current.as_ref().unwrap(),
        plan,
    )?;
    reject_synthetic_v2_stage_without_caller(
        &target,
        &stage,
        stage_parameters,
        valid_inputs.clone(),
        "absent_caller",
    )?;
    snapshot.validate(&funded.node.policy)?;
    let binding = target.deployment_binding("stage")?;
    let state_bytes = binding.expected_state().to_vec();
    let mut current =
        Some(binding.admit_committed_state(&state_bytes, &state_bytes, &"a".repeat(64), true)?);
    let before = current
        .as_ref()
        .context("V2 synthetic stage state token missing")?
        .data_for_test()
        .clone();
    let candidate = stage.prepare_call_with_unshielded_caller(
        &mut current,
        stage_parameters,
        valid_inputs,
        &snapshot,
        &funded.node.policy,
        std::slice::from_ref(&spend),
        &mut StdRng::from_entropy(),
    );
    ensure!(
        matches!(candidate, Err(crate::proof::Error::BindingMismatch)),
        "synthetic first-stage call did not fail at the finalized-state binding boundary"
    );
    ensure!(
        current.is_some() && current.as_ref().unwrap().data_for_test() == &before,
        "failed synthetic first-stage preparation consumed or changed the state token"
    );
    eprintln!(
        "V2_DEPLOY_INIT_PROBE candidate=first_stage result=blocked reason=contract_absent_from_finalized_snapshot submit=skipped"
    );

    let mut noncanonical =
        synthetic_v2_post_begin_state_config(&address.0.0, session, expected_root);
    noncanonical["state"]["cursor"] = Json::String("1".into());
    reject_synthetic_v2_initial_state(
        bundle_root,
        pins,
        &noncanonical,
        ttl,
        "nonzero_initial_cursor",
    )?;
    noncanonical = synthetic_v2_post_begin_state_config(&address.0.0, session, expected_root);
    noncanonical["state"]["pages"] = json!([1]);
    reject_synthetic_v2_initial_state(bundle_root, pins, &noncanonical, ttl, "nonempty_pages")?;
    noncanonical = synthetic_v2_post_begin_state_config(&address.0.0, session, expected_root);
    noncanonical["state"]["published"] = Json::Bool(true);
    reject_synthetic_v2_initial_state(bundle_root, pins, &noncanonical, ttl, "published_marker")?;
    noncanonical = synthetic_v2_post_begin_state_config(&address.0.0, session, expected_root);
    noncanonical["state"]["root"] = json!({"kind":"opaqueBytes", "values":[1]});
    reject_synthetic_v2_initial_state(bundle_root, pins, &noncanonical, ttl, "nonempty_root")?;
    noncanonical = synthetic_v2_post_begin_state_config(&address.0.0, session, expected_root);
    noncanonical["state"]["lane0"] = Json::String("1".into());
    reject_synthetic_v2_initial_state(
        bundle_root,
        pins,
        &noncanonical,
        ttl,
        "altered_initial_sponge",
    )?;

    let mut zero_owner_config =
        synthetic_v2_post_begin_state_config(&address.0.0, session, expected_root);
    zero_owner_config["state"]["owner"] = bytes_json(&[0u8; 32]);
    reject_synthetic_v2_initial_state(bundle_root, pins, &zero_owner_config, ttl, "zero_owner")?;
    let zero_session_config =
        synthetic_v2_post_begin_state_config(&address.0.0, &[0u8; 32], expected_root);
    reject_synthetic_v2_initial_state(
        bundle_root,
        pins,
        &zero_session_config,
        ttl,
        "zero_session",
    )?;

    let mut altered_carry_config =
        synthetic_v2_post_begin_state_config(&address.0.0, session, expected_root);
    altered_carry_config["state"]["rawCarry"] = bytes_json(&[0u8; 30]);
    reject_synthetic_v2_initial_state(
        bundle_root,
        pins,
        &altered_carry_config,
        ttl,
        "altered_initial_carry",
    )?;

    prepare_v2_deployment_candidate(funded, &target, &snapshot).await?;
    println!("V2_DEPLOY_INIT_PROBE complete submit=skipped deployments=0");
    Ok(())
}

fn finalize_inputs(raw: &[u8], expected_root: &str) -> anyhow::Result<BTreeMap<String, Json>> {
    let mut inputs = BTreeMap::new();
    for (offset, chunk) in final_tail_pages(raw)?.into_iter().enumerate() {
        inputs.insert(format!("chunk{offset}"), bytes_json(&chunk));
    }
    inputs.insert("computedRootArg".into(), Json::String(expected_root.into()));
    Ok(inputs)
}

#[test]
fn staged_v2_inputs_reconstruct_the_source_in_readback_order() -> anyhow::Result<()> {
    let mut raw = vec![0; RAW_LENGTH];
    StdRng::seed_from_u64(0x3300_2026_1215_0001).fill_bytes(&mut raw);

    let mut reconstructed = Vec::with_capacity(RAW_LENGTH);
    for page in final_tail_pages(&raw)? {
        assert_eq!(&page[256..], vec![0; PAGE_WIDTH - 256].as_slice());
        reconstructed.extend_from_slice(&page[..256]);
    }
    for cursor in (0..STAGE_COUNT).rev() {
        reconstructed.extend_from_slice(stage_bytes(&raw, cursor)?);
    }
    assert_eq!(reconstructed, raw);
    assert!(stage_bytes(&raw, STAGE_COUNT).is_err());
    Ok(())
}

#[test]
fn v2_proof_server_endpoint_is_loopback_origin_only() -> anyhow::Result<()> {
    let endpoint = validated_loopback_endpoint("http://127.0.0.1:16333")?;
    ensure!(
        endpoint.host_str() == Some("127.0.0.1"),
        "loopback endpoint host changed"
    );
    for invalid in [
        "https://127.0.0.1:16333",
        "http://127.0.0.1",
        "http://example.com:16333",
        "http://localhost:16333",
        "http://127.0.0.1:16333/prove",
        "http://user@127.0.0.1:16333",
        "http://127.0.0.1:16333/?redirect=elsewhere",
    ] {
        ensure!(
            validated_loopback_endpoint(invalid).is_err(),
            "accepted invalid V2 proof server endpoint"
        );
    }
    Ok(())
}

fn caller_spend(
    snapshot: &crate::client::Snapshot,
    owner: &base_crypto::schnorr::VerifyingKey,
    address: &UserAddress,
) -> anyhow::Result<UtxoSpend> {
    let generation = &snapshot.state.dust.generation;
    let utxo = snapshot
        .state
        .utxo
        .utxos
        .iter()
        .map(|entry| entry.0.clone())
        .filter(|utxo| utxo.owner == *address && utxo.type_ == NIGHT && utxo.value > 0)
        .min_by_key(|utxo| {
            (
                generation.night_indices.contains_key(&utxo.initial_nonce()),
                utxo.value,
            )
        })
        .context("development caller has no spendable NIGHT outpoint")?;
    Ok(UtxoSpend {
        value: utxo.value,
        type_: utxo.type_.clone(),
        intent_hash: utxo.intent_hash,
        output_no: utxo.output_no,
        owner: ledger::structure::SignatureVerifyingKey::Schnorr(owner.clone()),
    })
}

fn caller_key() -> anyhow::Result<(SigningKey, base_crypto::schnorr::VerifyingKey, UserAddress)> {
    let mut seed = zeroize::Zeroizing::new([0u8; 32]);
    seed[31] = 1;
    let derivation: bip32::DerivationPath = "m/44'/2400'/0'/0/0".parse()?;
    let private = bip32::XPrv::derive_from_path(&*seed, &derivation)?;
    let key_bytes = zeroize::Zeroizing::new(<[u8; 32]>::from(private.private_key().to_bytes()));
    let secret = base_crypto::schnorr::SigningKey::from_bytes(&*key_bytes)
        .map_err(|error| anyhow::anyhow!("development caller key: {error}"))?;
    let owner = secret.verifying_key();
    let address = UserAddress::from(owner.clone());
    Ok((SigningKey::Schnorr(secret), owner, address))
}

fn deployment_attempt_id(bound: &BoundTransaction) -> String {
    let mut digest = Sha256::new();
    digest.update(b"noctium.v2-deployment-attempt.v1\0");
    digest.update(bound.transaction_id().as_bytes());
    digest.update(bound.after_height().to_le_bytes());
    hex::encode(digest.finalize())
}

fn empty_deployment_runtime(
    attempt_id: &str,
    address: &str,
    base_revision: String,
) -> anyhow::Result<crate::host::Runtime> {
    let context = serde_json::from_value(json!({
        "protocolVersion": 1,
        "namespace": DEPLOYMENT_JOURNAL_NAMESPACE,
        "baseRevision": base_revision,
        "attemptId": attempt_id,
        "capabilities": [{
            "id": "store",
            "namespace": DEPLOYMENT_JOURNAL_NAMESPACE,
            "keyPrefix": "claims/",
            "operations": [crate::host::CAS]
        }],
        "operations": [],
        "providers": [],
        "commitCapability": "store"
    }))?;
    let mut runtime = crate::host::Runtime::new(
        context,
        &BTreeMap::new(),
        address.to_owned(),
        "begin".into(),
    )?;
    runtime.execution_finished(true)?;
    Ok(runtime)
}

async fn deploy_v2_with_checkpoint(
    funded: &FundedLedgerTest,
    target: WitnessContractTarget,
    operation: &str,
    target_ttl: u64,
) -> anyhow::Result<
    Option<(
        WitnessContractTarget,
        crate::proof::CurrentStateContext,
        FinalizedReceipt,
    )>,
> {
    use crate::funding::{CONTRACT_SEGMENT, FeePolicy, UnsealedTransaction};

    ensure!(
        operation == "begin",
        "V2 recovery checkpoint expects begin deployment"
    );
    let root = checkpoint_root()?;
    let store = crate::localnet::journal::DirectoryJournal::new(
        &root.join("deployment-journal"),
        Duration::from_secs(2),
    )
    .map_err(|_| anyhow::anyhow!("V2 private deployment journal is unavailable"))?;
    verify_private_checkpoint_directory(&root)?;
    let base_revision = store
        .revision(DEPLOYMENT_JOURNAL_NAMESPACE)
        .map_err(|_| anyhow::anyhow!("V2 private deployment journal revision is unavailable"))?;
    let (_, deployment) = target
        .deployment_intent()
        .prove(
            CONTRACT_SEGMENT,
            builtin_zkir::LocalProvingProvider {
                rng: StdRng::from_entropy(),
                resolver: &funded.dust,
                params: &funded.dust_parameters,
            },
            &funded
                .node
                .sync()?
                .state
                .parameters
                .cost_model
                .runtime_cost_model,
        )
        .await
        .map_err(|_| anyhow::anyhow!("V2 deployment proof failed"))?;
    let policy = &funded.node.policy;
    let funding = DevelopmentFunding::new(
        &funded.node,
        &funded.dust,
        &funded.dust_parameters,
        FeePolicy {
            max_dust: policy.max_dust,
            margin_blocks: 3,
            max_spends: 8,
        },
        StdRng::from_entropy(),
    );
    let approve = |_: &UnsealedTransaction, candidate: &NetworkPolicy| candidate == policy;
    let signer = ExplicitSeal::new(approve, StdRng::from_entropy());
    let bound =
        BoundTransaction::prepare(&deployment, policy.clone(), &funded.node, &funding, &signer)
            .await?;
    let attempt_id = deployment_attempt_id(&bound);
    let address = bound.contract_address().to_owned();
    let mut runtime = empty_deployment_runtime(&attempt_id, &address, base_revision.clone())?;
    let attempt = SubmissionAttempt::new(bound, &attempt_id, &mut runtime)?;
    ensure!(
        attempt.record().phase() == crate::lifecycle::Phase::Prepared,
        "V2 deployment checkpoint did not start in prepared phase"
    );
    let record_bytes = attempt.record().private_bytes()?;
    let record_sha256 = hex::encode(Sha256::digest(&*record_bytes));
    let acknowledgement = store
        .persist(attempt.record(), None)
        .await
        .map_err(|_| anyhow::anyhow!("V2 private deployment record was not retained"))?;
    ensure!(
        acknowledgement.identity.attempt_id == attempt_id
            && acknowledgement.identity.transaction_id == attempt.transaction().transaction_id()
            && acknowledgement.identity.journal_digest
                == attempt.record().identity().journal_digest
            && acknowledgement.record_sha256 == record_sha256
            && acknowledgement.revision == 1,
        "V2 deployment recovery record was not durably retained"
    );
    drop(runtime);
    drop(attempt);

    let prepared_attempt = SubmissionAttempt::recover(&store, &attempt_id).await?;
    let prepared_checkpoint = checkpoint_for_attempt(&prepared_attempt, target_ttl, None)?;
    write_private_checkpoint(&root, &prepared_checkpoint)?;
    eprintln!("V2_RECOVERY_CHECKPOINT phase=prepared journal=diagnostic_only");

    let mut runtime = empty_deployment_runtime(&attempt_id, &address, base_revision)?;
    let mut attempt = SubmissionAttempt::recover(&store, &attempt_id).await?;
    attempt.restore_runtime(&mut runtime)?;
    if env::var_os("NOCTIUM_V2_DEPLOY_PREPARE_ONLY").is_some() {
        eprintln!("V2_RECOVERY_CHECKPOINT submit=skipped mode=prepare_only");
        return Ok(None);
    }
    let bound = attempt.transaction();
    ensure!(
        attempt
            .submit_once(&mut runtime, &funded.node, &store)
            .await?
            != Submission::Rejected,
        "localnet rejected deployment"
    );
    let deadline = Instant::now() + Duration::from_secs(90);
    let receipt = loop {
        if funded.node.finalized_receipt(&bound)?.is_some() {
            match attempt
                .observe_once(&mut runtime, &funded.node, &store)
                .await?
            {
                Some(ObservedReceipt::Full(receipt)) => break receipt,
                Some(ObservedReceipt::Partial(_)) => {
                    anyhow::bail!("V2 deployment unexpectedly produced a partial receipt")
                }
                None => {}
            }
        }
        ensure!(Instant::now() < deadline, "receipt did not finalize");
        std::thread::sleep(Duration::from_millis(500));
    };
    bound.check_receipt(&receipt)?;
    let cas = attempt.commit_private(&mut runtime, &store, 1).await?;
    ensure!(
        cas.committed,
        "V2 diagnostic deployment journal CAS conflicted"
    );
    let committed_checkpoint = checkpoint_for_attempt(&attempt, target_ttl, Some(&receipt))?;
    write_private_checkpoint(&root, &committed_checkpoint)?;
    eprintln!("V2_RECOVERY_CHECKPOINT phase=committed journal=diagnostic_only");

    let mut restore_rng = StdRng::from_entropy();
    let target = target.restore_deployment(&attempt, target_ttl, &mut restore_rng)?;
    ensure!(
        target.contract_address() == bound.contract_address(),
        "restored V2 deployment target address differs from the bound transaction"
    );
    let state = target
        .deployment_binding(operation)?
        .admit_committed_state(
            &receipt.contract_state,
            bound.expected_state(),
            &receipt.finalized_hash,
            true,
        )?;
    Ok(Some((target, state, receipt)))
}

async fn recover_v2_with_checkpoint(
    funded: &FundedLedgerTest,
    target: WitnessContractTarget,
    operation: &str,
    target_ttl: u64,
    attempt_id: &str,
) -> anyhow::Result<(
    WitnessContractTarget,
    crate::proof::CurrentStateContext,
    FinalizedReceipt,
)> {
    ensure!(
        operation == "begin" && target_ttl > 0,
        "V2 recovery only accepts a positive-TTL begin deployment"
    );
    let root = checkpoint_root()?;
    let checkpoint = read_private_checkpoint(&root, attempt_id)?;
    ensure!(
        checkpoint.phase == V2CheckpointPhase::Committed,
        "V2 recovery requires a committed deployment checkpoint"
    );
    let store = crate::localnet::journal::DirectoryJournal::new(
        &root.join("deployment-journal"),
        Duration::from_secs(2),
    )
    .map_err(|_| anyhow::anyhow!("V2 private deployment journal is unavailable"))?;
    let attempt = SubmissionAttempt::recover(&store, attempt_id).await?;
    validate_checkpoint(&checkpoint, &attempt)?;
    let bound = attempt.transaction();
    ensure!(
        bound.policy() == &funded.node.policy,
        "V2 recovered deployment policy differs from the connected node"
    );
    let anchor_height = checkpoint
        .finalized_height
        .context("committed V2 checkpoint has no finalized height")?;
    let canonical_anchor_hash = hash_text(
        &funded
            .node
            .rpc
            .call("chain_getBlockHash", json!([anchor_height]))?,
    )?;
    let anchor_header = funded.node.rpc.call(
        "chain_getHeader",
        json!([format!("0x{canonical_anchor_hash}")]),
    )?;
    let canonical_anchor_height = u64::from_str_radix(
        anchor_header["number"]
            .as_str()
            .context("V2 retained finality anchor header has no height")?
            .trim_start_matches("0x"),
        16,
    )?;
    ensure!(
        canonical_anchor_height == anchor_height,
        "V2 retained finality anchor height differs from its canonical header"
    );
    funded.node.check_runtime(&canonical_anchor_hash)?;
    let receipt = funded
        .node
        .finalized_receipt(&bound)?
        .context("V2 retained deployment has no fresh finalized receipt")?;
    bound.check_receipt(&receipt)?;
    let snapshot = funded.node.sync()?;
    snapshot.validate(bound.policy())?;
    ensure!(
        snapshot.height >= receipt.finalized_height,
        "V2 connected node has not finalized the retained deployment receipt"
    );
    validate_checkpoint_receipt(
        &checkpoint,
        &bound,
        &receipt,
        &canonical_anchor_hash,
        canonical_anchor_height,
        snapshot.height,
    )?;

    let mut restore_rng = StdRng::from_entropy();
    let target = target.restore_deployment(&attempt, target_ttl, &mut restore_rng)?;
    ensure!(
        target.contract_address() == bound.contract_address(),
        "restored V2 deployment target address differs from the retained transaction"
    );
    let state = target
        .deployment_binding(operation)?
        .admit_committed_state(
            &receipt.contract_state,
            bound.expected_state(),
            &receipt.finalized_hash,
            true,
        )?;
    Ok((target, state, receipt))
}

async fn diagnose_begin_before_submit(
    funded: &FundedLedgerTest,
    operation: &crate::proof::ContractOperationTarget,
    parameters: &crate::proof::TrustedParameters,
    current: &mut Option<crate::proof::CurrentStateContext>,
    caller: &SigningKey,
    owner: &base_crypto::schnorr::VerifyingKey,
    address: &UserAddress,
    inputs: BTreeMap<String, Json>,
    proof_server: &LoopbackProofServer,
) -> anyhow::Result<()> {
    use crate::funding::{FeePolicy, UnsealedTransaction};

    let snapshot = funded.node.sync()?;
    let spend = caller_spend(&snapshot, owner, address)?;
    let prepared = operation.prepare_call_with_unshielded_caller(
        current,
        parameters,
        inputs,
        &snapshot,
        &funded.node.policy,
        std::slice::from_ref(&spend),
        &mut StdRng::from_entropy(),
    )?;
    let proved = prepared
        .prove(
            proof_server,
            parameters,
            PROOF_RESPONSE_LIMIT,
            futures::future::pending(),
        )
        .await?;
    let policy = &funded.node.policy;
    let funding = DevelopmentFunding::new(
        &funded.node,
        &funded.dust,
        &funded.dust_parameters,
        FeePolicy {
            max_dust: policy.max_dust,
            margin_blocks: 3,
            max_spends: 8,
        },
        StdRng::from_entropy(),
    );
    let approve = |_: &UnsealedTransaction, candidate: &NetworkPolicy| candidate == policy;
    let signer = ExplicitSeal::new(approve, StdRng::from_entropy());
    crate::client::start_v2_prepare_rejection_capture();
    let ordinary = BoundTransaction::prepare(
        proved.native(),
        policy.clone(),
        &funded.node,
        &funding,
        &signer,
    )
    .await;
    let ordinary_rejection = crate::client::take_v2_prepare_rejection();
    ensure!(
        matches!(ordinary, Err(crate::client::Error::InvalidTransaction))
            && ordinary_rejection == Some(crate::client::V2PrepareRejection::UnexpectedOffer),
        "V2 begin diagnostic ordinary-funding negative control changed"
    );
    eprintln!(
        "V2_BEGIN_DIAGNOSTIC phase=ordinary_funding result=expected_rejection reason=unexpected_offer submit=skipped"
    );
    let signer = signer.with_unshielded_caller_key(caller.clone());
    crate::client::start_v2_prepare_rejection_capture();
    let caller_result = BoundTransaction::prepare_unshielded_caller(
        proved.native(),
        policy.clone(),
        &funded.node,
        &funding,
        &signer,
    )
    .await;
    let caller_rejection = crate::client::take_v2_prepare_rejection();
    match caller_result {
        Ok(bound) => {
            ensure!(
                caller_rejection.is_none(),
                "V2 begin diagnostic retained a stale rejection"
            );
            eprintln!("V2_BEGIN_DIAGNOSTIC phase=bound_prepare result=prepared submit=skipped");
            drop(bound);
        }
        Err(crate::client::Error::InvalidTransaction) => {
            ensure!(
                caller_rejection == Some(crate::client::V2PrepareRejection::OutsideTimeToDismiss),
                "V2 begin diagnostic failed outside the dismissal-time limit"
            );
            eprintln!(
                "V2_BEGIN_DIAGNOSTIC phase=bound_prepare result=invalid_transaction reason=outside_time_to_dismiss submit=skipped"
            );
        }
        Err(_) => anyhow::bail!("V2 begin diagnostic failed outside the expected no-submit cases"),
    }
    Ok(())
}

async fn prove_and_finalize(
    funded: &FundedLedgerTest,
    operation: &crate::proof::ContractOperationTarget,
    parameters: &crate::proof::TrustedParameters,
    current: &mut Option<crate::proof::CurrentStateContext>,
    plan: &crate::Plan,
    verified_plan: &crate::client::VerifiedV2Plan,
    caller: &SigningKey,
    owner: &base_crypto::schnorr::VerifyingKey,
    address: &UserAddress,
    inputs: BTreeMap<String, Json>,
    proof_server: &LoopbackProofServer,
) -> anyhow::Result<(BoundTransaction, FinalizedReceipt)> {
    let snapshot = funded.node.sync()?;
    let spend = caller_spend(&snapshot, owner, address)?;
    let mut rng = StdRng::from_entropy();
    let prepared = operation.prepare_call_with_unshielded_caller(
        current,
        parameters,
        inputs,
        &snapshot,
        &funded.node.policy,
        std::slice::from_ref(&spend),
        &mut rng,
    )?;
    let proved = prepared
        .prove(
            proof_server,
            parameters,
            PROOF_RESPONSE_LIMIT,
            futures::future::pending(),
        )
        .await?;
    let (bound, receipt) = funded
        .finalize_with_funding(proved.native(), TestFunding::Caller(caller.clone()))
        .await?;
    ensure!(
        receipt.event == ContractEvent::Call,
        "V2 operation did not finalize a call"
    );
    ensure!(
        receipt.contract_address == operation.contract_address(),
        "V2 receipt contract address differs"
    );
    let binding = proved
        .contract_binding()
        .context("V2 call omitted its native state binding")?;
    let admitted = binding.admit_committed_state(
        &receipt.contract_state,
        bound.expected_state(),
        &receipt.finalized_hash,
        false,
    )?;
    let state: ContractState<Db> = native_decode(&receipt.contract_state)?;
    verified_plan.validate_decoded_state(&state)?;
    *current = Some(admitted);
    let StateValue::Array(state_values) = state.data.get_ref() else {
        anyhow::bail!("V2 receipt state is not an array")
    };
    ensure!(
        plan.state.len() == state_values.len(),
        "V2 receipt state width differs from its Plan"
    );
    Ok((bound, receipt))
}

#[test]
#[ignore = "full qualification submits 259 transactions; NOCTIUM_V2_DEPLOY_INIT_PROBE_ONLY runs no-submit"]
fn finalizes_full_width_paged_opaque_v2_and_reads_published_bytes() -> anyhow::Result<()> {
    block_on(async {
        let recovery_attempt_id = env::var_os("NOCTIUM_V2_RECOVER_DEPLOYMENT_ATTEMPT_ID")
            .map(|value| {
                value
                    .into_string()
                    .map_err(|_| anyhow::anyhow!("V2 recovery attempt id must be valid UTF-8"))
            })
            .transpose()?;
        let deploy_init_probe_only = env::var_os("NOCTIUM_V2_DEPLOY_INIT_PROBE_ONLY").is_some();
        ensure!(
            !deploy_init_probe_only
                || (env::var_os("NOCTIUM_V2_PREFLIGHT_ONLY").is_none()
                    && env::var_os("NOCTIUM_V2_DEPLOY_PREPARE_ONLY").is_none()),
            "V2 deployment-initialization probe cannot be combined with another prepare mode"
        );
        ensure!(
            recovery_attempt_id.is_none()
                || (env::var_os("NOCTIUM_V2_PREFLIGHT_ONLY").is_none()
                    && env::var_os("NOCTIUM_V2_DEPLOY_PREPARE_ONLY").is_none()
                    && !deploy_init_probe_only),
            "V2 recovery mode cannot be combined with preflight or deployment preparation mode"
        );
        let endpoint = setting("NOCTIUM_PAGED_V2_NODE")?;
        ensure!(
            endpoint == "http://127.0.0.1:19944",
            "V2 qualification requires the pinned loopback development node"
        );
        let bundle_root = Path::new(&setting("NOCTIUM_PAGED_V2_BUNDLE_DIR")?).to_path_buf();
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_PAGED_V2_BUNDLE_MANIFESTS")?)?;
        ensure!(
            pins.len() == 3
                && ["begin", "stage", "finalize"]
                    .iter()
                    .all(|name| pins.get(*name).is_some_and(|pin| {
                        pin.len() == 64 && pin.bytes().all(|byte| byte.is_ascii_hexdigit())
                    })),
            "V2 qualification requires exact begin, stage and finalize manifest pins"
        );
        let bundles = ["begin", "stage", "finalize"]
            .into_iter()
            .map(|name| artifacts::verify(&bundle_root.join(name), Some(&pins[name])))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let circuits = bundles
            .iter()
            .map(|bundle| {
                IrSource::load(bundle.file(Role::Circuit)?)
                    .map(|ir| ir.k())
                    .map_err(anyhow::Error::from)
            })
            .collect::<anyhow::Result<Vec<_>>>()?;
        ensure!(
            circuits[1] == STAGE_CIRCUIT_K,
            "authenticated V2 stage circuit K differs from the continuation profile"
        );

        let proof_server = LoopbackProofServer::new()?;
        proof_server.preflight(bundles[1].file(Role::Circuit)?, STAGE_CIRCUIT_K)?;

        let cache = ProofCache::new(
            setting("NOCTIUM_PAGED_V2_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        if env::var_os("NOCTIUM_V2_PREFLIGHT_ONLY").is_some() {
            let dust = cache
                .dust()
                .await
                .context("V2 preflight failed to load pinned DUST proving material")?;
            cache.parameters(dust.k()).await.with_context(|| {
                format!("V2 preflight failed to load DUST K{} parameters", dust.k())
            })?;
            for (name, k) in [
                ("begin", circuits[0]),
                ("stage", circuits[1]),
                ("finalize", circuits[2]),
            ] {
                cache.parameters(k).await.with_context(|| {
                    format!("V2 preflight failed to load {name} K{k} parameters")
                })?;
            }
        }
        let funded = FundedLedgerTest::connect(&endpoint, &cache)
            .await
            .context("V2 failed to connect the pinned node and load DUST funding state")?;
        let begin_parameters = cache
            .parameters(circuits[0])
            .await
            .context("V2 failed to load begin proving parameters")?;
        let stage_parameters = cache
            .parameters(circuits[1])
            .await
            .context("V2 failed to load stage proving parameters")?;
        let finalize_parameters = cache
            .parameters(circuits[2])
            .await
            .context("V2 failed to load finalize proving parameters")?;
        let start = funded
            .node
            .sync()
            .context("V2 failed to replay the pinned local node to finalized head")?;
        let ttl = start.block.tblock.to_secs() + 1800;
        let (caller, owner, caller_address) = caller_key()?;
        let mut raw = vec![0u8; RAW_LENGTH];
        StdRng::seed_from_u64(0x3300_2026_1215_0001).fill_bytes(&mut raw);
        let expected_root = crate::opaque_paged::transcript(&raw)?;
        let root = crate::field_decimal(expected_root);
        let session = [9u8; 32];
        let mut rng = StdRng::from_entropy();
        let default_state_config = json!({
            "state": {
                "root": {"kind":"opaqueBytes", "values": []},
                "pages": [],
                "published": false,
                "owner": bytes_json(&[0; 32]),
                "ownerIsContract": false,
                "session": bytes_json(&[0; 32]),
                "cursor": "0",
                "logicalLength": "0",
                "lane0": "0",
                "lane1": "0",
                "lane2": "0",
                "pendingPresent": false,
                "pendingRate": "0",
                "rawCarry": bytes_json(&[0; 30]),
                "carryLength": "0",
                "expectedRoot": "0"
            }
        });
        let state_config = if deploy_init_probe_only {
            synthetic_v2_post_begin_state_config(&caller_address.0.0, &session, &root)
        } else {
            default_state_config.clone()
        };
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            &serde_json::to_vec(&state_config)?,
            ttl,
            &mut rng,
        )?;
        let begin_bundle = target.deployment_bundle()?;
        let plan: crate::Plan = serde_json::from_slice(begin_bundle.file(Role::Plan)?)?;
        ensure!(
            plan.entrypoint == "begin" && plan.paged_opaque_v2.len() == 1,
            "authenticated begin Plan lacks the single V2 binding"
        );

        let spendable_night = start
            .state
            .utxo
            .utxos
            .iter()
            .map(|entry| entry.0.clone())
            .filter(|utxo| utxo.owner == caller_address && utxo.type_ == NIGHT && utxo.value > 0)
            .try_fold(0u128, |total, utxo| total.checked_add(utxo.value))
            .context("V2 caller NIGHT balance overflow")?;
        let _first_spend = caller_spend(&start, &owner, &caller_address)?;
        let available_dust_specks = dust_wallet_balance(&funded, &start)?;
        let available_dust_utxos = {
            let cache = funded.node.cache.borrow();
            let cache = cache
                .as_ref()
                .context("V2 node has no retained DUST wallet state")?;
            cache.dust.utxos().count()
        };
        println!(
            "V2_PREFLIGHT {}",
            json!({
                "genesis": start.chain.genesis,
                "runtimeSpecVersion": start.chain.spec_version,
                "runtimeTransactionVersion": start.chain.transaction_version,
                "finalizedHeight": start.height,
                "callerHasSpendableNight": true,
                "callerNightAtomicUnits": spendable_night.to_string(),
                "availableDustSpecks": available_dust_specks.to_string(),
                "availableDustUtxoCount": available_dust_utxos,
                "maxDustPerTransaction": funded.node.policy.max_dust.to_string(),
                "candidateTransactions": STAGE_COUNT + 3,
                "proofServer": proof_server.endpoint.as_str(),
                "circuitK": {
                    "begin": circuits[0],
                    "stage": circuits[1],
                    "finalize": circuits[2],
                },
                "bundleManifestSha256": pins,
            })
        );
        if env::var_os("NOCTIUM_V2_PREFLIGHT_ONLY").is_some() {
            return Ok(());
        }
        if deploy_init_probe_only {
            let address = target.contract_address().to_owned();
            let begin_bundle = target.deployment_bundle()?;
            let verified_plan =
                crate::client::VerifiedV2Plan::from_bundle(begin_bundle, &pins["begin"], &address)?;
            let (decoded, _) = admitted_synthetic_deployment_state(&target, "stage")?;
            verified_plan.validate_decoded_state(&decoded)?;
            run_v2_deploy_init_probe(
                &funded,
                target,
                &stage_parameters,
                &plan,
                &verified_plan,
                &owner,
                &caller_address,
                &session,
                &raw,
                &root,
                &bundle_root,
                &pins,
                ttl,
            )
            .await?;
            return Ok(());
        }

        let (target, deployed_state, deployment) = if let Some(attempt_id) =
            recovery_attempt_id.as_deref()
        {
            eprintln!("V2_RECOVERY_CHECKPOINT mode=retained_attempt");
            recover_v2_with_checkpoint(&funded, target, "begin", ttl, attempt_id).await?
        } else {
            let Some(deployment) = deploy_v2_with_checkpoint(&funded, target, "begin", ttl).await?
            else {
                return Ok(());
            };
            deployment
        };
        let address = target.contract_address().to_owned();
        let begin_bundle = target.deployment_bundle()?;
        let verified_plan =
            crate::client::VerifiedV2Plan::from_bundle(begin_bundle, &pins["begin"], &address)?;
        let begin = target.operation("begin", &begin_parameters, ttl)?;
        let stage = target.operation("stage", &stage_parameters, ttl)?;
        let finalize = target.operation("finalize", &finalize_parameters, ttl)?;
        ensure!(
            deployment.event == ContractEvent::Deploy
                && deployment.contract_address == address
                && deployment.chain.genesis == DEVELOPMENT_GENESIS,
            "V2 deployment receipt identity differs"
        );
        let deployed: ContractState<Db> = native_decode(&deployment.contract_state)?;
        verified_plan.validate_decoded_state(&deployed)?;
        let mut current = Some(deployed_state);
        let previous_height = deployment.height;
        println!(
            "V2_PROGRESS event=deploy finalized_height={}",
            deployment.height
        );

        let begin_inputs = BTreeMap::from([
            ("ownerArg".into(), bytes_json(&caller_address.0.0)),
            ("sessionArg".into(), bytes_json(&session)),
            ("lengthArg".into(), Json::String(RAW_LENGTH.to_string())),
            ("rootArg".into(), Json::String(root.clone())),
        ]);
        if recovery_attempt_id.is_some() {
            diagnose_begin_before_submit(
                &funded,
                &begin,
                &begin_parameters,
                &mut current,
                &caller,
                &owner,
                &caller_address,
                begin_inputs,
                &proof_server,
            )
            .await?;
            return Ok(());
        }
        let (_, begin_receipt) = prove_and_finalize(
            &funded,
            &begin,
            &begin_parameters,
            &mut current,
            &plan,
            &verified_plan,
            &caller,
            &owner,
            &caller_address,
            begin_inputs,
            &proof_server,
        )
        .await?;
        ensure!(
            begin_receipt.height > previous_height,
            "V2 begin did not advance finality"
        );
        println!(
            "V2_PROGRESS event=begin finalized_height={}",
            begin_receipt.height
        );

        let first_stage_snapshot = funded.node.sync()?;
        let first_stage_spend = caller_spend(&first_stage_snapshot, &owner, &caller_address)?;
        let first_stage_context = current
            .as_ref()
            .context("V2 initial stage state token missing")?;
        let valid_first_stage_inputs = stage_inputs(
            &raw,
            0,
            &caller_address.0.0,
            &session,
            first_stage_context,
            &plan,
        )?;
        for (label, name, value) in [
            ("wrong-session", "sessionArg", bytes_json(&[8u8; 32])),
            ("wrong-cursor", "cursorArg", Json::String("1".into())),
        ] {
            let mut invalid_inputs = valid_first_stage_inputs.clone();
            invalid_inputs.insert(name.into(), value);
            let before = current
                .as_ref()
                .context("V2 negative stage state token missing")?
                .data_for_test()
                .clone();
            let prepared = stage.prepare_call_with_unshielded_caller(
                &mut current,
                &stage_parameters,
                invalid_inputs,
                &first_stage_snapshot,
                &funded.node.policy,
                std::slice::from_ref(&first_stage_spend),
                &mut StdRng::from_entropy(),
            );
            assert_rejected_without_state_change(&current, &before, prepared.is_err(), label)?;
        }

        let mut previous_height = begin_receipt.height;
        for cursor in 0..STAGE_COUNT {
            let context = current.as_ref().context("V2 stage state token missing")?;
            let reported_cursor = state_cell_json(
                context,
                &plan,
                "cursor",
                "UIntRange<18446744073709551616>",
                "field",
            )?;
            ensure!(
                reported_cursor == Json::String(cursor.to_string()),
                "V2 stage cursor does not match the finalized receipt"
            );
            let inputs = stage_inputs(&raw, cursor, &caller_address.0.0, &session, context, &plan)?;
            let (bound, receipt) = prove_and_finalize(
                &funded,
                &stage,
                &stage_parameters,
                &mut current,
                &plan,
                &verified_plan,
                &caller,
                &owner,
                &caller_address,
                inputs,
                &proof_server,
            )
            .await
            .with_context(|| format!("V2 stage {cursor} failed"))?;
            ensure!(
                receipt.height > previous_height,
                "V2 stage did not advance finality"
            );
            previous_height = receipt.height;
            if cursor == 0 {
                let after_first_stage = funded.node.sync()?;
                let available_dust = dust_wallet_balance(&funded, &after_first_stage)?;
                let signed_stage_spend = signed_dust_spend(&bound, &receipt)?;
                let remaining_transactions = STAGE_COUNT as u128;
                let projected_dust_reserve = ensure_dust_reserve(
                    available_dust,
                    signed_stage_spend,
                    remaining_transactions,
                )?;
                println!(
                    "V2_PROGRESS event=dust_projection cursor=0 finalized_height={} available_height={} signed_stage_spend_specks={} available_reserve_specks={} remaining_transactions={} doubled_projection_specks={}",
                    receipt.height,
                    after_first_stage.height,
                    signed_stage_spend,
                    available_dust,
                    remaining_transactions,
                    projected_dust_reserve
                );
            }
            println!(
                "V2_PROGRESS event=stage cursor={} finalized_height={}",
                cursor, receipt.height
            );
        }

        let final_inputs = finalize_inputs(&raw, &root)?;
        let final_snapshot = funded.node.sync()?;
        let final_spend = caller_spend(&final_snapshot, &owner, &caller_address)?;
        for (label, name) in [
            ("altered-final-root", "root"),
            ("nonzero-final-tail-padding", "padding"),
        ] {
            let mut invalid_inputs = final_inputs.clone();
            if name == "root" {
                let altered = if root == "0" { "1" } else { "0" };
                invalid_inputs.insert("computedRootArg".into(), Json::String(altered.into()));
            } else {
                set_bytes_json_byte(
                    invalid_inputs
                        .get_mut("chunk0")
                        .context("V2 finalize chunk0 is missing")?,
                    256,
                    1,
                )?;
            }
            let before = current
                .as_ref()
                .context("V2 negative finalize state token missing")?
                .data_for_test()
                .clone();
            let prepared = finalize.prepare_call_with_unshielded_caller(
                &mut current,
                &finalize_parameters,
                invalid_inputs,
                &final_snapshot,
                &funded.node.policy,
                std::slice::from_ref(&final_spend),
                &mut StdRng::from_entropy(),
            );
            assert_rejected_without_state_change(&current, &before, prepared.is_err(), label)?;
        }
        let (_, final_receipt) = prove_and_finalize(
            &funded,
            &finalize,
            &finalize_parameters,
            &mut current,
            &plan,
            &verified_plan,
            &caller,
            &owner,
            &caller_address,
            final_inputs,
            &proof_server,
        )
        .await?;
        ensure!(
            final_receipt.height > previous_height,
            "V2 finalization did not advance finality"
        );
        println!(
            "V2_PROGRESS event=finalize finalized_height={}",
            final_receipt.height
        );
        let receipt_state: ContractState<Db> = native_decode(&final_receipt.contract_state)?;
        verified_plan.validate_decoded_state(&receipt_state)?;

        let fetched = funded
            .node
            .finalized_contract_state_with_v2_plan(&address, &verified_plan)?;
        ensure!(
            fetched.chain.genesis == DEVELOPMENT_GENESIS && fetched.height >= final_receipt.height,
            "V2 fetched state is not at or after the finalized publication"
        );
        let fetched_state: ContractState<Db> = native_decode(&fetched.bytes)?;
        verified_plan.validate_decoded_state(&fetched_state)?;
        ensure!(
            fetched.bytes == final_receipt.contract_state,
            "Plan-gated RPC state differs from the finalize receipt"
        );
        let published = crate::opaque_paged::read_declared(&plan, &fetched_state.data, 0)?
            .context("V2 Plan returned no published OpaqueBytes value")?;
        ensure!(
            published == crate::Value::OpaqueBytes(raw.clone()),
            "fetched V2 bytes differ from the high-entropy source"
        );
        println!(
            "V2_PROGRESS event=fetched_readback height={}",
            fetched.height
        );
        let root_slot = plan
            .state
            .iter()
            .position(|declaration| declaration.name == "root")
            .context("V2 Plan lacks the root cell")?;
        let StateValue::Array(values) = fetched_state.data.get_ref() else {
            anyhow::bail!("V2 fetched state is not an array")
        };
        let Some(StateValue::Cell(root_cell)) = values.get(root_slot) else {
            anyhow::bail!("V2 fetched root is not a cell")
        };
        ensure!(
            crate::decode_state_cell(root_cell, "Native", "field")?
                == crate::Value::Native(expected_root),
            "fetched V2 root differs from the source transcript"
        );

        println!(
            "{}",
            json!({
                "bundleManifestSha256": pins,
                "contractAddress": address,
                "deploymentHeight": deployment.height,
                "beginHeight": begin_receipt.height,
                "stageCount": STAGE_COUNT,
                "lastStageHeight": previous_height,
                "finalizedHeight": final_receipt.height,
                "fetchedHeight": fetched.height,
                "finalizedTransactionCount": STAGE_COUNT + 3,
                "logicalBytes": RAW_LENGTH,
                "logicalBytesSha256": hex::encode(Sha256::digest(&raw)),
                "expectedRoot": root,
                "publishedBytesMatch": true,
                "receiptAndPlanGatedRpcStateMatch": true,
                "proofService": proof_server.endpoint.as_str(),
                "continuationCircuitPreflight": true,
                "negativeControlsPassed": [
                    "wrong-session",
                    "wrong-cursor",
                    "altered-final-root",
                    "nonzero-final-tail-padding"
                ],
            })
        );
        Ok(())
    })
}
