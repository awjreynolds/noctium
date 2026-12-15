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

fn parse_v2_funded_qualification_opt_in(value: Option<&str>) -> anyhow::Result<bool> {
    match value {
        None => Ok(false),
        Some("1") => Ok(true),
        Some(_) => anyhow::bail!("NOCTIUM_V2_ALLOW_FUNDED_QUALIFICATION must be set exactly to 1"),
    }
}

fn v2_funded_qualification_opt_in_from_env() -> anyhow::Result<bool> {
    let value = env::var_os("NOCTIUM_V2_ALLOW_FUNDED_QUALIFICATION")
        .map(|value| {
            value
                .into_string()
                .map_err(|_| anyhow::anyhow!("NOCTIUM_V2_ALLOW_FUNDED_QUALIFICATION must be UTF-8"))
        })
        .transpose()?;
    parse_v2_funded_qualification_opt_in(value.as_deref())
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

fn synthetic_v2_noncanonical_state_config(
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
    initialization: &crate::constructor::PagedOpaqueV2DeploymentInit,
    ttl: u64,
) -> anyhow::Result<WitnessContractTarget> {
    WitnessContractTarget::from_paged_opaque_v2_initialization(
        verified_v2_bundles(bundle_root, pins)?,
        initialization,
        ttl,
        &mut StdRng::seed_from_u64(0x3300_2026_1215_0002),
    )
    .map_err(Into::into)
}

fn synthetic_v2_initialization(
    owner: [u8; 32],
    owner_is_contract: bool,
    session: [u8; 32],
    expected_root: Fr,
) -> crate::constructor::PagedOpaqueV2DeploymentInit {
    crate::constructor::PagedOpaqueV2DeploymentInit {
        owner,
        owner_is_contract,
        session,
        expected_root,
    }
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
        WitnessContractTarget::from_state_config(
            verified_v2_bundles(bundle_root, pins)?,
            &serde_json::to_vec(state_config)?,
            ttl,
            &mut StdRng::seed_from_u64(0x3300_2026_1215_0002),
        )
        .is_err(),
        "V2 raw state configuration {label} was accepted"
    );
    eprintln!("V2_DEPLOY_INIT_PROBE case={label} result=rejected_by_generic_v2_initializer_policy");
    Ok(())
}

fn reject_synthetic_v2_initialization(
    bundle_root: &Path,
    pins: &BTreeMap<String, String>,
    initialization: &crate::constructor::PagedOpaqueV2DeploymentInit,
    ttl: u64,
    label: &str,
) -> anyhow::Result<()> {
    ensure!(
        synthetic_v2_target(bundle_root, pins, initialization, ttl).is_err(),
        "V2 invalid synthetic initialization {label} was accepted"
    );
    eprintln!("V2_DEPLOY_INIT_PROBE case={label} result=rejected_by_typed_initializer");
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

fn reject_synthetic_v2_stage_inputs(
    target: &WitnessContractTarget,
    stage: &crate::proof::ContractOperationTarget,
    parameters: &crate::proof::TrustedParameters,
    snapshot: &crate::client::Snapshot,
    policy: &NetworkPolicy,
    spend: &UtxoSpend,
    inputs: BTreeMap<String, Json>,
    label: &str,
) -> anyhow::Result<()> {
    let (_decoded, state) = admitted_synthetic_deployment_state(target, "stage")?;
    let before = state.data_for_test().clone();
    let mut current = Some(state);
    let result = stage.prepare_call_with_unshielded_caller(
        &mut current,
        parameters,
        inputs,
        snapshot,
        policy,
        std::slice::from_ref(spend),
        &mut StdRng::from_entropy(),
    );
    ensure!(
        matches!(result, Err(crate::proof::Error::InvalidPrivateInput)),
        "V2 reference evaluator did not reject synthetic stage input {label}"
    );
    ensure!(
        current.is_some() && current.as_ref().unwrap().data_for_test() == &before,
        "rejected synthetic stage input {label} consumed or changed current state"
    );
    eprintln!("V2_DEPLOY_INIT_PROBE case={label} result=rejected_by_reference_evaluator");
    Ok(())
}

fn report_v2_candidate_metrics(
    label: &str,
    bound: &BoundTransaction,
    snapshot: &crate::client::Snapshot,
    snapshot_kind: &str,
) -> anyhow::Result<()> {
    ensure!(
        bound.after_height() == snapshot.height,
        "V2 candidate metrics require the preparation snapshot height"
    );
    let transaction: crate::funding::SealedTransaction = native_decode(bound.bytes())?;
    let parameters = &snapshot.state.parameters;
    let serialized_size = transaction.serialized_size() as u64;
    ensure!(
        serialized_size > 0,
        "prepared V2 candidate has an invalid ledger dismissal-size estimate"
    );
    let time_to_dismiss = transaction.time_to_dismiss(parameters)?;
    let allowed_time_to_dismiss = std::cmp::max(
        parameters.limits.time_to_dismiss_per_byte * serialized_size,
        parameters.limits.min_time_to_dismiss,
    );
    ensure!(
        time_to_dismiss <= allowed_time_to_dismiss,
        "prepared V2 candidate exceeds the local time-to-dismiss limit"
    );
    let verified = transaction.well_formed(
        &snapshot.state,
        ledger::verify::WellFormedStrictness::default(),
        snapshot.block.tblock,
    )?;
    let context = ledger::semantics::TransactionContext {
        ref_state: snapshot.state.clone(),
        block_context: snapshot.block.clone(),
        whitelist: None,
    };
    let guaranteed = snapshot.state.apply_guaranteed_only(verified, &context)?;
    let (predicted, outcome) = guaranteed.apply_fallible(&context);
    ensure!(
        matches!(outcome, ledger::semantics::TransactionResult::Success(_)),
        "prepared V2 candidate failed local fallible application"
    );
    let address_bytes: [u8; 32] = hex::decode(bound.contract_address())?
        .try_into()
        .map_err(|_| anyhow::anyhow!("prepared V2 candidate address has the wrong width"))?;
    let address =
        coin_structure::contract::ContractAddress(base_crypto::hash::HashOutput(address_bytes));
    let applied_state = predicted
        .contract
        .get(&address)
        .context("prepared V2 candidate did not produce its bound contract state")?;
    let mut applied_state_bytes = Vec::new();
    serialize::tagged_serialize(applied_state, &mut applied_state_bytes)?;
    ensure!(
        applied_state_bytes == bound.expected_state(),
        "prepared V2 candidate's local apply state differs from its bound state"
    );
    let validation = transaction.validation_cost(&parameters.cost_model);
    let (guaranteed, total) = transaction.application_cost(parameters)?;
    println!(
        "V2_DEPLOY_INIT_PROBE {}",
        json!({
            "candidate": label,
            "snapshotKind": snapshot_kind,
            "result": "prepared",
            "submit": "skipped",
            "transactionBytes": bound.bytes().len(),
            "timeToDismissSizeBytes": serialized_size,
            "expectedStateBytes": bound.expected_state().len(),
            "timeToDismiss": format!("{time_to_dismiss:?}"),
            "allowedTimeToDismiss": format!("{allowed_time_to_dismiss:?}"),
            "normalWellFormedAndApply": "passed",
            "validationCost": format!("{validation:?}"),
            "guaranteedApplicationCost": format!("{guaranteed:?}"),
            "totalApplicationCost": format!("{total:?}")
        })
    );
    Ok(())
}

fn replay_v2_native_full_width(
    target: &WitnessContractTarget,
    snapshot: &crate::client::Snapshot,
    policy: &NetworkPolicy,
    spend: &UtxoSpend,
    stage_parameters: &crate::proof::TrustedParameters,
    finalize_parameters: &crate::proof::TrustedParameters,
    plan: &crate::Plan,
    verified_plan: &crate::client::VerifiedV2Plan,
    owner: &UserAddress,
    session: &[u8; 32],
    raw: &[u8],
    expected_root: &str,
    ttl: u64,
) -> anyhow::Result<()> {
    let stage = target
        .operation("stage", stage_parameters, ttl)
        .context("V2 native replay could not load its stage operation target")?;
    let finalize = target
        .operation("finalize", finalize_parameters, ttl)
        .context("V2 native replay could not load its finalize operation target")?;
    let (mut simulated_contract_state, initial_state) =
        admitted_synthetic_deployment_state(target, "stage")?;
    let mut current = Some(initial_state);
    let mut replay_snapshot = crate::client::Snapshot {
        chain: snapshot.chain.clone(),
        finalized_hash: snapshot.finalized_hash.clone(),
        height: snapshot.height,
        state: snapshot.state.clone(),
        block: snapshot.block.clone(),
    };
    let contract_address_bytes: [u8; 32] = hex::decode(target.contract_address())?
        .try_into()
        .map_err(|_| anyhow::anyhow!("V2 in-memory replay address has the wrong width"))?;
    let contract_address = coin_structure::contract::ContractAddress(
        base_crypto::hash::HashOutput(contract_address_bytes),
    );
    replay_snapshot.state.contract = replay_snapshot
        .state
        .contract
        .insert(contract_address, simulated_contract_state.clone());

    for cursor in 0..STAGE_COUNT {
        let state = current
            .as_ref()
            .context("V2 in-memory replay state token missing")?;
        let reported_cursor = state_cell_json(
            state,
            plan,
            "cursor",
            "UIntRange<18446744073709551616>",
            "field",
        )?;
        ensure!(
            reported_cursor == Json::String(cursor.to_string()),
            "V2 in-memory replay cursor differs from its predicted state"
        );
        let inputs = stage_inputs(raw, cursor, &owner.0.0, session, state, plan)?;
        let prepared = stage
            .prepare_call_with_unshielded_caller(
                &mut current,
                stage_parameters,
                inputs,
                &replay_snapshot,
                policy,
                std::slice::from_ref(spend),
                &mut StdRng::from_entropy(),
            )
            .with_context(|| {
                format!("V2 native replay stage evaluator failed at cursor {cursor}")
            })?;
        let next = prepared.admit_predicted_state_for_test()?;
        simulated_contract_state.data = next.data_for_test().clone();
        verified_plan.validate_decoded_state(&simulated_contract_state)?;
        let next_cursor = state_cell_json(
            &next,
            plan,
            "cursor",
            "UIntRange<18446744073709551616>",
            "field",
        )?;
        ensure!(
            next_cursor == Json::String((cursor + 1).to_string()),
            "V2 in-memory replay failed to advance exactly one cursor"
        );
        replay_snapshot.state.contract = replay_snapshot
            .state
            .contract
            .insert(contract_address, simulated_contract_state.clone());
        current = Some(next);
    }

    let state = current
        .as_ref()
        .context("V2 in-memory replay lacks cursor-256 state")?;
    let cursor = state_cell_json(
        state,
        plan,
        "cursor",
        "UIntRange<18446744073709551616>",
        "field",
    )?;
    ensure!(
        cursor == Json::String(STAGE_COUNT.to_string()),
        "V2 in-memory replay did not reach cursor 256"
    );
    let prepared = finalize
        .prepare_call_with_unshielded_caller(
            &mut current,
            finalize_parameters,
            finalize_inputs(raw, expected_root)?,
            &replay_snapshot,
            policy,
            std::slice::from_ref(spend),
            &mut StdRng::from_entropy(),
        )
        .context("V2 native replay finalize evaluator failed at cursor 256")?;
    let final_state = prepared.admit_predicted_state_for_test()?;
    simulated_contract_state.data = final_state.data_for_test().clone();
    verified_plan.validate_decoded_state(&simulated_contract_state)?;
    let published = crate::opaque_paged::read_declared(plan, &simulated_contract_state.data, 0)?
        .context("V2 in-memory finalize produced no published OpaqueBytes value")?;
    ensure!(
        published == crate::Value::OpaqueBytes(raw.to_vec()),
        "V2 in-memory final readback differs from the full-width source"
    );
    let final_root = state_cell_json(&final_state, plan, "expectedRoot", "Native", "field")?;
    ensure!(
        final_root == Json::String(expected_root.into())
            && crate::field_decimal(crate::opaque_paged::transcript(raw)?) == expected_root,
        "V2 in-memory final readback root differs from the source transcript"
    );
    println!(
        "V2_NATIVE_REPLAY scope=synthetic_offline_native_evaluator initialization=typed_canonical stages={} final_readback=exact logical_bytes={} root={} proofs=0 submit_calls=0 ledger_acceptance=not_tested",
        STAGE_COUNT,
        raw.len(),
        expected_root
    );
    Ok(())
}

/// The probe prepares and checks each candidate against one immutable snapshot.
/// Only the deployment-init stage simulation adds a synthetic deployment.
struct ProbeSnapshotChain {
    snapshot: crate::client::Snapshot,
    submit_calls: std::cell::Cell<usize>,
    observe_calls: std::cell::Cell<usize>,
}

impl ProbeSnapshotChain {
    fn new(snapshot: crate::client::Snapshot) -> Self {
        Self {
            snapshot,
            submit_calls: std::cell::Cell::new(0),
            observe_calls: std::cell::Cell::new(0),
        }
    }
}

impl crate::client::ChainAdapter for ProbeSnapshotChain {
    async fn snapshot(
        &self,
    ) -> std::result::Result<crate::client::Snapshot, crate::client::HostFailure> {
        Ok(crate::client::Snapshot {
            chain: self.snapshot.chain.clone(),
            finalized_hash: self.snapshot.finalized_hash.clone(),
            height: self.snapshot.height,
            state: self.snapshot.state.clone(),
            block: self.snapshot.block.clone(),
        })
    }

    async fn submit(
        &self,
        _transaction: &BoundTransaction,
    ) -> std::result::Result<crate::client::Submission, crate::client::HostFailure> {
        self.submit_calls
            .set(self.submit_calls.get().saturating_add(1));
        Err(crate::client::HostFailure)
    }

    async fn observe(
        &self,
        _transaction: &BoundTransaction,
    ) -> std::result::Result<crate::client::Observation, crate::client::HostFailure> {
        self.observe_calls
            .set(self.observe_calls.get().saturating_add(1));
        Err(crate::client::HostFailure)
    }
}

struct SyntheticPostDeploymentFunding<'a> {
    funded: &'a FundedLedgerTest,
    fee_policy: crate::funding::FeePolicy,
    rng: std::cell::RefCell<Option<StdRng>>,
}

impl<'a> SyntheticPostDeploymentFunding<'a> {
    fn new(funded: &'a FundedLedgerTest, fee_policy: crate::funding::FeePolicy) -> Self {
        Self {
            funded,
            fee_policy,
            rng: std::cell::RefCell::new(Some(StdRng::from_entropy())),
        }
    }
}

impl crate::client::FundingAdapter for SyntheticPostDeploymentFunding<'_> {
    async fn fund(
        &self,
        _contract: &crate::proof::ProvedNativeIntent,
        _snapshot: &crate::client::Snapshot,
        _policy: &crate::client::NetworkPolicy,
    ) -> std::result::Result<crate::funding::UnsealedTransaction, crate::client::HostFailure> {
        Err(crate::client::HostFailure)
    }

    async fn fund_unshielded_caller(
        &self,
        contract: &crate::proof::ProvedNativeIntent,
        snapshot: &crate::client::Snapshot,
        policy: &crate::client::NetworkPolicy,
    ) -> std::result::Result<crate::funding::UnsealedTransaction, crate::client::HostFailure> {
        use crate::client::HostFailure;

        policy.check(&snapshot.chain).map_err(|_| HostFailure)?;
        if *policy != self.funded.node.policy {
            return Err(HostFailure);
        }
        let dust_state = {
            let cache = self.funded.node.cache.borrow();
            cache.as_ref().ok_or(HostFailure)?.dust.clone()
        };
        let secret = self
            .funded
            .node
            .dust_secret
            .borrow()
            .as_ref()
            .ok_or(HostFailure)?
            .clone();
        let rng = self.rng.borrow_mut().take().ok_or(HostFailure)?;
        let wallet = crate::funding::DustFunding::new(secret, dust_state);
        let funded = wallet
            .fund_unshielded_caller(
                contract,
                snapshot,
                &policy.network_id,
                &snapshot.state.parameters,
                &self.funded.dust,
                &self.funded.dust_parameters,
                snapshot.block.tblock,
                self.fee_policy,
                rng,
            )
            .await
            .map_err(|_| HostFailure)?;
        Ok(funded.native().clone())
    }
}

fn synthetic_post_deployment_snapshot(
    real: &crate::client::Snapshot,
    target: &WitnessContractTarget,
) -> anyhow::Result<crate::client::Snapshot> {
    use coin_structure::contract::ContractAddress;
    use ledger::structure::ContractAction;

    let ContractAction::Deploy(deployment) = target
        .deployment_intent()
        .actions
        .iter_deref()
        .next()
        .context("synthetic V2 target deployment is missing")?
    else {
        anyhow::bail!("synthetic V2 target action is not a deployment")
    };
    let address_bytes: [u8; 32] = hex::decode(target.contract_address())?
        .try_into()
        .map_err(|_| anyhow::anyhow!("synthetic V2 contract address has the wrong width"))?;
    let address = ContractAddress(base_crypto::hash::HashOutput(address_bytes));
    let mut state = real.state.clone();
    ensure!(
        state.contract.get(&address).is_none(),
        "synthetic V2 target already exists in the node snapshot"
    );
    state.contract = state
        .contract
        .insert(address, deployment.initial_state.clone());
    Ok(crate::client::Snapshot {
        chain: real.chain.clone(),
        finalized_hash: real.finalized_hash.clone(),
        height: real.height,
        state,
        block: real.block.clone(),
    })
}

fn synthetic_offline_v2_snapshot(
    policy: &NetworkPolicy,
    spend: &UtxoSpend,
    parameters: ledger::structure::LedgerParameters,
) -> crate::client::Snapshot {
    use ledger::structure::{LedgerState, Utxo, UtxoMeta, UtxoState};

    let mut utxos = UtxoState::<Db>::default();
    utxos = utxos.insert(
        Utxo::from(spend.clone()),
        UtxoMeta {
            ctime: base_crypto::time::Timestamp::from_secs(1),
        },
    );
    let mut state = LedgerState::<Db>::new(policy.network_id.clone());
    state.parameters = storage::arena::Sp::new(parameters);
    state.utxo = storage::arena::Sp::new(utxos);

    crate::client::Snapshot {
        chain: crate::client::ChainIdentity {
            network_id: policy.network_id.clone(),
            genesis: policy.genesis.clone(),
            spec_version: policy.spec_version,
            transaction_version: policy.transaction_version,
            profile: policy.profile.clone(),
        },
        finalized_hash: "2".repeat(64),
        height: 1,
        state,
        block: onchain_runtime::context::BlockContext::default(),
    }
}

fn load_offline_trusted_parameters(
    cache_root: &Path,
    k: u8,
    expected_sha256: &str,
) -> anyhow::Result<crate::proof::TrustedParameters> {
    let path = cache_root.join(format!("bls_midnight_2p{k}"));
    let bytes = fs::read(&path)
        .with_context(|| format!("offline V2 replay requires local K{k} parameters"))?;
    crate::proof::TrustedParameters::from_bytes(&bytes, k, expected_sha256)
        .with_context(|| format!("offline V2 replay rejected local K{k} parameters"))
}

async fn prepare_v2_deployment_candidate(
    funded: &FundedLedgerTest,
    target: &WitnessContractTarget,
) -> anyhow::Result<()> {
    use crate::funding::{CONTRACT_SEGMENT, FeePolicy, UnsealedTransaction};

    let chain = ProbeSnapshotChain::new(funded.node.sync()?);
    let snapshot = &chain.snapshot;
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
        BoundTransaction::prepare(&proved, policy.clone(), &chain, &funding, &signer).await;
    let rejection = crate::client::take_v2_prepare_rejection();
    ensure!(
        chain.submit_calls.get() == 0 && chain.observe_calls.get() == 0,
        "deployment probe invoked a chain write or observation"
    );
    match candidate {
        Ok(bound) => report_v2_candidate_metrics("deployment", &bound, snapshot, "node_snapshot")?,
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
    caller: &SigningKey,
    owner: &base_crypto::schnorr::VerifyingKey,
    address: &UserAddress,
    session: &[u8; 32],
    raw: &[u8],
    expected_root: Fr,
    expected_root_decimal: &str,
    bundle_root: &Path,
    pins: &BTreeMap<String, String>,
    ttl: u64,
    proof_server: &LoopbackProofServer,
) -> anyhow::Result<()> {
    let stage = target.operation("stage", stage_parameters, ttl)?;
    let real_snapshot = funded.node.sync()?;
    let snapshot = synthetic_post_deployment_snapshot(&real_snapshot, &target)?;
    let spend = caller_spend(&real_snapshot, owner, address)?;
    let (decoded, current_state) = admitted_synthetic_deployment_state(&target, "stage")?;
    verified_plan.validate_decoded_state(&decoded)?;
    let mut current = Some(current_state);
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
    let mut invalid_inputs = valid_inputs.clone();
    invalid_inputs.insert("sessionArg".into(), bytes_json(&[8u8; 32]));
    reject_synthetic_v2_stage_inputs(
        &target,
        &stage,
        stage_parameters,
        &snapshot,
        &funded.node.policy,
        &spend,
        invalid_inputs,
        "wrong_session_input",
    )?;
    let mut invalid_inputs = valid_inputs.clone();
    invalid_inputs.insert("rootArg".into(), Json::String("1".into()));
    reject_synthetic_v2_stage_inputs(
        &target,
        &stage,
        stage_parameters,
        &snapshot,
        &funded.node.policy,
        &spend,
        invalid_inputs,
        "wrong_root_input",
    )?;
    let mut invalid_inputs = valid_inputs.clone();
    invalid_inputs.insert("cursorArg".into(), Json::String("1".into()));
    reject_synthetic_v2_stage_inputs(
        &target,
        &stage,
        stage_parameters,
        &snapshot,
        &funded.node.policy,
        &spend,
        invalid_inputs,
        "wrong_initial_cursor_input",
    )?;

    let different_owner = [8u8; 32];
    let wrong_owner_init =
        synthetic_v2_initialization(different_owner, false, *session, expected_root);
    let wrong_owner_target = synthetic_v2_target(bundle_root, pins, &wrong_owner_init, ttl)?;
    let wrong_owner_stage = wrong_owner_target.operation("stage", stage_parameters, ttl)?;
    let wrong_owner_snapshot =
        synthetic_post_deployment_snapshot(&real_snapshot, &wrong_owner_target)?;
    let (wrong_owner_decoded, wrong_owner_state) =
        admitted_synthetic_deployment_state(&wrong_owner_target, "stage")?;
    verified_plan.validate_decoded_state(&wrong_owner_decoded)?;
    let mut wrong_owner_state = Some(wrong_owner_state);
    let wrong_owner_before = wrong_owner_state
        .as_ref()
        .context("V2 wrong-owner state token missing")?
        .data_for_test()
        .clone();
    let wrong_owner_inputs = stage_inputs(
        raw,
        0,
        &different_owner,
        session,
        wrong_owner_state.as_ref().unwrap(),
        plan,
    )?;
    let wrong_owner_result = wrong_owner_stage.prepare_call_with_unshielded_caller(
        &mut wrong_owner_state,
        stage_parameters,
        wrong_owner_inputs,
        &wrong_owner_snapshot,
        &funded.node.policy,
        std::slice::from_ref(&spend),
        &mut StdRng::from_entropy(),
    );
    ensure!(
        matches!(
            wrong_owner_result,
            Err(crate::proof::Error::InvalidPrivateInput)
        ),
        "V2 stage evaluator accepted a caller different from its nominated owner"
    );
    ensure!(
        wrong_owner_state.is_some()
            && wrong_owner_state.as_ref().unwrap().data_for_test() == &wrong_owner_before,
        "V2 wrong-owner rejection consumed or changed current state"
    );
    eprintln!("V2_DEPLOY_INIT_PROBE case=wrong_caller result=rejected_by_reference_evaluator");

    let wrong_kind_init = synthetic_v2_initialization(address.0.0, true, *session, expected_root);
    let wrong_kind_target = synthetic_v2_target(bundle_root, pins, &wrong_kind_init, ttl)?;
    let wrong_kind_stage = wrong_kind_target.operation("stage", stage_parameters, ttl)?;
    let wrong_kind_snapshot =
        synthetic_post_deployment_snapshot(&real_snapshot, &wrong_kind_target)?;
    let (wrong_kind_decoded, wrong_kind_state) =
        admitted_synthetic_deployment_state(&wrong_kind_target, "stage")?;
    verified_plan.validate_decoded_state(&wrong_kind_decoded)?;
    let mut wrong_kind_state = Some(wrong_kind_state);
    let wrong_kind_before = wrong_kind_state
        .as_ref()
        .context("V2 wrong-kind state token missing")?
        .data_for_test()
        .clone();
    let wrong_kind_inputs = stage_inputs(
        raw,
        0,
        &address.0.0,
        session,
        wrong_kind_state.as_ref().unwrap(),
        plan,
    )?;
    let wrong_kind_result = wrong_kind_stage.prepare_call_with_unshielded_caller(
        &mut wrong_kind_state,
        stage_parameters,
        wrong_kind_inputs,
        &wrong_kind_snapshot,
        &funded.node.policy,
        std::slice::from_ref(&spend),
        &mut StdRng::from_entropy(),
    );
    ensure!(
        matches!(
            wrong_kind_result,
            Err(crate::proof::Error::InvalidPrivateInput)
        ),
        "V2 stage evaluator accepted a contract-kind owner for a user caller"
    );
    ensure!(
        wrong_kind_state.is_some()
            && wrong_kind_state.as_ref().unwrap().data_for_test() == &wrong_kind_before,
        "V2 wrong caller-kind rejection consumed or changed current state"
    );
    eprintln!("V2_DEPLOY_INIT_PROBE case=wrong_caller_kind result=rejected_by_reference_evaluator");
    snapshot.validate(&funded.node.policy)?;
    let prepared = stage.prepare_call_with_unshielded_caller(
        &mut current,
        stage_parameters,
        valid_inputs,
        &snapshot,
        &funded.node.policy,
        std::slice::from_ref(&spend),
        &mut StdRng::from_entropy(),
    )?;
    let proved = prepared
        .prove(
            proof_server,
            stage_parameters,
            PROOF_RESPONSE_LIMIT,
            futures::future::pending(),
        )
        .await
        .context("synthetic postdeployment V2 first-stage proof failed")?;
    let chain = ProbeSnapshotChain::new(snapshot);
    let policy = &funded.node.policy;
    let funding = SyntheticPostDeploymentFunding::new(
        funded,
        crate::funding::FeePolicy {
            max_dust: policy.max_dust,
            margin_blocks: 3,
            max_spends: 8,
        },
    );
    let approve =
        |_: &crate::funding::UnsealedTransaction, candidate: &NetworkPolicy| candidate == policy;
    let signer = ExplicitSeal::new(approve, StdRng::from_entropy())
        .with_unshielded_caller_key(caller.clone());
    let bound = BoundTransaction::prepare_unshielded_caller(
        proved.native(),
        policy.clone(),
        &chain,
        &funding,
        &signer,
    )
    .await
    .context("synthetic postdeployment V2 first-stage transaction preparation failed")?;
    ensure!(
        chain.submit_calls.get() == 0 && chain.observe_calls.get() == 0,
        "synthetic postdeployment candidate invoked a chain write or observation"
    );
    eprintln!(
        "V2_DEPLOY_INIT_PROBE candidate=first_stage result=synthetic_prepared snapshot=synthetic_postdeployment_simulation submit_calls=0 observe_calls=0"
    );
    report_v2_candidate_metrics(
        "first_stage",
        &bound,
        &chain.snapshot,
        "synthetic_postdeployment_simulation",
    )?;

    let mut noncanonical =
        synthetic_v2_noncanonical_state_config(&address.0.0, session, expected_root_decimal);
    noncanonical["state"]["cursor"] = Json::String("1".into());
    reject_synthetic_v2_initial_state(
        bundle_root,
        pins,
        &noncanonical,
        ttl,
        "nonzero_initial_cursor",
    )?;
    noncanonical =
        synthetic_v2_noncanonical_state_config(&address.0.0, session, expected_root_decimal);
    noncanonical["state"]["pages"] = json!([1]);
    reject_synthetic_v2_initial_state(bundle_root, pins, &noncanonical, ttl, "nonempty_pages")?;
    noncanonical =
        synthetic_v2_noncanonical_state_config(&address.0.0, session, expected_root_decimal);
    noncanonical["state"]["published"] = Json::Bool(true);
    reject_synthetic_v2_initial_state(bundle_root, pins, &noncanonical, ttl, "published_marker")?;
    noncanonical =
        synthetic_v2_noncanonical_state_config(&address.0.0, session, expected_root_decimal);
    noncanonical["state"]["root"] = json!({"kind":"opaqueBytes", "values":[1]});
    reject_synthetic_v2_initial_state(bundle_root, pins, &noncanonical, ttl, "nonempty_root")?;
    noncanonical =
        synthetic_v2_noncanonical_state_config(&address.0.0, session, expected_root_decimal);
    noncanonical["state"]["lane0"] = Json::String("1".into());
    reject_synthetic_v2_initial_state(
        bundle_root,
        pins,
        &noncanonical,
        ttl,
        "altered_initial_sponge",
    )?;

    let mut zero_owner_config =
        synthetic_v2_noncanonical_state_config(&address.0.0, session, expected_root_decimal);
    zero_owner_config["state"]["owner"] = bytes_json(&[0u8; 32]);
    reject_synthetic_v2_initial_state(
        bundle_root,
        pins,
        &zero_owner_config,
        ttl,
        "raw_zero_owner_state",
    )?;
    let zero_session_config =
        synthetic_v2_noncanonical_state_config(&address.0.0, &[0u8; 32], expected_root_decimal);
    reject_synthetic_v2_initial_state(
        bundle_root,
        pins,
        &zero_session_config,
        ttl,
        "raw_zero_session_state",
    )?;

    let zero_owner_init = synthetic_v2_initialization([0u8; 32], false, *session, expected_root);
    reject_synthetic_v2_initialization(bundle_root, pins, &zero_owner_init, ttl, "zero_owner")?;
    let zero_session_init =
        synthetic_v2_initialization(address.0.0, false, [0u8; 32], expected_root);
    reject_synthetic_v2_initialization(bundle_root, pins, &zero_session_init, ttl, "zero_session")?;

    let mut altered_carry_config =
        synthetic_v2_noncanonical_state_config(&address.0.0, session, expected_root_decimal);
    altered_carry_config["state"]["rawCarry"] = bytes_json(&[0u8; 30]);
    reject_synthetic_v2_initial_state(
        bundle_root,
        pins,
        &altered_carry_config,
        ttl,
        "altered_initial_carry",
    )?;

    println!(
        "V2_DEPLOY_INIT_PROBE complete submit=skipped deployments=0 native_replay=separate_offline_test"
    );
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
        operation == "stage",
        "V2 deployment checkpoint expects the first-stage binding"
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
        operation == "stage" && target_ttl > 0,
        "V2 recovery only accepts a positive-TTL deployment with the first-stage binding"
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

async fn diagnose_first_stage_before_submit(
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
    let chain = ProbeSnapshotChain::new(snapshot);
    crate::client::start_v2_prepare_rejection_capture();
    let ordinary =
        BoundTransaction::prepare(proved.native(), policy.clone(), &chain, &funding, &signer).await;
    let ordinary_rejection = crate::client::take_v2_prepare_rejection();
    ensure!(
        matches!(ordinary, Err(crate::client::Error::InvalidTransaction))
            && ordinary_rejection == Some(crate::client::V2PrepareRejection::UnexpectedOffer),
        "V2 first-stage ordinary-funding negative control changed"
    );
    eprintln!(
        "V2_STAGE_DIAGNOSTIC phase=ordinary_funding result=expected_rejection reason=unexpected_offer submit=skipped"
    );
    let signer = signer.with_unshielded_caller_key(caller.clone());
    crate::client::start_v2_prepare_rejection_capture();
    let caller_result = BoundTransaction::prepare_unshielded_caller(
        proved.native(),
        policy.clone(),
        &chain,
        &funding,
        &signer,
    )
    .await;
    let caller_rejection = crate::client::take_v2_prepare_rejection();
    ensure!(
        chain.submit_calls.get() == 0 && chain.observe_calls.get() == 0,
        "V2 recovery diagnostic invoked a chain write or observation"
    );
    match caller_result {
        Ok(bound) => {
            ensure!(
                caller_rejection.is_none(),
                "V2 first-stage diagnostic retained a stale rejection"
            );
            eprintln!("V2_STAGE_DIAGNOSTIC phase=bound_prepare result=prepared submit=skipped");
            drop(bound);
        }
        Err(crate::client::Error::InvalidTransaction) => {
            ensure!(
                caller_rejection == Some(crate::client::V2PrepareRejection::OutsideTimeToDismiss),
                "V2 first-stage diagnostic failed outside the dismissal-time limit"
            );
            eprintln!(
                "V2_STAGE_DIAGNOSTIC phase=bound_prepare result=invalid_transaction reason=outside_time_to_dismiss submit=skipped"
            );
        }
        Err(_) => {
            anyhow::bail!("V2 first-stage diagnostic failed outside the expected no-submit cases")
        }
    }
    Ok(())
}

// The whole upload outlives a single intent. Start each new intent's usual
// 30-minute window at its own finalized block, without extending a signed call.
fn v2_intent_ttl(snapshot: &crate::client::Snapshot) -> anyhow::Result<u64> {
    snapshot
        .block
        .tblock
        .to_secs()
        .checked_add(1800)
        .context("V2 intent expiry overflow")
}

async fn prove_and_finalize(
    funded: &FundedLedgerTest,
    target: &WitnessContractTarget,
    entrypoint: &str,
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
    let operation = target.operation(entrypoint, parameters, v2_intent_ttl(&snapshot)?)?;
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

#[cfg(feature = "zkir-330")]
#[test]
#[ignore = "long offline native 1 MiB replay; run explicitly for focused qualification"]
fn v2_full_width_native_replay_is_offline() -> anyhow::Result<()> {
    const BEGIN_PIN: &str = "53867c29ceec50bf3390230baf49059fa6964c24fcf2bf37024de15fa74eda90";
    const STAGE_PIN: &str = "a553bc68531450f5cf5fe7c37416b3f3e5d787e5b4099c74ff710e09a63699fa";
    const FINALIZE_PIN: &str = "b99e76e3959a79cade149a2134c6aa921cc5163c2169a99790f04345570aff66";
    const STAGE_PARAMETERS_SHA256: &str =
        "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de";
    const FINALIZE_PARAMETERS_SHA256: &str =
        "fc253016885ec830e97808c9ec920bb5cab5c21af590380a6cb5eb0538e2b244";

    let bundle_root = PathBuf::from(setting("NOCTIUM_PAGED_V2_BUNDLE_DIR")?);
    let pins = BTreeMap::from([
        ("begin".to_owned(), BEGIN_PIN.to_owned()),
        ("stage".to_owned(), STAGE_PIN.to_owned()),
        ("finalize".to_owned(), FINALIZE_PIN.to_owned()),
    ]);
    let bundles = ["begin", "stage", "finalize"]
        .into_iter()
        .map(|name| artifacts::verify(&bundle_root.join(name), Some(&pins[name])))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let ledger_parameters: ledger::structure::LedgerParameters =
        native_decode(bundles[1].file(Role::LedgerParameters)?)?;

    let (_, owner, owner_address) = caller_key()?;
    let session = [9u8; 32];
    let mut raw = vec![0u8; RAW_LENGTH];
    StdRng::seed_from_u64(0x3300_2026_1215_0001).fill_bytes(&mut raw);
    let expected_root = crate::opaque_paged::transcript(&raw)?;
    let expected_root_decimal = crate::field_decimal(expected_root);
    let ttl = 2_000_000_000;
    let mut rng = StdRng::seed_from_u64(0x3300_2026_1215_0002);
    let initialization = crate::constructor::PagedOpaqueV2DeploymentInit {
        owner: owner_address.0.0,
        owner_is_contract: false,
        session,
        expected_root,
    };
    let target = WitnessContractTarget::from_paged_opaque_v2_initialization(
        ContractBundleSet::new(bundles)?,
        &initialization,
        ttl,
        &mut rng,
    )?;
    let begin_bundle = target.deployment_bundle()?;
    let plan: crate::Plan = serde_json::from_slice(begin_bundle.file(Role::Plan)?)?;
    let address = target.contract_address().to_owned();
    let verified_plan =
        crate::client::VerifiedV2Plan::from_bundle(begin_bundle, BEGIN_PIN, &address)?;
    let (decoded_initial, _) = admitted_synthetic_deployment_state(&target, "stage")?;
    verified_plan.validate_decoded_state(&decoded_initial)?;

    let policy = NetworkPolicy {
        network_id: "noctium-offline-v2-native-replay".into(),
        genesis: "1".repeat(64),
        spec_version: 2_001_100,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    };
    let spend = UtxoSpend {
        value: 1_000_000_000_000,
        type_: NIGHT,
        intent_hash: ledger::structure::IntentHash(base_crypto::hash::HashOutput([0x55; 32])),
        output_no: 0,
        owner: ledger::structure::SignatureVerifyingKey::Schnorr(owner),
    };
    let empty_snapshot = synthetic_offline_v2_snapshot(&policy, &spend, ledger_parameters);
    let snapshot = synthetic_post_deployment_snapshot(&empty_snapshot, &target)?;
    let parameter_cache = PathBuf::from(setting("NOCTIUM_PAGED_V2_PARAMETER_CACHE")?);
    let stage_parameters =
        load_offline_trusted_parameters(&parameter_cache, 15, STAGE_PARAMETERS_SHA256)?;
    let finalize_parameters =
        load_offline_trusted_parameters(&parameter_cache, 14, FINALIZE_PARAMETERS_SHA256)?;

    replay_v2_native_full_width(
        &target,
        &snapshot,
        &policy,
        &spend,
        &stage_parameters,
        &finalize_parameters,
        &plan,
        &verified_plan,
        &owner_address,
        &session,
        &raw,
        &expected_root_decimal,
        ttl,
    )
}

#[test]
fn v2_funded_qualification_requires_exact_opt_in() -> anyhow::Result<()> {
    ensure!(!parse_v2_funded_qualification_opt_in(None)?);
    ensure!(parse_v2_funded_qualification_opt_in(Some("1"))?);
    for value in ["", "0", "true", "01", "1 "] {
        ensure!(
            parse_v2_funded_qualification_opt_in(Some(value)).is_err(),
            "accepted invalid funded qualification opt-in value"
        );
    }
    Ok(())
}

#[test]
#[ignore = "funded full-width qualification requires NOCTIUM_V2_ALLOW_FUNDED_QUALIFICATION=1; deployment probe is no-submit"]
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
        let deploy_prepare_only = env::var_os("NOCTIUM_V2_DEPLOY_PREPARE_ONLY").is_some();
        let allow_funded_qualification = v2_funded_qualification_opt_in_from_env()?;
        ensure!(
            env::var_os("NOCTIUM_V2_PREFLIGHT_ONLY").is_some()
                || deploy_prepare_only
                || deploy_init_probe_only
                || recovery_attempt_id.is_some()
                || allow_funded_qualification,
            "V2 funded qualification is disabled without NOCTIUM_V2_ALLOW_FUNDED_QUALIFICATION"
        );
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
        let ttl = v2_intent_ttl(&start)?;
        let (caller, owner, caller_address) = caller_key()?;
        let mut raw = vec![0u8; RAW_LENGTH];
        StdRng::seed_from_u64(0x3300_2026_1215_0001).fill_bytes(&mut raw);
        let expected_root = crate::opaque_paged::transcript(&raw)?;
        let root = crate::field_decimal(expected_root);
        let session = [9u8; 32];
        let mut rng = StdRng::from_entropy();
        let bundles = ContractBundleSet::new(bundles)?;
        let initialization = crate::constructor::PagedOpaqueV2DeploymentInit {
            owner: caller_address.0.0,
            owner_is_contract: false,
            session,
            expected_root,
        };
        let target = WitnessContractTarget::from_paged_opaque_v2_initialization(
            bundles,
            &initialization,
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
                "candidateTransactions": STAGE_COUNT + 2,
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
            prepare_v2_deployment_candidate(&funded, &target).await?;
            run_v2_deploy_init_probe(
                &funded,
                target,
                &stage_parameters,
                &plan,
                &verified_plan,
                &caller,
                &owner,
                &caller_address,
                &session,
                &raw,
                expected_root,
                &root,
                &bundle_root,
                &pins,
                ttl,
                &proof_server,
            )
            .await?;
            return Ok(());
        }

        let (target, deployed_state, deployment) = if let Some(attempt_id) =
            recovery_attempt_id.as_deref()
        {
            eprintln!("V2_RECOVERY_CHECKPOINT mode=retained_attempt");
            recover_v2_with_checkpoint(&funded, target, "stage", ttl, attempt_id).await?
        } else {
            let Some(deployment) = deploy_v2_with_checkpoint(&funded, target, "stage", ttl).await?
            else {
                return Ok(());
            };
            deployment
        };
        let address = target.contract_address().to_owned();
        let begin_bundle = target.deployment_bundle()?;
        let verified_plan =
            crate::client::VerifiedV2Plan::from_bundle(begin_bundle, &pins["begin"], &address)?;
        let stage = target.operation("stage", &stage_parameters, ttl)?;
        ensure!(
            deployment.event == ContractEvent::Deploy
                && deployment.contract_address == address
                && deployment.chain.genesis == DEVELOPMENT_GENESIS,
            "V2 deployment receipt identity differs"
        );
        let deployed: ContractState<Db> = native_decode(&deployment.contract_state)?;
        verified_plan.validate_decoded_state(&deployed)?;
        let mut current = Some(deployed_state);
        let mut previous_height = deployment.height;
        println!(
            "V2_PROGRESS event=deploy finalized_height={}",
            deployment.height
        );

        let first_stage_snapshot = funded.node.sync()?;
        let first_stage_spend = caller_spend(&first_stage_snapshot, &owner, &caller_address)?;
        let first_stage_context = current
            .as_ref()
            .context("V2 initialized stage state token missing")?;
        let valid_first_stage_inputs = stage_inputs(
            &raw,
            0,
            &caller_address.0.0,
            &session,
            first_stage_context,
            &plan,
        )?;
        if recovery_attempt_id.is_some() {
            diagnose_first_stage_before_submit(
                &funded,
                &stage,
                &stage_parameters,
                &mut current,
                &caller,
                &owner,
                &caller_address,
                valid_first_stage_inputs,
                &proof_server,
            )
            .await?;
            return Ok(());
        }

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
                &target,
                "stage",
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
        let finalize = target.operation(
            "finalize",
            &finalize_parameters,
            v2_intent_ttl(&final_snapshot)?,
        )?;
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
            &target,
            "finalize",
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
                "stageCount": STAGE_COUNT,
                "lastStageHeight": previous_height,
                "finalizedHeight": final_receipt.height,
                "fetchedHeight": fetched.height,
                "finalizedTransactionCount": STAGE_COUNT + 2,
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
