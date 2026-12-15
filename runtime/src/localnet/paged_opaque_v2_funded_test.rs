use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role},
    client::ContractEvent,
    proof::{ProofRequest, ProofService, ServiceError, WitnessContractTarget},
    zkir::IrSource,
};
use anyhow::{Context, ensure};
use coin_structure::coin::{NIGHT, UserAddress};
use futures::executor::block_on;
use ledger::structure::{ProofPreimageVersioned, ProofVersioned, SigningKey, UtxoSpend};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use rand::{RngCore, SeedableRng, rngs::StdRng};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, io::Read, path::Path, time::Duration};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, ProvingKeyMaterial, VerifierKey, WrappedIr, Zkir},
};

const RAW_LENGTH: usize = 1_048_576;
const PAGE_WIDTH: usize = 1_023;
const STAGE_WIDTH: usize = 4 * PAGE_WIDTH;
const STAGE_COUNT: usize = 256;
const FINAL_TAIL_LENGTH: usize = 1_024;
const STAGE_CIRCUIT_K: u8 = 15;
const PROOF_RESPONSE_LIMIT: usize = 1_048_576;
const PREFLIGHT_RESPONSE_LIMIT: usize = 32;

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
#[ignore = "submits 259 finalized localnet transactions for a one MiB V2 upload"]
fn finalizes_full_width_paged_opaque_v2_and_reads_published_bytes() -> anyhow::Result<()> {
    block_on(async {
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
        let mut rng = StdRng::from_entropy();
        let state_config = serde_json::to_vec(&json!({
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
        }))?;
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            &state_config,
            ttl,
            &mut rng,
        )?;
        let begin = target.operation("begin", &begin_parameters, ttl)?;
        let stage = target.operation("stage", &stage_parameters, ttl)?;
        let finalize = target.operation("finalize", &finalize_parameters, ttl)?;
        let begin_bundle = target.deployment_bundle()?;
        let plan: crate::Plan = serde_json::from_slice(begin_bundle.file(Role::Plan)?)?;
        ensure!(
            plan.entrypoint == "begin" && plan.paged_opaque_v2.len() == 1,
            "authenticated begin Plan lacks the single V2 binding"
        );

        let address = target.contract_address().to_owned();
        let verified_plan =
            crate::client::VerifiedV2Plan::from_bundle(begin_bundle, &pins["begin"], &address)?;
        let (caller, owner, caller_address) = caller_key()?;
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
                "bundleManifestSha256": pins,
            })
        );
        if env::var_os("NOCTIUM_V2_PREFLIGHT_ONLY").is_some() {
            return Ok(());
        }
        let mut raw = vec![0u8; RAW_LENGTH];
        StdRng::seed_from_u64(0x3300_2026_1215_0001).fill_bytes(&mut raw);
        let expected_root = crate::opaque_paged::transcript(&raw)?;
        let root = crate::field_decimal(expected_root);
        let session = [9u8; 32];

        let (deployed_state, deployment) = funded.deploy(&target, "begin").await?;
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
