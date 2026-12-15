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
use ledger::structure::{SigningKey, UtxoSpend};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use rand::{RngCore, SeedableRng, rngs::StdRng};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, io::Read, path::Path, time::Duration};
use transient_crypto::proofs::Zkir;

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

    /// `/k` must parse the exact authenticated stage circuit and report its K before deployment.
    fn preflight(&self, circuit: &[u8], expected_k: u8) -> anyhow::Result<()> {
        let ir = IrSource::load(circuit)?;
        ensure!(
            ir.k() == expected_k,
            "V2 stage circuit K changed after verification"
        );
        let mut tagged_ir = Vec::new();
        serialize::tagged_serialize(&ir, &mut tagged_ir)?;
        let response = self
            .client
            .post(self.url("k")?)
            .header(reqwest::header::CONTENT_TYPE, "application/octet-stream")
            .body(tagged_ir)
            .send()
            .context("continuation proof server K preflight failed")?;
        ensure!(
            response.status().is_success(),
            "proof server rejected the V2 continuation circuit"
        );
        ensure!(
            response
                .content_length()
                .is_none_or(|length| length <= PREFLIGHT_RESPONSE_LIMIT as u64),
            "proof server K preflight response exceeds its limit"
        );
        let mut bytes = Vec::new();
        response
            .take(PREFLIGHT_RESPONSE_LIMIT as u64 + 1)
            .read_to_end(&mut bytes)?;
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
        Ok(())
    }
}

impl ProofService for LoopbackProofServer {
    async fn prove(&self, request: ProofRequest<'_>) -> std::result::Result<Vec<u8>, ServiceError> {
        let payload = request.private_wire_payload().map_err(|_| ServiceError)?;
        let response_limit = request.max_response_bytes;
        if payload.is_empty() || response_limit == 0 || response_limit > PROOF_RESPONSE_LIMIT {
            return Err(ServiceError);
        }
        let response = self
            .client
            .post(self.url("prove").map_err(|_| ServiceError)?)
            .header(reqwest::header::CONTENT_TYPE, "application/octet-stream")
            .body(payload.to_vec())
            .send()
            .map_err(|_| ServiceError)?
            .error_for_status()
            .map_err(|_| ServiceError)?;
        if response
            .content_length()
            .is_some_and(|length| length > response_limit as u64)
        {
            return Err(ServiceError);
        }
        let mut bytes = Vec::new();
        response
            .take(response_limit as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|_| ServiceError)?;
        if bytes.is_empty() || bytes.len() > response_limit {
            return Err(ServiceError);
        }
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
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let begin_parameters = cache.parameters(circuits[0]).await?;
        let stage_parameters = cache.parameters(circuits[1]).await?;
        let finalize_parameters = cache.parameters(circuits[2]).await?;
        let start = funded.node.sync()?;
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
            let (_, receipt) = prove_and_finalize(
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
