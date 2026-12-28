//! Finalize one PairWitness claim and acknowledge its private stage after finality.
use super::*;
use refusal::refused;
use serde_json::Map;
use transient_crypto::curve::Fr;

#[path = "../guarded_witness/impact.rs"]
mod impact;

const ENTRYPOINT: &str = "TypedWitness.PairWitness.claim";
const MANIFEST: &str = "026d5bca4da503a689518ca897c2e63cc007d60ffa0b71d50da2c78897d14c99";
const SOURCE: &str = "b4bda4b8f401ac4dacb5ee9828f96aabe6a437666047c5e7aa6a72e02b1031ad";
const CIRCUIT: &str = "86ffbce1736c76294b3d08381966be03c2ec25d0253d675a29731053a55669c2";
const PLAN: &str = "ea54d8446e866d446eaafac0a163598401a35db57ac288c5e7053fcad6abbc59";
const BINDING: &str = "366ea68324ae21ccfc31cd1896f3b5ee3e181e6af4b31f778c5d8ea030c8dfcb";
const CONTROL: &str = "0a8ee7d1bd3d313303fce2e2c68c54ab6a5f04abb8c9db8ad579823c972300df";
const VERIFIER: &str = "88e32ef60dfa70767f56528cbe9ea659b4a9e8aeaf93c81ccde9e8e703da1abe";
const PROVIDER: (&str, &str, &str, &str) = ("pair", "noctium.pair.v1", "pair", "Aggregate:t0");
const TOTAL: &str = "14";

pub(super) fn check_endpoint(endpoint: &str) -> Result<()> {
    ensure!(
        endpoint == "http://127.0.0.1:39944",
        "expected isolated development endpoint"
    );
    Ok(())
}

pub(super) fn check_runtime(node: &Node) -> Result<()> {
    node.check_development_runtime()?;
    Ok(())
}

pub(super) fn check_bundle(
    bundle: &artifacts::VerifiedBundle,
    pin: &str,
) -> Result<Map<String, Json>> {
    ensure!(
        pin == MANIFEST
            && bundle.authenticated_manifest_sha256() == Some(MANIFEST)
            && bundle.manifest().profile == noctium_runtime::profile::NAME,
        "wrong authenticated PairWitness manifest"
    );
    let source = artifacts::digest(bundle.source("contracts/WitnessSource.lean")?);
    ensure!(source == SOURCE, "wrong PairWitness source");
    let mut evidence = Map::from_iter([
        ("entrypoint".into(), json!(ENTRYPOINT)),
        ("manifestSha256".into(), json!(pin)),
        ("sourceSha256".into(), json!(source)),
        (
            "compilerManifestSha256".into(),
            json!(artifacts::digest(bundle.file(Role::Metadata)?)),
        ),
    ]);
    for (role, key, expected) in [
        (Role::Circuit, "circuitSha256", CIRCUIT),
        (Role::Plan, "impactSha256", PLAN),
        (Role::WitnessBinding, "witnessBindingSha256", BINDING),
        (Role::WitnessControl, "witnessControlSha256", CONTROL),
        (Role::VerifierKey, "verifierKeySha256", VERIFIER),
    ] {
        let actual = artifacts::digest(bundle.file(role)?);
        ensure!(
            actual == expected,
            "changed PairWitness bundle role {role:?}"
        );
        evidence.insert(key.into(), json!(actual));
    }
    Ok(evidence)
}

fn expected_impact(total: &str) -> Result<[Fr; 20]> {
    ensure!(total == TOTAL, "wrong audited PairWitness total");
    Ok(impact::expected(Fr::from(14u64), 1))
}

pub(super) fn audit_call(
    bytes: &[u8],
    state: &ContractState<Db>,
    address: &str,
    total: &str,
) -> Result<()> {
    audit_proved_call(
        bytes,
        state,
        address,
        b"claim",
        VERIFIER,
        &expected_impact(total)?,
    )
}

fn pair(amount: u8, okay: bool) -> Json {
    json!({
        "kind":"struct", "id":"TypedWitness.Pair",
        "fields":[
            {"name":"amount", "value":{"kind":"uint", "maximum":"255", "value":amount.to_string()}},
            {"name":"okay", "value":{"kind":"bool", "value":okay}}
        ]
    })
}

fn context(host: &Host<'_>, attempt: &str) -> Result<host::Context> {
    let mut ctx = host.context(attempt, false)?;
    for capability in &mut ctx.capabilities {
        if capability.id == "private" {
            capability.operations = vec![host::STAGE.into()];
        }
    }
    let (name, operation, capability, schema) = PROVIDER;
    ctx.capabilities.push(host::Capability {
        id: capability.into(),
        namespace: host.namespace.into(),
        key_prefix: "lookup/".into(),
        operations: vec![operation.into()],
    });
    ctx.operations.push(host::Operation {
        operation: operation.into(),
        argument_schema: BTreeMap::from([("request".into(), schema.into())]),
        result_schema: schema.into(),
    });
    ctx.providers.push(host::Provider {
        input: name.into(),
        operation: operation.into(),
        capability: capability.into(),
        arguments: BTreeMap::new(),
    });
    Ok(ctx)
}

fn check_callback(request: &Json, private: &Json, argument: &Json) -> Result<()> {
    ensure!(
        request["arguments"] == json!([{"name":"request","type":PROVIDER.3}])
            && private["arguments"] == json!({"request":argument}),
        "wrong PairWitness provider argument"
    );
    ensure!(
        private["invocationWrites"] == json!({}),
        "PairWitness staged before the callback"
    );
    Ok(())
}

fn run_source(execution: &mut WitnessExecution, attempt: &str, argument: &Json) -> Result<()> {
    let pending = execution.advance()?;
    ensure!(
        pending["status"] == "need_host",
        "missing PairWitness callback"
    );
    let request = &pending["request"];
    let private = execution.private_request()?;
    check_callback(request, &private, argument)?;
    let answer = pair(14, true);
    let reply = GeneratedBinding::reply(request, attempt, PROVIDER, answer.clone())?;
    ensure!(
        execution.resume_typed(reply)?["status"] == "ready",
        "PairWitness callback failed"
    );
    let done = execution.advance()?;
    ensure!(
        done["status"] == "completed" && done["result"] == answer,
        "wrong PairWitness source result"
    );
    Ok(())
}

fn check_committed(revision: &str, private: Option<Json>) -> Result<()> {
    ensure!(
        revision == "r2",
        "expected exactly one PairWitness private call commit"
    );
    let value = private.context("PairWitness private write absent after reopen")?;
    ensure!(
        value == json!({"type":"UIntRange<256>","value":TOTAL}),
        "wrong committed PairWitness stage"
    );
    Ok(())
}

pub(super) async fn call(
    host: &Host<'_>,
    target: &WitnessContractTarget,
    initial: CurrentStateContext,
    parameters: &TrustedParameters,
    ttl: u64,
    descriptor: &[u8],
    plan: &Plan,
) -> Result<Map<String, Json>> {
    ensure!(
        host.private_value()?.is_none(),
        "deployment changed PairWitness private state"
    );
    let operation = target.operation("claim", parameters, ttl)?;
    let attempt = attempt_id();
    let mut current = Some(initial);
    let argument = pair(7, true);
    let mut execution = WitnessExecution::begin_contract_operation(
        &operation,
        &mut current,
        BTreeMap::from([
            ("expected".into(), json!(TOTAL)),
            ("request".into(), argument.clone()),
        ]),
        context(host, &attempt)?,
        parameters,
        &host.node.sync()?.state.parameters,
    )?;
    run_source(&mut execution, &attempt, &argument)?;
    ensure!(
        host.private_value()?.is_none(),
        "PairWitness source staged a durable write"
    );
    let mut proof = execution.prepare_contract_proof(&mut OsRng)?;
    let mut proved = proof
        .prove(
            &LocalProver::new(StdRng::from_entropy()),
            parameters,
            1_048_576,
            pending(),
        )
        .await?;
    ensure!(
        proved.contract_address() == target.contract_address(),
        "wrong PairWitness proof target"
    );
    ensure!(
        host.private_value()?.is_none(),
        "PairWitness proof staged a durable write"
    );
    let expected_state = create_state(plan, &BTreeMap::from([("total".into(), json!(TOTAL))]))?;
    let (_, receipt, recovery) = host
        .finalize_with_restart(
            proved.start_call_client(descriptor)?,
            &expected_state,
            Some(TOTAL),
            Some((target, &attempt, descriptor)),
        )
        .await?;
    ensure!(
        receipt["event"] == "Call" && receipt["contractAddress"] == target.contract_address(),
        "wrong finalized PairWitness call"
    );
    let finalized = host
        .node
        .finalized_contract_state(target.contract_address())?;
    let state_sha = artifacts::digest(&finalized.bytes);
    ensure!(
        receipt["contractStateSha256"] == state_sha
            && receipt["contractStateBytes"] == finalized.bytes.len(),
        "PairWitness call receipt differs from finalized bytes"
    );
    let reopened = DirectoryJournal::new(
        Path::new(&required_env("NOCTIUM_TYPED_WITNESS_JOURNAL")?),
        Duration::from_secs(2),
    )
    .map_err(|_| anyhow!("PairWitness journal reopen failed"))?;
    let revision = reopened
        .revision(host.namespace)
        .map_err(|_| anyhow!("PairWitness revision missing"))?;
    check_committed(
        &revision,
        reopened
            .private_value(host.namespace, KEY)
            .map_err(|_| anyhow!("PairWitness durable write unavailable"))?,
    )?;
    let (code, metadata) = host.node.runtime_fingerprint();
    Ok(Map::from_iter([
        ("runtimeCodeFingerprint".into(), json!(code)),
        ("runtimeMetadataFingerprint".into(), json!(metadata)),
        ("k".into(), json!(parameters.k())),
        ("providerCalls".into(), json!(["pair"])),
        ("total".into(), json!(TOTAL)),
        ("privateValueMatchesTotal".into(), json!(true)),
        ("privateCommits".into(), json!(1)),
        ("privateCommitAfterFinality".into(), json!(true)),
        ("receipt".into(), receipt),
        (
            "recovery".into(),
            json!(recovery.context("missing PairWitness recovery evidence")?),
        ),
        (
            "exactState".into(),
            json!({"bytes": finalized.bytes.len(), "sha256": state_sha}),
        ),
    ]))
}

#[test]
#[ignore = "requires the authenticated PairWitness bundle and local K9 parameters"]
fn pair_witness_preflight() -> Result<()> {
    let pin = required_env("NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256")?;
    let bundle = artifacts::verify(
        Path::new(&required_env("NOCTIUM_TYPED_WITNESS_BUNDLE")?),
        Some(&pin),
    )?;
    check_bundle(&bundle, &pin)?;
    let cache = ProofCache::new(
        required_env("NOCTIUM_TYPED_WITNESS_PARAMETER_CACHE")?.into(),
        "http://127.0.0.1:39944".parse()?,
    )?;
    let parameters = block_on(cache.parameters(super::EXPECTED_K))?;
    ensure!(
        parameters.sha256() == EXPECTED_PARAMETERS_SHA256,
        "wrong PairWitness K9 parameters"
    );
    let bundles = ContractBundleSet::new(vec![bundle])?;
    ensure!(
        bundles.contract_name() == "TypedWitness.PairWitness"
            && bundles.len() == 1
            && bundles.operation("claim").is_some(),
        "crossed PairWitness operation map"
    );
    Ok(())
}

#[test]
#[ignore = "requires an explicitly supplied disposable node and authenticated PairWitness bundle"]
fn pair_witness_funded_finality() -> Result<()> {
    let report = block_on(run(Scenario::Pair))?;
    println!("NOCTIUM_PAIR_WITNESS_FINALITY={report}");
    Ok(())
}

#[test]
fn pair_witness_checks_callback_and_committed_stage() -> Result<()> {
    let request = json!({"arguments":[{"name":"request","type":PROVIDER.3}]});
    let argument = pair(7, true);
    let mut private = json!({"arguments":{"request":argument},"invocationWrites":{}});
    check_callback(&request, &private, &argument)?;
    refused(
        check_callback(&request, &private, &pair(7, false)),
        "wrong PairWitness provider argument",
    );
    private["invocationWrites"] = json!({"cache/last":{"type":"UIntRange<256>","value":TOTAL}});
    refused(
        check_callback(&request, &private, &argument),
        "PairWitness staged before the callback",
    );
    let write = json!({"type":"UIntRange<256>","value":TOTAL});
    check_committed("r2", Some(write.clone()))?;
    refused(
        check_committed("r1", Some(write)),
        "expected exactly one PairWitness private call commit",
    );
    refused(
        check_committed("r2", Some(json!({"type":"Native","value":TOTAL}))),
        "wrong committed PairWitness stage",
    );
    Ok(())
}

#[test]
fn pair_witness_statement_has_exact_impact_fields() -> Result<()> {
    let plan: Plan = serde_json::from_slice(include_bytes!(
        "../fixtures/witness/321/TypedWitness.PairWitness.claim.impact.json"
    ))?;
    let initial = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))]))?;
    let inputs = BTreeMap::from([
        ("expected".into(), json!(TOTAL)),
        ("request.amount".into(), json!("7")),
        ("request.okay".into(), json!("1")),
        ("$helper7".into(), json!(TOTAL)),
        ("$helper8".into(), json!("1")),
    ]);
    let execution = noctium_runtime::prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(
        execution.preimage.public_transcript_inputs,
        expected_impact(TOTAL)?
    );
    assert!(execution.preimage.inputs.is_empty());
    assert_eq!(
        execution.preimage.private_transcript,
        [7u64, 1, 14, 1].map(Fr::from)
    );
    Ok(())
}
