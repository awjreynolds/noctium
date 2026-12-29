//! Selected PrivateClaim deployment identity qualification. The public controller must
//! first replay the independently pinned issue56 authority through its trusted checker.
use crate::{
    Db, Plan,
    artifacts::{Role, VerifiedBundle},
    client::{
        ContractEvent, FinalizedReceipt, NetworkPolicy, PublicTransactionReference, Snapshot,
    },
    localnet::Node,
    proof::TrustedParameters,
};
use anyhow::{Context, Result, anyhow, ensure};
use ledger::structure::{ContractAction, PedersenDowngradeable, ProofVersioned, Transaction};
use onchain_runtime::{
    context::QueryContext, cost_model::CostModel, state::ContractState, transcript::Transcript,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value as Json, json};
use serialize::{Deserializable, Serializable, Tagged, tagged_deserialize, tagged_serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

pub const GUARANTEE: &str = "PrivateClaimDeploymentIdentity/v1";
pub const SOURCE_POLICY: &str = "Noctium.PrivateClaimVerification.policy";
pub const NATIVE_POLICY: &str = "Noctium.PrivateClaimNativePrivacy.policy";
pub fn hash(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}
pub fn encode<T: Serializable + Tagged>(value: &T) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    tagged_serialize(value, &mut out)?;
    Ok(out)
}
pub fn decode<T: Deserializable + Tagged>(bytes: &[u8]) -> Result<T> {
    Ok(tagged_deserialize(bytes)?)
}
fn pin(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Specification {
    pub schema_version: u32,
    pub guarantee_version: String,
    pub authority_sha256: String,
    pub source_commit: String,
    pub source_tree: String,
    pub compiler_digest: String,
    pub entrypoint: String,
    pub initialization: BTreeMap<String, Json>,
    pub policy: NetworkPolicy,
    pub ledger_parameters_sha256: String,
    pub ledger_parameters_block_hash: String,
    pub ledger_parameters_height: u64,
    pub ledger_price_policy: String,
    pub srs_sha256: String,
    pub native_toolchain_sha256: String,
    pub runtime_code_hash: String,
    pub metadata_sha256: String,
}
impl Specification {
    pub fn validate(&self) -> Result<()> {
        ensure!(
            self.schema_version == 1 && self.guarantee_version == GUARANTEE,
            "unsupported_deployment_guarantee"
        );
        ensure!(self.entrypoint == "claim", "wrong_deployment_target");
        self.policy.validate()?;
        ensure!(
            pin(&self.ledger_parameters_block_hash)
                && self.ledger_price_policy == "adaptive-fee-prices-v1",
            "invalid_parameter_reference_policy"
        );
        for x in [
            &self.authority_sha256,
            &self.ledger_parameters_sha256,
            &self.srs_sha256,
            &self.native_toolchain_sha256,
            &self.runtime_code_hash,
            &self.metadata_sha256,
            &self.compiler_digest,
        ] {
            ensure!(pin(x), "invalid_deployment_pin");
        }
        for x in [&self.source_commit, &self.source_tree] {
            ensure!(
                x.len() == 40
                    && x.bytes()
                        .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)),
                "invalid_source_revision"
            );
        }
        ensure!(
            self.initialization.len() == 3
                && self.initialization.contains_key("acceptedRoot")
                && self.initialization.contains_key("campaignId")
                && self.initialization.get("spent") == Some(&json!([])),
            "invalid_public_initialization"
        );
        Ok(())
    }
}
pub struct QualifiedMaterial<'a> {
    pub bundle: &'a VerifiedBundle,
    pub plan: Plan,
    pub parameters: TrustedParameters,
    initial: ContractState<Db>,
    verifier_parameters: transient_crypto::proofs::ParamsVerifier,
    ledger_parameters: ledger::structure::LedgerParameters,
    pub identity: Json,
}
impl QualifiedMaterial<'_> {
    pub fn initial_bytes(&self) -> Result<Vec<u8>> {
        encode(&self.initial)
    }
    pub fn check_parameter_reference(&self, spec: &Specification, node: &Node) -> Result<()> {
        let bytes = node.finalized_ledger_parameters_at(
            &spec.ledger_parameters_block_hash,
            spec.ledger_parameters_height,
        )?;
        ensure!(
            bytes == encode(&self.ledger_parameters)?
                && hash(&bytes) == spec.ledger_parameters_sha256,
            "historical_ledger_parameter_mismatch"
        );
        Ok(())
    }
    pub fn check_live(
        &self,
        spec: &Specification,
        snapshot: &Snapshot,
        fingerprint: (String, String),
    ) -> Result<FundingQuote> {
        spec.policy.check(&snapshot.chain)?;
        ensure!(
            fingerprint == (spec.runtime_code_hash.clone(), spec.metadata_sha256.clone()),
            "runtime_identity_mismatch"
        );
        let actual = &*snapshot.state.parameters;
        check_non_price_parameters(&self.ledger_parameters, actual)?;
        Ok(FundingQuote {
            block_hash: snapshot.finalized_hash.clone(),
            height: snapshot.height,
            ledger_parameters_hex: hex::encode(encode(actual)?),
            ledger_parameters_sha256: hash(&encode(actual)?),
        })
    }
    pub fn check_initial(&self, bytes: &[u8]) -> Result<()> {
        check_initial_state(&self.initial, bytes)
    }
    pub fn check_revision(&self, bytes: &[u8]) -> Result<()> {
        check_operation_revision(&self.initial, bytes)
    }
}
fn check_non_price_parameters(
    expected: &ledger::structure::LedgerParameters,
    actual: &ledger::structure::LedgerParameters,
) -> Result<()> {
    let mut allowed = expected.clone();
    allowed.fee_prices = actual.fee_prices.clone();
    ensure!(
        encode(&allowed)? == encode(actual)?,
        "non_price_ledger_parameters_changed"
    );
    Ok(())
}

fn check_initial_state(expected: &ContractState<Db>, bytes: &[u8]) -> Result<()> {
    ensure!(
        bytes == encode(expected)?,
        "initial_contract_state_mismatch"
    );
    Ok(())
}
fn check_operation_revision(expected: &ContractState<Db>, bytes: &[u8]) -> Result<()> {
    let observed: ContractState<Db> = decode(bytes)?;
    ensure!(encode(&observed)? == bytes, "noncanonical_contract_state");
    ensure!(
        observed.operations == expected.operations
            && observed.maintenance_authority == expected.maintenance_authority,
        "deployed_operation_revision_changed"
    );
    Ok(())
}

fn check_state_after_transcripts<'a>(
    before: &[u8],
    transcripts: impl Iterator<Item = &'a Transcript<Db>>,
    cost: &CostModel,
    after: &[u8],
) -> Result<()> {
    let mut expected: ContractState<Db> = decode(before)?;
    let mut context = QueryContext::new(expected.data.clone(), Default::default());
    for transcript in transcripts {
        context = context
            .run_transcript(transcript, cost)
            .map_err(|error| anyhow!("{error}").context("call_transcript_rejected"))?
            .context;
    }
    expected.data = context.state;
    ensure!(encode(&expected)? == after, "call_state_mismatch");
    Ok(())
}

/// Independently regenerate both keys from the audited CALL bytes and pinned SRS.
/// The CLI producer's output is compared, never treated as corresponding merely
/// because a manifest happens to list a circuit hash and key hashes together.
/// `chain_parameters` are the bytes that the chain held at the block named in `spec`.
pub async fn qualify<'a>(
    spec: &Specification,
    authority_bytes: &[u8],
    bundle: &'a VerifiedBundle,
    srs: &[u8],
    native_toolchain: &[u8],
    chain_parameters: &[u8],
) -> Result<QualifiedMaterial<'a>> {
    spec.validate()?;
    ensure!(
        hash(authority_bytes) == spec.authority_sha256,
        "external_authority_mismatch"
    );
    ensure!(
        hash(native_toolchain) == spec.native_toolchain_sha256,
        "native_toolchain_pin_mismatch"
    );
    let authority = validate_authority_bundle(spec, authority_bytes, bundle)?;
    let native = validate_native_toolchain(native_toolchain, bundle)?;
    let (ledger_parameters, plan_bytes) = validate_chain_and_plan(spec, chain_parameters, bundle)?;
    let parameters = TrustedParameters::from_bytes(srs, bundle.key_size()?.k, &spec.srs_sha256)?;
    let verifier = bundle
        .check_keys(&parameters)
        .context("independent_native_keygen_mismatch")?;
    let plan: Plan = serde_json::from_slice(plan_bytes)?;
    let initial = initial_contract_state(spec, &plan, &verifier)?;
    let identity = qualification_identity(spec, bundle, &authority, &native, &initial)?;
    Ok(QualifiedMaterial {
        bundle,
        plan,
        parameters,
        initial,
        ledger_parameters,
        verifier_parameters: transient_crypto::proofs::ParamsVerifier::read(srs)?,
        identity,
    })
}

fn validate_authority_bundle(
    spec: &Specification,
    authority_bytes: &[u8],
    bundle: &VerifiedBundle,
) -> Result<Json> {
    let authority: Json = serde_json::from_slice(authority_bytes)?;
    let build = &authority["build"];
    ensure!(
        authority["schemaVersion"] == 1 && authority["compiledContractVerified"] == false,
        "unsupported_source_authority"
    );
    ensure!(
        build["sourceCommit"] == spec.source_commit
            && build["sourceTree"] == spec.source_tree
            && build["sourcePolicy"] == SOURCE_POLICY
            && build["nativePolicy"] == NATIVE_POLICY,
        "audited_source_identity_mismatch"
    );
    ensure!(
        bundle.authenticated_manifest_sha256().is_some()
            && bundle.manifest().compiler.source_digest == spec.compiler_digest,
        "bundle_compiler_digest_mismatch"
    );
    for (role, name) in [
        (Role::Circuit, "PrivateClaim.claim.zkir"),
        (Role::Plan, "PrivateClaim.claim.impact.json"),
        (Role::Profile, "target-profile.json"),
        (Role::Metadata, "noctium.json"),
    ] {
        ensure!(
            authority["record"]["artifacts"][name].as_str()
                == Some(hash(bundle.file(role)?).as_str()),
            "audited_artifact_bytes_mismatch"
        );
    }
    ensure!(
        authority["record"]["source"]["files"]["examples/PrivateClaim.lean"].as_str()
            == Some(hash(bundle.source("examples/PrivateClaim.lean")?).as_str()),
        "audited_source_bytes_mismatch"
    );
    Ok(authority)
}

fn validate_native_toolchain(native_toolchain: &[u8], bundle: &VerifiedBundle) -> Result<Json> {
    let native: Json = serde_json::from_slice(native_toolchain)?;
    let retained: Json = serde_json::from_slice(bundle.file(Role::Toolchain)?)?;
    for key in [
        "repository",
        "revision",
        "rust",
        "host",
        "version",
        "binarySha256",
        "cargoLockSha256",
        "command",
        "requestedVersion",
        "releaseLabel",
        "expectedCliVersion",
    ] {
        ensure!(
            native[key] == retained[key],
            "native_toolchain_association_mismatch"
        );
    }
    ensure!(
        native["revision"] == crate::profile::REVISION,
        "native_source_revision_mismatch"
    );
    Ok(native)
}

fn validate_chain_and_plan<'a>(
    spec: &Specification,
    chain_parameters: &[u8],
    bundle: &'a VerifiedBundle,
) -> Result<(ledger::structure::LedgerParameters, &'a [u8])> {
    ensure!(
        hash(chain_parameters) == spec.ledger_parameters_sha256,
        "ledger_parameter_pin_mismatch"
    );
    let ledger_parameters = crate::chain_parameters::decode_chain_parameters(chain_parameters)?;
    let plan_bytes = bundle.file(Role::Plan)?;
    let plan: Json = serde_json::from_slice(plan_bytes)?;
    ensure!(
        plan["contractName"] == "PrivateClaim" && plan["entrypoint"] == spec.entrypoint,
        "entrypoint_mismatch"
    );
    Ok((ledger_parameters, plan_bytes))
}

fn initial_contract_state(
    spec: &Specification,
    plan: &Plan,
    verifier: &crate::circuit_keys::CircuitVerifier,
) -> Result<ContractState<Db>> {
    let mut initial = ContractState::<Db>::default();
    initial.data = crate::create_state(plan, &spec.initialization)?;
    initial.operations = initial.operations.insert(
        onchain_runtime::state::EntryPointBuf(spec.entrypoint.as_bytes().to_vec()),
        verifier.operation(),
    );
    Ok(initial)
}

fn qualification_identity(
    spec: &Specification,
    bundle: &VerifiedBundle,
    authority: &Json,
    native: &Json,
    initial: &ContractState<Db>,
) -> Result<Json> {
    Ok(
        json!({"guaranteeVersion":GUARANTEE,"compilerDigest":spec.compiler_digest,"externalAuthoritySha256":spec.authority_sha256,"build":authority["build"],"sourceRecord":authority["record"],"certificateSha256":authority["certificateSha256"],"sourcePolicy":SOURCE_POLICY,"nativePolicy":NATIVE_POLICY,"profile":crate::profile::target_json(),"nativeSourceRevision":crate::profile::REVISION,"ledgerRevision":crate::LEDGER_REVISION,"manifestSha256":bundle.authenticated_manifest_sha256(),"callCircuitSha256":hash(bundle.file(Role::Circuit)?),"planSha256":hash(bundle.file(Role::Plan)?),"proverKeySha256":hash(bundle.file(Role::ProverKey)?),"verifierKeySha256":hash(bundle.file(Role::VerifierKey)?),"ledgerParametersSha256":spec.ledger_parameters_sha256,"ledgerParametersBlockHash":spec.ledger_parameters_block_hash,"ledgerParametersHeight":spec.ledger_parameters_height,"ledgerPricePolicy":spec.ledger_price_policy,"srsSha256":spec.srs_sha256,"nativeToolchain":native,"independentRustKeyRegenerationMatched":true,"initialContractStateSha256":hash(&encode(initial)?),"businessSpecificationReviewed":false,"universalCompilerVerified":false}),
    )
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct FundingQuote {
    pub block_hash: String,
    pub height: u64,
    pub ledger_parameters_hex: String,
    pub ledger_parameters_sha256: String,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ObservedTransaction {
    pub native_transaction_hex: String,
    pub after_height: u64,
    pub funding_quote: FundingQuote,
    pub receipt: FinalizedReceipt,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct DeploymentRecord {
    pub schema_version: u32,
    pub guarantee_version: String,
    pub specification_sha256: String,
    pub material_identity: Json,
    pub address: String,
    pub deployment: ObservedTransaction,
    pub call: ObservedTransaction,
}
fn receipt_identity(expected: &FinalizedReceipt, actual: &FinalizedReceipt) -> Result<()> {
    ensure!(
        expected.chain == actual.chain
            && expected.block_hash == actual.block_hash
            && expected.height == actual.height
            && expected.extrinsic_hash == actual.extrinsic_hash
            && expected.extrinsic_index == actual.extrinsic_index
            && expected.transaction_id == actual.transaction_id
            && expected.intent_id == actual.intent_id
            && expected.contract_address == actual.contract_address
            && expected.event == actual.event
            && expected.contract_state == actual.contract_state,
        "finalized_reference_mismatch"
    );
    Ok(())
}
/// Public proof/deployment verification. No seed, witness configuration or private journal.
pub fn observe_record(
    spec: &Specification,
    specification_bytes: &[u8],
    material: &QualifiedMaterial<'_>,
    record: &DeploymentRecord,
    expected_address: &str,
    node: &Node,
) -> Result<Json> {
    ensure!(
        record.schema_version == 1
            && record.guarantee_version == GUARANTEE
            && record.specification_sha256 == hash(specification_bytes)
            && record.material_identity == material.identity,
        "deployment_record_identity_mismatch"
    );
    ensure!(
        record.address == expected_address,
        "expected_address_mismatch"
    );
    material.check_initial(&record.deployment.receipt.contract_state)?;
    let mut observations = Vec::new();
    for (item, event) in [
        (&record.deployment, ContractEvent::Deploy),
        (&record.call, ContractEvent::Call),
    ] {
        ensure!(
            item.native_transaction_hex.len() <= 8 * 1024 * 1024,
            "public_transaction_limit"
        );
        let bytes = hex::decode(&item.native_transaction_hex)?;
        ensure!(
            item.funding_quote.height == item.after_height,
            "funding_quote_reference_mismatch"
        );
        let quoted = hex::decode(&item.funding_quote.ledger_parameters_hex)?;
        ensure!(
            hash(&quoted) == item.funding_quote.ledger_parameters_sha256,
            "funding_quote_hash_mismatch"
        );
        ensure!(
            node.finalized_ledger_parameters_at(
                &item.funding_quote.block_hash,
                item.funding_quote.height
            )? == quoted,
            "funding_quote_history_mismatch"
        );
        let actual: ledger::structure::LedgerParameters = decode(&quoted)?;
        check_non_price_parameters(&material.ledger_parameters, &actual)?;
        let reference = PublicTransactionReference::from_bytes(
            spec.policy.clone(),
            &bytes,
            item.after_height,
            &item.receipt.contract_state,
        )?;
        reference.check_receipt(&item.receipt)?;
        ensure!(
            reference.contract_address() == expected_address && reference.event() == event,
            "native_action_identity_mismatch"
        );
        let native: crate::funding::SealedTransaction = decode(&bytes)?;
        if let Transaction::Standard(stx) = native {
            let intent = stx
                .intents
                .get(&crate::funding::CONTRACT_SEGMENT)
                .ok_or_else(|| anyhow!("missing_contract_intent"))?;
            if let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() {
                ensure!(
                    call.entry_point.0 == spec.entrypoint.as_bytes(),
                    "observed_entrypoint_mismatch"
                );
                let ProofVersioned::V4(proof) = &call.proof else {
                    return Err(anyhow!("observed_proof_version_mismatch"));
                };
                let operation = material
                    .initial
                    .operations
                    .get(&onchain_runtime::state::EntryPointBuf(
                        spec.entrypoint.as_bytes().to_vec(),
                    ))
                    .ok_or_else(|| anyhow!("missing_expected_operation"))?;
                operation.v4_vk().ok_or_else(||anyhow!("missing_expected_verifier"))?.verify(&material.verifier_parameters,proof,call.public_inputs(<transient_crypto::commitment::PureGeneratorPedersen as PedersenDowngradeable<Db>>::downgrade(&intent.binding_commitment))?.into_iter())?;
                check_state_after_transcripts(
                    &record.deployment.receipt.contract_state,
                    call.guaranteed_transcript
                        .iter()
                        .chain(call.fallible_transcript.iter())
                        .map(|transcript| &**transcript),
                    &material.ledger_parameters.cost_model.runtime_cost_model,
                    &item.receipt.contract_state,
                )?;
            }
        }
        let actual = node
            .observe_public_reference(&reference)?
            .ok_or_else(|| anyhow!("finalized_reference_not_found"))?;
        receipt_identity(&item.receipt, &actual)?;
        material.check_revision(&actual.contract_state)?;
        observations.push(json!({"event":format!("{event:?}"),"transactionId":actual.transaction_id,"blockHash":actual.block_hash,"height":actual.height,"extrinsicIndex":actual.extrinsic_index,"extrinsicHash":actual.extrinsic_hash,"contractStateSha256":hash(&actual.contract_state)}));
    }
    ensure!(
        record.deployment.receipt.height < record.call.receipt.height,
        "deployment_call_order_mismatch"
    );
    let current = node.finalized_contract_state(expected_address)?;
    material.check_revision(&current.bytes)?;
    Ok(
        json!({"status":"selected-private-claim-deployment-identity-qualified","guaranteeVersion":GUARANTEE,"address":expected_address,"observations":observations,"currentFinalizedHash":current.block_hash,"currentFinalizedHeight":current.height,"currentOperationRevisionMatched":true,"publicOnly":true,"nativeKeygenAndImplementationAssumptionsRequired":true,"trustedNodeFinalityRequired":true,"consensusLightClient":false,"businessSpecificationReviewed":false,"universalCompilerVerified":false}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit_keys::while_too_large;
    use crate::{
        bundles::{Fixture, parameters::TestParameters},
        field_value,
        refusal::refused,
    };
    use base_crypto::{
        cost_model::{CostDuration, RunningCost},
        fab::AlignedValue,
    };
    use futures::executor::block_on;
    use midnight_proofs::utils::SerdeFormat;
    use onchain_runtime::{
        ops::{Key, Op},
        state::{ChargedState, ContractOperation, StateValue},
    };
    use storage::{arena::Sp, storage::HashMap};
    use transient_crypto::{curve::Fr, proofs::ParamsProverProvider};

    fn specification() -> Specification {
        Specification {
            schema_version: 1,
            guarantee_version: GUARANTEE.into(),
            authority_sha256: "1".repeat(64),
            source_commit: "c".repeat(40),
            source_tree: "2".repeat(40),
            compiler_digest: "c".repeat(64),
            entrypoint: "claim".into(),
            initialization: BTreeMap::from([
                ("acceptedRoot".into(), json!("1")),
                ("campaignId".into(), json!("9")),
                ("spent".into(), json!([])),
            ]),
            policy: NetworkPolicy {
                network_id: "undeployed".into(),
                genesis: "1".repeat(64),
                spec_version: 3_000_000,
                transaction_version: 4,
                profile: crate::profile::NAME.into(),
                max_dust: 1,
            },
            ledger_parameters_sha256: "1".repeat(64),
            ledger_parameters_block_hash: "1".repeat(64),
            ledger_parameters_height: 1,
            ledger_price_policy: "adaptive-fee-prices-v1".into(),
            srs_sha256: "1".repeat(64),
            native_toolchain_sha256: "1".repeat(64),
            runtime_code_hash: "1".repeat(64),
            metadata_sha256: "1".repeat(64),
        }
    }

    fn claim_authority(spec: &Specification, bundle: &VerifiedBundle) -> Vec<u8> {
        let digest = |role| hash(bundle.file(role).unwrap());
        let source = bundle.source("examples/PrivateClaim.lean").unwrap();
        json!({
            "schemaVersion": 1, "compiledContractVerified": false,
            "build": {
                "sourceCommit": spec.source_commit, "sourceTree": spec.source_tree,
                "sourcePolicy": SOURCE_POLICY, "nativePolicy": NATIVE_POLICY,
            },
            "record": {
                "source": {"files": {"examples/PrivateClaim.lean": hash(source)}},
                "artifacts": {
                    "PrivateClaim.claim.zkir": digest(Role::Circuit),
                    "PrivateClaim.claim.impact.json": digest(Role::Plan),
                    "target-profile.json": digest(Role::Profile),
                    "noctium.json": digest(Role::Metadata),
                },
            },
        })
        .to_string()
        .into_bytes()
    }

    fn claim_fixture(conditions: usize) -> Fixture {
        let fixture = Fixture::of("PrivateClaim");
        let mut plan = fixture.json("entry.impact.json");
        plan["state"] = json!([
            {"name": "acceptedRoot", "kind": {"cell": "Native"}},
            {"name": "campaignId", "kind": {"cell": "Native"}},
            {"name": "spent", "kind": {"map": ["Native", "Bool"]}},
        ]);
        std::fs::write(fixture.path("entry.impact.json"), plan.to_string()).unwrap();
        fixture.assemble_with_conditions(&[("claim", conditions)]);
        fixture
    }

    fn qualified(fixture: &Fixture) -> Result<Json> {
        qualified_by(specification(), fixture)
    }

    fn qualified_by(mut spec: Specification, fixture: &Fixture) -> Result<Json> {
        let mut srs = Vec::new();
        let parameters = block_on(TestParameters.get_params(9)).unwrap();
        parameters.0.write(&mut srs, SerdeFormat::RawBytes).unwrap();
        let bundle = fixture.verified("claim");
        let toolchain = bundle.file(Role::Toolchain).unwrap();
        let authority = claim_authority(&spec, &bundle);
        spec.authority_sha256 = hash(&authority);
        spec.srs_sha256 = hash(&srs);
        spec.native_toolchain_sha256 = hash(toolchain);
        let chain = encode(&ledger::structure::INITIAL_PARAMETERS).unwrap();
        spec.ledger_parameters_sha256 = hash(&chain);
        block_on(qualify(&spec, &authority, &bundle, &srs, toolchain, &chain))
            .map(|material| material.identity)
    }

    #[test]
    fn invalid_specification_is_rejected_before_external_material() {
        let fixture = claim_fixture(2);
        let bundle = fixture.verified("claim");
        let mut spec = specification();
        spec.entrypoint = "other".into();
        let error = block_on(qualify(&spec, &[], &bundle, &[], &[], &[]))
            .err()
            .unwrap();
        assert_eq!(format!("{error:#}"), "wrong_deployment_target");
    }

    #[test]
    fn a_deployment_with_another_key_or_compiler_does_not_qualify() {
        let fixture = claim_fixture(2);
        assert_eq!(
            qualified(&fixture).unwrap()["compilerDigest"],
            specification().compiler_digest
        );
        let of_another_compiler = Specification {
            compiler_digest: "3".repeat(64),
            ..specification()
        };
        refused(
            qualified_by(of_another_compiler, &fixture),
            "bundle_compiler_digest_mismatch",
        );
        fixture.use_verifier_of("claim", 1);
        refused(
            qualified(&fixture),
            "verifier key was not made from this circuit",
        );
    }

    #[test]
    fn a_deployment_of_a_circuit_above_the_largest_k_does_not_qualify() {
        let conditions_of_no_other_test = 8;
        let fixture = claim_fixture(conditions_of_no_other_test);
        qualified(&fixture).unwrap();
        let bundle = fixture.verified("claim");
        let circuit = crate::load_circuit(bundle.file(Role::Circuit).unwrap()).unwrap();
        let refusal = while_too_large(&circuit, || qualified(&fixture)).unwrap_err();
        assert!(refusal.to_string().starts_with("limit_exceeded: "));
    }

    #[test]
    fn adaptive_quote_changes_never_rewrite_the_pinned_historical_bytes() {
        let pinned = ledger::structure::INITIAL_PARAMETERS.clone();
        let original = encode(&pinned).unwrap();
        let mut live = pinned.clone();
        live.fee_prices.overall_price = base_crypto::cost_model::FixedPoint::ONE;
        assert_ne!(encode(&live).unwrap(), original);
        check_non_price_parameters(&pinned, &live).unwrap();
        live.global_ttl = base_crypto::time::Duration::from_secs(1);
        refused(
            check_non_price_parameters(&pinned, &live),
            "non_price_ledger_parameters_changed",
        );
        assert_eq!(encode(&pinned).unwrap(), original);
    }
    #[test]
    fn full_initial_state_and_operation_revision_are_distinct_checks() {
        let initial = ContractState::<Db>::default();
        check_initial_state(&initial, &encode(&initial).unwrap()).unwrap();
        let mut changed = initial.clone();
        changed.maintenance_authority.counter += 1;
        refused(
            check_initial_state(&initial, &encode(&changed).unwrap()),
            "initial_contract_state_mismatch",
        );
        refused(
            check_operation_revision(&initial, &encode(&changed).unwrap()),
            "deployed_operation_revision_changed",
        );
        let mut changed = initial.clone();
        changed.operations = changed.operations.insert(
            onchain_runtime::state::EntryPointBuf(b"other".to_vec()),
            ContractOperation::new(None, None),
        );
        refused(
            check_operation_revision(&initial, &encode(&changed).unwrap()),
            "deployed_operation_revision_changed",
        );
        let mut changed = initial.clone();
        changed.balance = changed
            .balance
            .insert(coin_structure::coin::TokenType::Dust, 1);
        refused(
            check_initial_state(&initial, &encode(&changed).unwrap()),
            "initial_contract_state_mismatch",
        );
        let mut trailing = encode(&initial).unwrap();
        trailing.push(0);
        refused(
            check_operation_revision(&initial, &trailing),
            "Not all bytes read deserializing 'midnight:contract-state[v9]:'; 1 bytes remaining",
        );
    }
    #[test]
    fn a_claim_must_leave_the_state_that_its_proved_transcript_writes() {
        let cell = |value: AlignedValue| StateValue::Cell(Sp::new(value));
        let contract = |spent: Option<AlignedValue>, campaign: u64| {
            let mut entries = HashMap::new();
            if let Some(value) = spent {
                entries = entries.insert(field_value(Fr::from(7u64)), cell(value));
            }
            let slots = vec![
                cell(field_value(Fr::from(campaign))),
                StateValue::Map(entries),
            ];
            encode(&ContractState::<Db> {
                data: ChargedState::new(StateValue::Array(slots.into())),
                ..Default::default()
            })
            .unwrap()
        };
        let push = |value: AlignedValue, storage| Op::Push {
            storage,
            value: StateValue::Cell(Sp::new(value.try_into().unwrap())),
        };
        let program = vec![
            Op::Idx {
                cached: false,
                push_path: true,
                path: vec![Key::Value(AlignedValue::from(1u8).try_into().unwrap())].into(),
            },
            push(field_value(Fr::from(7u64)), false),
            push(AlignedValue::from(true), true),
            Op::Ins {
                cached: false,
                n: 2,
            },
        ];
        let limit = CostDuration::from_picoseconds(1_000_000_000_000);
        let transcript = Transcript {
            gas: RunningCost {
                read_time: limit,
                compute_time: limit,
                bytes_written: 1 << 20,
                bytes_deleted: 0,
            },
            effects: Default::default(),
            program: program.into(),
            version: None,
        };
        let cost = &ledger::structure::INITIAL_PARAMETERS
            .cost_model
            .runtime_cost_model;
        let before = contract(None, 9);
        let check = |after: &[u8]| {
            check_state_after_transcripts(&before, [&transcript].into_iter(), cost, after)
        };
        check(&contract(Some(AlignedValue::from(true)), 9)).unwrap();
        for wrong in [
            contract(Some(field_value(Fr::from(1u64))), 9),
            contract(Some(AlignedValue::from(false)), 9),
            contract(Some(AlignedValue::from(2u8)), 9),
            contract(Some(AlignedValue::from(true)), 8),
            contract(None, 9),
        ] {
            refused(check(&wrong), "call_state_mismatch");
        }
    }
    #[test]
    fn public_specification_rejects_wrong_scope_and_nonempty_initial_map() {
        let mut spec = specification();
        spec.validate().unwrap();
        spec.entrypoint = "other".into();
        refused(spec.validate(), "wrong_deployment_target");
        spec.entrypoint = "claim".into();
        spec.initialization.insert("spent".into(), json!([true]));
        refused(spec.validate(), "invalid_public_initialization");
        spec.initialization.insert("spent".into(), json!([]));
        spec.policy.profile = "other".into();
        refused(spec.validate(), "noctium_client_Policy");
    }
}
