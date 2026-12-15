use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Recipe, Role, Selection, digest},
    control::Session,
    host::{self, Capability, Limits, Operation, Provider},
    proof::{ContractOperationTarget, LocalProver, TrustedParameters, WitnessContractTarget},
    witness_execution::GeneratedBinding,
    zkir::IrSource,
};
use anyhow::{Context, ensure};
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value, ValueAtom};
use futures::{executor::block_on, future::pending};
use ledger::structure::{ContractAction, ProofPreimageVersioned};
use onchain_runtime::state::{ChargedState, StateValue};
use rand::{SeedableRng, rngs::StdRng};
use std::{
    env, fs,
    path::{Path, PathBuf},
};
use transient_crypto::{curve::Fr, fab::AlignedValueExt, proofs::Zkir};

const PROVIDER: &str = "OpaqueByteWitnessCell.readPrivateBytes";
const OP: &str = "noctium.witness.OpaqueByteWitnessCell.readPrivateBytes.v1";
const SRS: &str = "cf2ad6be7d0fedf5bec2aaa35f6be4aca33053d74268fdf5aa54fcb2891ea6df";
const MANIFEST: &str = "80d17cb23ff6619a87f90cf5da6e7bacd0ad5362b5e07273962c795f65897493";

fn opaque(bytes: &[u8]) -> Json {
    json!({"kind": "opaqueBytes", "values": bytes})
}

async fn bundles(work: &Path, params: &TrustedParameters) -> anyhow::Result<ContractBundleSet> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let selected = work.join("selected");
    let metadata = selected.join("noctium.json");
    ensure!(
        digest(&fs::read(&metadata)?) == MANIFEST,
        "wrong compiler manifest"
    );
    let mut verified = vec![];
    for entry in ["publish", "readBytes"] {
        let stem = format!("OpaqueByteWitnessCell.OpaqueByteWitnessCell.{entry}");
        let mut files = vec![];
        let mut part = |role, name: &str, input| {
            files.push(Selection {
                role,
                name: name.into(),
                input,
            })
        };
        let source = "tests/OpaqueByteWitnessCell.lean";
        part(Role::Source, source, root.join(source));
        part(Role::Metadata, "noctium.json", metadata.clone());
        part(
            Role::Profile,
            "target.json",
            root.join("profiles/midnight-ledger-9-zkir-3.2.1-target.json"),
        );
        part(
            Role::Abi,
            "noctium_runtime.h",
            root.join("runtime/include/noctium_runtime.h"),
        );
        part(
            Role::LedgerParameters,
            "ledger.params",
            root.join("tests/deployment57-public/ledger.params"),
        );
        part(
            Role::Toolchain,
            "native-zkir.json",
            PathBuf::from(env::var("NOCTIUM_CELL_TOOLCHAIN")?),
        );
        for (role, extension) in [
            (Role::Circuit, "zkir"),
            (Role::Plan, "impact.json"),
            (Role::WitnessBinding, "witness.json"),
            (Role::WitnessControl, "witness.control.json"),
        ] {
            if entry == "readBytes" && matches!(role, Role::WitnessBinding | Role::WitnessControl) {
                continue;
            }
            let name = format!("{stem}.{extension}");
            part(role, &name, selected.join(&name));
        }
        let circuit = IrSource::load(fs::read(selected.join(format!("{stem}.zkir")))?.as_slice())?;
        ensure!(circuit.k() == 6);
        let (prover, verifier) = circuit.keygen(params).await?;
        let mut pk = vec![];
        let mut vk = vec![];
        serialize::tagged_serialize(&prover, &mut pk)?;
        serialize::tagged_serialize(&verifier, &mut vk)?;
        for (role, suffix, bytes) in [
            (Role::ProverKey, "prover", pk),
            (Role::VerifierKey, "verifier", vk),
        ] {
            let key = work.join(format!("{entry}.{suffix}"));
            fs::File::create_new(&key)
                .and_then(|mut file| std::io::Write::write_all(&mut file, &bytes))?;
            part(role, &format!("entrypoint.{suffix}"), key);
        }
        let destination = work.join(entry);
        let manifest = artifacts::assemble(
            Recipe {
                schema_version: 1,
                compiler_revision: env::var("NOCTIUM_CELL_REVISION")?,
                files,
            },
            &destination,
        )?;
        let pin = digest(&artifacts::manifest_bytes(&manifest)?);
        verified.push(artifacts::verify(&destination, Some(&pin))?);
    }
    Ok(ContractBundleSet::new(verified)?)
}

// Use the control bound to the actual deployed address and operation. Only
// synthetic, intentionally disclosed bytes cross this test's host boundary.
fn witness(
    operation: &ContractOperationTarget,
    case: u8,
    bytes: &[u8],
) -> anyhow::Result<BTreeMap<String, Json>> {
    let attempt = format!("{:064x}", case + 1);
    let context = host::Context {
        protocol_version: host::PROTOCOL_VERSION,
        namespace: "opaque-cell".into(),
        base_revision: "0".repeat(64),
        attempt_id: attempt.clone(),
        capabilities: vec![
            Capability {
                id: PROVIDER.into(),
                namespace: "opaque-cell".into(),
                key_prefix: "lookup/".into(),
                operations: vec![OP.into()],
            },
            Capability {
                id: "commit".into(),
                namespace: "opaque-cell".into(),
                key_prefix: "claims/".into(),
                operations: vec![host::CAS.into()],
            },
        ],
        operations: vec![Operation {
            operation: OP.into(),
            argument_schema: BTreeMap::from([("caseId".into(), "UIntRange<256>".into())]),
            result_schema: "OpaqueBytes".into(),
        }],
        providers: vec![Provider {
            input: PROVIDER.into(),
            operation: OP.into(),
            capability: PROVIDER.into(),
            arguments: BTreeMap::new(),
        }],
        commit_capability: "commit".into(),
        limits: Limits::default(),
    };
    let id = u64::from(case) + 1;
    let bundle = operation.bundle()?;
    let mut session = Session::from_authenticated_native_target(
        bundle.file(Role::WitnessControl)?,
        BTreeMap::from([("caseId".into(), json!(case.to_string()))]),
        context,
        operation.authenticated_control_target(id)?,
    )?;
    let request = session.advance()?;
    ensure!(request["status"] == "need_host");
    ensure!(session.private_request()?["arguments"] == json!({"caseId":case.to_string()}));
    let reply = |value| {
        GeneratedBinding::reply(
            &request["request"],
            &attempt,
            (PROVIDER, OP, PROVIDER, "OpaqueBytes"),
            value,
        )
    };
    ensure!(
        session
            .resume_typed(reply(json!({"kind":"opaqueString","value":"x"}))?)
            .is_err()
    );
    ensure!(session.advance()? == request);
    session.resume_typed(reply(opaque(bytes))?)?;
    let done = session.advance()?;
    ensure!(done["status"] == "completed" && done["result"] == opaque(bytes));
    let auth = operation.authenticated_control_target(id)?;
    let inputs = session.peek_completed_invocation(
        id,
        &auth.contract_address,
        &auth.entrypoint,
        &auth.control_plan,
        &auth.binding_bytes,
        &auth.relation,
    )?;
    ensure!(
        inputs.values["$helper2"] == opaque(bytes) && inputs.values["caseId"] == case.to_string()
    );
    Ok(inputs.values.clone())
}

fn check_cell(state: &ChargedState<Db>, encoded: &[u8]) -> anyhow::Result<Fr> {
    let StateValue::Array(slots) = state.get_ref() else {
        anyhow::bail!("expected root array")
    };
    let slot = slots.get(0).context("missing bytes slot")?;
    let StateValue::Cell(cell) = &*slot else {
        anyhow::bail!("expected Cell")
    };
    let expected = AlignedValue::new(
        Value(vec![ValueAtom(encoded.to_vec())]),
        Alignment::singleton(AlignmentAtom::Compress),
    )
    .context("invalid expected atom")?;
    ensure!(**cell == expected, "wrong encoded Cell");
    let mut fields = vec![];
    expected.value_only_field_repr(&mut fields);
    ensure!(fields.len() == 1);
    Ok(fields[0])
}

fn record(receipt: &FinalizedReceipt, entry: &str) -> Json {
    json!({"entry":entry, "height":receipt.height, "transactionId":receipt.transaction_id,
        "finalizedHash":receipt.finalized_hash, "stateSha256":digest(&receipt.contract_state)})
}

async fn exercise(funded: bool) -> anyhow::Result<()> {
    ensure!(env::var("NOCTIUM_CELL_MODE")? == if funded { "funded" } else { "offline" });
    let work = PathBuf::from(env::var("NOCTIUM_CELL_WORK")?);
    let cache = ProofCache::new(
        env::var("NOCTIUM_CELL_CACHE")?.into(),
        "https://srs.midnight.network/".parse()?,
    )?;
    let params = cache.parameters(6).await?;
    ensure!(params.sha256() == SRS);
    let set = bundles(&work, &params).await?;
    let pins: BTreeMap<_, _> = set
        .iter()
        .map(|(name, bundle)| {
            (
                name.to_owned(),
                bundle.authenticated_manifest_sha256().unwrap().to_owned(),
            )
        })
        .collect();
    let read = set.operation("readBytes").context("missing read")?;
    let plan: crate::Plan = serde_json::from_slice(read.file(Role::Plan)?)?;
    let circuit = IrSource::load(read.file(Role::Circuit)?)?;
    let live = if funded {
        Some(FundedLedgerTest::connect("http://127.0.0.1:19944", &cache).await?)
    } else {
        None
    };
    let ttl = match &live {
        Some(net) => net
            .node
            .sync()?
            .block
            .tblock
            .to_secs()
            .checked_add(1800)
            .context("expiry")?,
        None => 1_900_000_000,
    };
    let mut rng = StdRng::from_entropy();
    let target = WitnessContractTarget::from_state_config(
        set,
        br#"{"state":{"bytes":{"kind":"opaqueBytes","values":[42]}}}"#,
        ttl,
        &mut rng,
    )?;
    let mut receipts = Vec::new();
    let (initial, mut prior) = if let Some(net) = &live {
        let (token, receipt) = net.deploy(&target, "publish").await?;
        receipts.push(record(&receipt, "deploy"));
        (token, receipt.contract_state)
    } else {
        let deploy = target.deployment_binding("publish")?;
        let predicted = deploy.expected_state();
        (
            deploy.admit_committed_state(predicted, predicted, &"a".repeat(64), true)?,
            predicted.to_vec(),
        )
    };
    check_cell(initial.data_for_test(), &[42, 1])?;
    let mut current = Some(initial);
    for (case, bytes, encoded) in [
        (0, &[][..], &[][..]),
        (1, &[0, 255, 0][..], &[0, 255, 0, 1][..]),
    ] {
        for entry in ["publish", "readBytes"] {
            let op = target.operation(entry, &params, ttl)?;
            let mut inputs = BTreeMap::new();
            if entry == "publish" {
                inputs = witness(&op, case, bytes)?;
            } else {
                let state = current.as_ref().context("missing state")?.data_for_test();
                let projection = check_cell(state, encoded)?;
                let address = ContractAddress(HashOutput(
                    hex::decode(target.contract_address())?
                        .try_into()
                        .ok()
                        .context("bad address")?,
                ));
                let execution = crate::prepare(
                    &plan,
                    &inputs,
                    state,
                    &ledger::structure::INITIAL_PARAMETERS,
                    address,
                )?;
                ensure!(crate::check(&execution, &circuit)? == execution.activity_schedule);
                ensure!(execution.returns_json()["payload"] == opaque(bytes));
                ensure!(execution.preimage.public_transcript_outputs == [projection]);
            }
            let prepared = op.prepare_call(&mut current, &params, inputs, &mut rng)?;
            let native: crate::assembly::NativeIntent =
                native_decode(&prepared.private_intent_bytes()?)?;
            let Some(ContractAction::Call(call)) = native.actions.get(0) else {
                anyhow::bail!("missing call")
            };
            let ProofPreimageVersioned::V2(preimage) = &call.proof else {
                anyhow::bail!("wrong proof version")
            };
            let predicted = prepared.admit_predicted_state_for_test()?;
            let projection = check_cell(predicted.data_for_test(), encoded)?;
            if entry == "publish" {
                ensure!(
                    preimage.public_transcript_inputs[18] == projection
                        && preimage.public_transcript_outputs == [Fr::from(u64::from(case))]
                );
            } else {
                ensure!(preimage.public_transcript_outputs == [projection]);
            }
            let proved = prepared
                .prove(
                    &LocalProver::new(StdRng::from_entropy()),
                    &params,
                    1_048_576,
                    pending(),
                )
                .await?;
            let binding = proved.contract_binding().context("missing state binding")?;
            if entry == "readBytes" {
                ensure!(prior == binding.expected_state(), "read changed state");
            }
            if let Some(net) = &live {
                let (bound, receipt) = net.finalize(proved.native()).await?;
                bound.check_receipt(&receipt)?;
                ensure!(
                    receipt.chain.genesis == DEVELOPMENT_GENESIS
                        && receipt.contract_address == target.contract_address()
                );
                let fetched = net
                    .node
                    .finalized_contract_state(target.contract_address())?;
                ensure!(
                    fetched.height >= receipt.height
                        && fetched.chain.genesis == DEVELOPMENT_GENESIS
                        && fetched.bytes == receipt.contract_state,
                    "finalized Node readback differs"
                );
                current = Some(binding.admit_committed_state(
                    &receipt.contract_state,
                    bound.expected_state(),
                    &receipt.finalized_hash,
                    false,
                )?);
                check_cell(current.as_ref().unwrap().data_for_test(), encoded)?;
                receipts.push(record(&receipt, entry));
            } else {
                current = Some(predicted);
            }
            prior = binding.expected_state().to_vec();
        }
    }
    if funded {
        ensure!(
            receipts.len() == 5
                && receipts
                    .windows(2)
                    .all(|w| w[0]["height"].as_u64() < w[1]["height"].as_u64())
        );
    }
    println!(
        "OPAQUE_CELL_RESULT {}",
        json!({"compilerRevision":env::var("NOCTIUM_CELL_REVISION")?,"manifestSha256":pins, "funded":funded, "receipts":receipts, "verifiedProofs":4, "payloads":[[],[0,255,0]], "codec":"suffix-01-v1"})
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh OpaqueByteWitnessCell bundles and local SRS"]
fn offline_opaque_byte_cell() -> anyhow::Result<()> {
    block_on(exercise(false))
}

#[test]
#[ignore = "submits five transactions to the owned loopback development ledger"]
fn funded_opaque_byte_cell() -> anyhow::Result<()> {
    block_on(exercise(true))
}
