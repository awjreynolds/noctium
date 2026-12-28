use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role},
    client::ReceiptCheckReason,
    proof::WitnessContractTarget,
    CheckedCircuit, load_circuit,
};
use anyhow::{Context, ensure};
use futures::executor::block_on;
use onchain_runtime::state::{ContractState, StateValue};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::Write,
    path::Path,
};
use transient_crypto::{curve::Fr, fab::AlignedValueExt, proofs::Zkir};

fn historic_state(state: &ContractState<Db>) -> anyhow::Result<(String, String, BTreeSet<String>)> {
    let StateValue::Array(slots) = state.data.get_ref() else {
        anyhow::bail!("expected Historic Merkle contract state")
    };
    let Some(StateValue::Array(tree)) = slots.get(0) else {
        anyhow::bail!("missing Historic Merkle state")
    };
    let Some(StateValue::BoundedMerkleTree(root)) = tree.get(0) else {
        anyhow::bail!("missing Historic Merkle root")
    };
    let Some(StateValue::Cell(cursor)) = tree.get(1) else {
        anyhow::bail!("missing Historic Merkle cursor")
    };
    let Some(StateValue::Map(history)) = tree.get(2) else {
        anyhow::bail!("missing Historic Merkle history")
    };
    let mut cursor_fields = Vec::new();
    cursor.value_only_field_repr(&mut cursor_fields);
    ensure!(cursor_fields.len() == 1, "invalid Historic Merkle cursor");
    let mut roots = BTreeSet::new();
    for entry in history.iter() {
        let (key, value) = &*entry;
        ensure!(
            matches!(**value, StateValue::Null),
            "invalid history marker"
        );
        let mut fields = Vec::new();
        key.value_only_field_repr(&mut fields);
        ensure!(fields.len() == 1, "invalid history root key");
        roots.insert(crate::field_decimal(fields[0]));
    }
    Ok((
        crate::field_decimal(root.root().context("missing Historic Merkle digest")?.0),
        crate::field_decimal(cursor_fields[0]),
        roots,
    ))
}

fn receipt(value: &FinalizedReceipt) -> Json {
    json!({
        "height":value.height,
        "blockHash":value.block_hash,
        "finalizedHeight":value.finalized_height,
        "finalizedHash":value.finalized_hash,
        "transactionId":value.transaction_id,
        "contractAddress":value.contract_address,
        "stateBytes":value.contract_state.len(),
        "stateSha256":hex::encode(Sha256::digest(&value.contract_state)),
    })
}

#[test]
#[ignore = "requires ten authenticated Historic Merkle bundles and the funded development node"]
fn root_historic_merkle_clear_finalizes_and_binds_reads() -> anyhow::Result<()> {
    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let endpoint = live_endpoint()?;
        let bundle_path = setting("NOCTIUM_HISTORIC_CLEAR_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_HISTORIC_CLEAR_MANIFESTS")?)?;
        let oracle: Json =
            serde_json::from_slice(&fs::read(setting("NOCTIUM_HISTORIC_CLEAR_ORACLE")?)?)?;
        let first_root = oracle["steps"][0]["root"]
            .as_str()
            .context("missing first Compact root")?;
        let second_root = oracle["steps"][1]["root"]
            .as_str()
            .context("missing second Compact root")?;
        ensure!(
            oracle["steps"][0]["operation"] == "appendHash"
                && oracle["steps"][1]["operation"] == "appendField"
                && oracle["steps"][0]["cursor"] == "1"
                && oracle["steps"][1]["cursor"] == "2"
                && oracle["twoAppendClear"]["root"] == second_root
                && oracle["twoAppendClear"]["cursor"] == "2"
                && oracle["twoAppendClear"]["history"] == json!([second_root])
                && oracle["twoAppendClear"]["current"]["knownRoot"] == true
                && oracle["twoAppendClear"]["forgotten"]["root"] == first_root
                && oracle["twoAppendClear"]["forgotten"]["knownRoot"] == false,
            "unexpected Compact two-append history clear"
        );
        let bundles = pins
            .iter()
            .map(|(entry, pin)| artifacts::verify(&Path::new(&bundle_path).join(entry), Some(pin)))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let selected = |entry: &str| -> anyhow::Result<&artifacts::VerifiedBundle> {
            let pin = pins.get(entry).context("missing operation pin")?;
            bundles
                .iter()
                .find(|bundle| bundle.authenticated_manifest_sha256() == Some(pin.as_str()))
                .context("missing authenticated operation bundle")
        };
        let material = |entry: &str| -> anyhow::Result<(crate::Plan, CheckedCircuit, String, String)> {
            let bundle = selected(entry)?;
            let plan_bytes = bundle.file(Role::Plan)?;
            let circuit_bytes = bundle.file(Role::Circuit)?;
            let plan: crate::Plan = serde_json::from_slice(plan_bytes)?;
            ensure!(plan.entrypoint == entry, "wrong selected plan");
            Ok((
                plan,
                load_circuit(circuit_bytes)?,
                hex::encode(Sha256::digest(plan_bytes)),
                hex::encode(Sha256::digest(circuit_bytes)),
            ))
        };
        let (hash_plan, hash_circuit, hash_plan_sha, hash_circuit_sha) = material("appendHash")?;
        let (field_plan, field_circuit, field_plan_sha, field_circuit_sha) =
            material("appendField")?;
        let (clear_plan, clear_circuit, clear_plan_sha, clear_circuit_sha) =
            material("clearHistory")?;
        let (read_plan, read_circuit, read_plan_sha, read_circuit_sha) = material("checkRootOnly")?;
        let cache = ProofCache::new(
            setting("NOCTIUM_HISTORIC_CLEAR_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let hash_parameters = cache.parameters(hash_circuit.k()).await?;
        let field_parameters = cache.parameters(field_circuit.k()).await?;
        let clear_parameters = cache.parameters(clear_circuit.k()).await?;
        let read_parameters = cache.parameters(read_circuit.k()).await?;
        let ttl = funded
            .node
            .sync()?
            .block
            .tblock
            .to_secs()
            .checked_add(1800)
            .context("Historic Merkle proof TTL overflow")?;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            br#"{"state":{}}"#,
            ttl,
            &mut rng,
        )?;
        let append_hash = target.operation("appendHash", &hash_parameters, ttl)?;
        let append_field = target.operation("appendField", &field_parameters, ttl)?;
        let clear = target.operation("clearHistory", &clear_parameters, ttl)?;
        let read = target.operation("checkRootOnly", &read_parameters, ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "appendHash").await?;
        let initial: ContractState<Db> = native_decode(&deployment.contract_state)?;
        ensure!(
            historic_state(&initial)? == ("0".into(), "0".into(), BTreeSet::from(["0".into()])),
            "deployment did not finalize the empty Historic Merkle state"
        );
        let address = ContractAddress(HashOutput(
            hex::decode(target.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid Historic Merkle address"))?,
        ));
        let mut current = Some(deployed);
        let hash_inputs = |byte: u8| {
            BTreeMap::from([(
                "leafHash".into(),
                json!({"kind":"bytes","values":vec![byte; 32]}),
            )])
        };
        let first_inputs = hash_inputs(1);
        let first_snapshot = funded.node.sync()?;
        let first_execution = crate::prepare(
            &hash_plan,
            &first_inputs,
            &initial.data,
            &first_snapshot.state.parameters,
            address,
        )?;
        ensure!(
            crate::check(&first_execution, &hash_circuit)? == first_execution.activity_schedule,
            "first append native relation failed"
        );
        let (first_bound, first_receipt) = funded
            .call_with_bound(&append_hash, &mut current, &hash_parameters, first_inputs)
            .await?;
        let first: ContractState<Db> = native_decode(&first_receipt.contract_state)?;
        ensure!(
            first_bound.expected_state() == first_receipt.contract_state.as_slice()
                && first.data.get_ref() == first_execution.after.state.get_ref()
                && historic_state(&first)?
                    == (
                        first_root.into(),
                        "1".into(),
                        BTreeSet::from(["0".into(), first_root.into()])
                    ),
            "first append differs from pinned Compact root or history"
        );
        let second_inputs = BTreeMap::from([("leaf".into(), json!("256"))]);
        let second_snapshot = funded.node.sync()?;
        let second_execution = crate::prepare(
            &field_plan,
            &second_inputs,
            &first.data,
            &second_snapshot.state.parameters,
            address,
        )?;
        ensure!(
            crate::check(&second_execution, &field_circuit)? == second_execution.activity_schedule,
            "second append native relation failed"
        );
        let (second_bound, second_receipt) = funded
            .call_with_bound(
                &append_field,
                &mut current,
                &field_parameters,
                second_inputs,
            )
            .await?;
        let second: ContractState<Db> = native_decode(&second_receipt.contract_state)?;
        let before_clear = BTreeSet::from(["0".into(), first_root.into(), second_root.into()]);
        ensure!(
            second_bound.expected_state() == second_receipt.contract_state.as_slice()
                && second.data.get_ref() == second_execution.after.state.get_ref()
                && historic_state(&second)? == (second_root.into(), "2".into(), before_clear),
            "second append differs from pinned Compact root or history"
        );
        let clear_snapshot = funded.node.sync()?;
        let clear_execution = crate::prepare(
            &clear_plan,
            &BTreeMap::new(),
            &second.data,
            &clear_snapshot.state.parameters,
            address,
        )?;
        ensure!(
            crate::check(&clear_execution, &clear_circuit)? == clear_execution.activity_schedule,
            "clearHistory native relation failed"
        );
        let (clear_bound, clear_receipt) = funded
            .call_with_bound(&clear, &mut current, &clear_parameters, BTreeMap::new())
            .await?;
        let cleared: ContractState<Db> = native_decode(&clear_receipt.contract_state)?;
        ensure!(
            clear_bound.expected_state() == clear_receipt.contract_state.as_slice()
                && cleared.data.get_ref() == clear_execution.after.state.get_ref()
                && historic_state(&cleared)?
                    == (
                        second_root.into(),
                        "2".into(),
                        BTreeSet::from([second_root.into()])
                    ),
            "history-only clear changed the current root, cursor or retained history"
        );

        let mut read_receipts = Vec::new();
        let mut refusals = crate::refusal::Refusals::default();
        for (root, expected, case) in [
            (second_root, true, "a changed answer for the current root"),
            (first_root, false, "a changed answer for the prior root"),
        ] {
            let inputs = BTreeMap::from([("expectedRoot".into(), json!(root))]);
            let snapshot = funded.node.sync()?;
            let mut execution = crate::prepare(
                &read_plan,
                &inputs,
                &cleared.data,
                &snapshot.state.parameters,
                address,
            )?;
            ensure!(
                crate::check(&execution, &read_circuit)? == execution.activity_schedule
                    && execution.returns_json()["knownRoot"] == expected
                    && execution.after.state.get_ref() == cleared.data.get_ref(),
                "read-only root result or state differs from pinned Compact"
            );
            ensure!(
                execution.preimage.public_transcript_outputs.len() == 1,
                "read-only result is not bound in the public transcript"
            );
            execution.preimage.public_transcript_outputs[0] = Fr::from(u64::from(!expected));
            refusals.add(
                case,
                execution.preimage.check(read_circuit.as_ir()),
                "Public transcript input mismatch",
            );
            let (bound, receipt) = funded
                .call_with_bound(&read, &mut current, &read_parameters, inputs)
                .await?;
            ensure!(
                bound.expected_state() == receipt.contract_state.as_slice()
                    && receipt.contract_state == clear_receipt.contract_state,
                "read-only call changed the finalized Historic Merkle state"
            );
            read_receipts.push((bound, receipt));
        }
        let [(current_read, current_receipt), (prior_read, prior_receipt)] =
            read_receipts.as_slice()
        else {
            anyhow::bail!("expected two read-only calls");
        };
        current_read.check_receipt(current_receipt)?;
        prior_read.check_receipt(prior_receipt)?;
        ensure!(
            [
                current_read.check_receipt_detailed(prior_receipt),
                prior_read.check_receipt_detailed(current_receipt),
            ] == [
                Err(ReceiptCheckReason::TransactionIdentity),
                Err(ReceiptCheckReason::InclusionHeight),
            ],
            "a later receipt was not refused as another transaction, or an earlier one by its height"
        );
        let mut filled = cleared;
        let mut appends_after_clear = Vec::new();
        for (byte, step) in [(2, 0), (3, 1)] {
            let expected = &oracle["appendsAfterClear"][step];
            let inputs = hash_inputs(byte);
            let snapshot = funded.node.sync()?;
            let execution = crate::prepare(
                &hash_plan,
                &inputs,
                &filled.data,
                &snapshot.state.parameters,
                address,
            )?;
            ensure!(
                crate::check(&execution, &hash_circuit)? == execution.activity_schedule,
                "an append after the clear failed the native relation"
            );
            let (bound, appended) = funded
                .call_with_bound(&append_hash, &mut current, &hash_parameters, inputs)
                .await?;
            filled = native_decode(&appended.contract_state)?;
            let (root, cursor, history) = historic_state(&filled)?;
            let expected_history: BTreeSet<String> =
                serde_json::from_value(expected["history"].clone())?;
            ensure!(
                bound.expected_state() == appended.contract_state.as_slice()
                    && filled.data.get_ref() == execution.after.state.get_ref()
                    && expected["root"] == root
                    && expected["cursor"] == cursor
                    && expected_history == history,
                "an append after the clear differs from Compact"
            );
            appends_after_clear.push(receipt(&appended));
        }
        ensure!(
            oracle["appendsAfterClear"][1]["cursor"] == "4",
            "the Compact appends did not fill the tree"
        );
        refusals.add(
            "a fifth append to the full tree",
            crate::prepare(
                &hash_plan,
                &hash_inputs(4),
                &filled.data,
                &funded.node.sync()?.state.parameters,
                address,
            ),
            "MerkleTree is full",
        );
        let evidence = json!({
            "profile":crate::profile::NAME,
            "genesis":funded.node.policy.genesis,
            "contractAddress":target.contract_address(),
            "operationManifestSha256":pins,
            "selectedArtifacts":{
                "appendHash":{"planSha256":hash_plan_sha,"circuitSha256":hash_circuit_sha,"k":hash_circuit.k(),"parametersSha256":hash_parameters.sha256()},
                "appendField":{"planSha256":field_plan_sha,"circuitSha256":field_circuit_sha,"k":field_circuit.k(),"parametersSha256":field_parameters.sha256()},
                "clearHistory":{"planSha256":clear_plan_sha,"circuitSha256":clear_circuit_sha,"k":clear_circuit.k(),"parametersSha256":clear_parameters.sha256()},
                "checkRootOnly":{"planSha256":read_plan_sha,"circuitSha256":read_circuit_sha,"k":read_circuit.k(),"parametersSha256":read_parameters.sha256()},
            },
            "compactRoots":{"initial":"0","first":first_root,"current":second_root},
            "compactTwoAppendClear":oracle["twoAppendClear"],
            "cursorAfterClear":"2",
            "historyAfterClear":[second_root],
            "currentRootRead":true,
            "priorRootRead":false,
            "refused":refusals.reasons(),
            "substitutedReadReceiptsRejected":true,
            "deployment":receipt(&deployment),
            "firstAppend":receipt(&first_receipt),
            "secondAppend":receipt(&second_receipt),
            "clearHistory":receipt(&clear_receipt),
            "currentRootCheck":receipt(&read_receipts[0].1),
            "priorRootCheck":receipt(&read_receipts[1].1),
            "compactAppendsAfterClear":oracle["appendsAfterClear"],
            "appendsAfterClear":appends_after_clear,
        });
        println!("{evidence}");
        if let Some(path) = env::var_os("NOCTIUM_HISTORIC_CLEAR_EVIDENCE") {
            let mut file = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(path)?;
            file.write_all(&serde_json::to_vec_pretty(&evidence)?)?;
        }
        Ok(())
    })
}
