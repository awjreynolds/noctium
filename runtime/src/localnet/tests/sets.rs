#[test]
#[ignore = "requires the authenticated RootFixedByteRecordSet bundle and the funded development node"]
fn root_fixed_byte_record_set_finalizes_on_funded_ledger() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        load_circuit,
        proof::WitnessContractTarget,
    };
    use anyhow::{Context, ensure};
    use base_crypto::{
        fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom},
        hash::HashOutput,
    };
    use coin_structure::contract::ContractAddress;
    use onchain_runtime::state::{ContractState, StateValue};
    use rand::{SeedableRng, rngs::StdRng};
    use sha2::{Digest, Sha256};
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::proofs::Zkir;

    futures::executor::block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let path = setting("NOCTIUM_ROOT_RECORD_SET_BUNDLE")?;
        let manifest = setting("NOCTIUM_ROOT_RECORD_SET_MANIFEST")?;
        let bundle = artifacts::verify(Path::new(&path), Some(&manifest))?;
        let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
        let cache = ProofCache::new(
            setting("NOCTIUM_ROOT_RECORD_SET_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&setting("NOCTIUM_ROOT_RECORD_SET_NODE")?, &cache)
            .await
            .context("connect funded development node and admit DUST material")?;
        let parameters = cache
            .parameters(circuit.k())
            .await
            .with_context(|| format!("load root Set k{} parameters", circuit.k()))?;
        let snapshot = funded
            .node
            .sync()
            .context("replay finalized localnet ledger")?;
        let ttl = snapshot.block.tblock.to_secs() + 1800;
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![bundle])?,
            br#"{"state":{}}"#,
            ttl,
            &mut StdRng::from_entropy(),
        )?;
        let address = ContractAddress(HashOutput(
            hex::decode(target.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid fixture address"))?,
        ));
        let update = target.operation("update", &parameters, ttl)?;
        let (state, deployment) = funded.deploy(&target, "update").await?;
        let initial: ContractState<Db> = native_decode(&deployment.contract_state)?;
        let mut last = [3u8; 33];
        last[32] = 4;
        let mut inputs = BTreeMap::from([
            ("tag".into(), json!({"kind":"bytes", "values":[7]})),
            (
                "firstId".into(),
                json!({"kind":"bytes", "values":vec![3u8; 33]}),
            ),
            (
                "lateId".into(),
                json!({"kind":"bytes", "values":last.as_slice()}),
            ),
        ]);
        let execution = crate::prepare(
            &plan,
            &inputs,
            &initial.data,
            &snapshot.state.parameters,
            address,
        )?;
        crate::check(&execution, &circuit)?;
        let returns = execution.returns_json();
        ensure!(
            returns
                == BTreeMap::from([
                    ("first".into(), json!(true)),
                    ("late".into(), json!(true)),
                    ("firstAfter".into(), json!(false)),
                    ("lateAfter".into(), json!(true)),
                    ("count".into(), json!("1")),
                ]),
            "root Set returned a different membership lifecycle"
        );
        let late = inputs.insert(
            "lateId".into(),
            json!({"kind":"bytes", "values":&last[..32]}),
        );
        ensure_refused(
            "a key of the wrong width",
            crate::prepare(
                &plan,
                &inputs,
                &initial.data,
                &snapshot.state.parameters,
                address,
            ),
            "byte input length mismatch",
        )?;
        inputs.insert("lateId".into(), late.context("missing retained key input")?);
        let call = funded
            .call(&update, &mut Some(state), &parameters, inputs)
            .await?;
        let observed: ContractState<Db> = native_decode(&call.contract_state)?;
        ensure!(
            observed.data == execution.after.state,
            "finalized state differs from preparation"
        );
        let StateValue::Array(slots) = observed.data.get_ref() else {
            anyhow::bail!("expected root state slots");
        };
        let Some(StateValue::Map(members)) = slots.get(0) else {
            anyhow::bail!("expected root Set");
        };
        let key = AlignedValue::new(
            FabValue(vec![
                ValueAtom::from([7u8].as_slice()),
                ValueAtom::from(last.as_slice()),
            ]),
            Alignment::concat(&[
                Alignment::singleton(AlignmentAtom::Bytes { length: 1 }),
                Alignment::singleton(AlignmentAtom::Bytes { length: 33 }),
            ]),
        )
        .context("invalid expected key alignment")?;
        ensure!(
            members.size() == 1
                && matches!(members.get(&key), Some(value) if matches!(&*value, StateValue::Null)),
            "finalized Set has a different member"
        );
        let receipt = |value: &FinalizedReceipt| {
            json!({
                "height": value.height, "blockHash": value.block_hash,
                "finalizedHeight": value.finalized_height, "finalizedHash": value.finalized_hash,
                "transactionId": value.transaction_id, "extrinsicHash": value.extrinsic_hash,
                "extrinsicIndex": value.extrinsic_index,
            })
        };
        println!(
            "{}",
            json!({
                "manifestSha256": manifest,
                "k": circuit.k(),
                "contractAddress": target.contract_address(),
                "deploy": receipt(&deployment),
                "call": receipt(&call),
                "returns": returns,
                "stateSha256": hex::encode(Sha256::digest(&call.contract_state)),
                "stateBytes": call.contract_state.len(),
                "exactLateByteMember": true,
                "wrongWidthRejectedBeforeSubmission": true,
            })
        );
        Ok(())
    })
}

#[test]
#[ignore = "requires the authenticated NominalFieldRecordSet bundle and the funded development node"]
fn nominal_field_record_set_finalizes_mutations_on_funded_ledger() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        load_circuit,
        proof::WitnessContractTarget,
    };
    use anyhow::{Context, ensure};
    use base_crypto::hash::HashOutput;
    use coin_structure::contract::ContractAddress;
    use onchain_runtime::state::{ContractState, StateValue};
    use rand::{SeedableRng, rngs::StdRng};
    use sha2::{Digest, Sha256};
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::{curve::Fr, proofs::Zkir};

    futures::executor::block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let path = setting("NOCTIUM_NOMINAL_RECORD_SET_BUNDLE")?;
        let manifest = setting("NOCTIUM_NOMINAL_RECORD_SET_MANIFEST")?;
        let bundle = artifacts::verify(Path::new(&path), Some(&manifest))?;
        let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        ensure!(
            plan.entrypoint == "update",
            "unexpected nominal RecordSet entrypoint"
        );
        let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
        let cache = ProofCache::new(
            setting("NOCTIUM_NOMINAL_RECORD_SET_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_NOMINAL_RECORD_SET_NODE")?, &cache)
                .await
                .context("connect funded development node and admit DUST material")?;
        let parameters = cache
            .parameters(circuit.k())
            .await
            .with_context(|| format!("load nominal RecordSet k{} parameters", circuit.k()))?;
        let snapshot = funded
            .node
            .sync()
            .context("replay finalized localnet ledger")?;
        let ttl = snapshot.block.tblock.to_secs() + 1800;
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![bundle])?,
            br#"{"state":{}}"#,
            ttl,
            &mut StdRng::from_entropy(),
        )?;
        let update = target.operation("update", &parameters, ttl)?;
        let (state, deployment) = funded.deploy(&target, "update").await?;
        let mut current = Some(state);
        let initial: ContractState<Db> = native_decode(&deployment.contract_state)?;
        let address = ContractAddress(HashOutput(
            hex::decode(target.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid fixture address"))?,
        ));
        let inputs = |adding, removing| {
            BTreeMap::from([
                ("amount".into(), json!("17")),
                ("adding".into(), json!(adding)),
                ("removing".into(), json!(removing)),
            ])
        };
        let expected_returns = |before, after_insert, after_remove| {
            BTreeMap::from([
                ("before".into(), json!(before)),
                ("afterInsert".into(), json!(after_insert)),
                ("afterRemove".into(), json!(after_remove)),
            ])
        };
        let key = crate::field_value(Fr::from(17u64));

        let insert_inputs = inputs(true, false);
        let insert_snapshot = funded.node.sync()?;
        let inserted = crate::prepare(
            &plan,
            &insert_inputs,
            &initial.data,
            &insert_snapshot.state.parameters,
            address,
        )?;
        crate::check(&inserted, &circuit)?;
        let insert_returns = inserted.returns_json();
        ensure!(
            insert_returns == expected_returns(false, true, true),
            "nominal RecordSet insertion returned unexpected membership values"
        );
        let insert = funded
            .call(&update, &mut current, &parameters, insert_inputs)
            .await?;
        let inserted_state: ContractState<Db> = native_decode(&insert.contract_state)?;
        ensure!(
            inserted_state.data == inserted.after.state,
            "finalized inserted state differs from native preparation"
        );
        let StateValue::Array(insert_slots) = inserted_state.data.get_ref() else {
            anyhow::bail!("expected inserted root state slots");
        };
        let Some(StateValue::Map(inserted_members)) = insert_slots.get(0) else {
            anyhow::bail!("expected inserted root RecordSet");
        };
        ensure!(
            inserted_members.size() == 1
                && matches!(inserted_members.get(&key), Some(value) if matches!(&*value, StateValue::Null)),
            "finalized RecordSet does not contain the exact aligned Field key"
        );

        let remove_inputs = inputs(false, true);
        let remove_snapshot = funded.node.sync()?;
        let removed = crate::prepare(
            &plan,
            &remove_inputs,
            &inserted_state.data,
            &remove_snapshot.state.parameters,
            address,
        )?;
        crate::check(&removed, &circuit)?;
        let remove_returns = removed.returns_json();
        ensure!(
            remove_returns == expected_returns(true, true, false),
            "nominal RecordSet removal returned unexpected membership values"
        );
        let remove = funded
            .call(&update, &mut current, &parameters, remove_inputs)
            .await?;
        let removed_state: ContractState<Db> = native_decode(&remove.contract_state)?;
        ensure!(
            removed_state.data == removed.after.state,
            "finalized removed state differs from native preparation"
        );
        ensure!(
            remove.contract_state == deployment.contract_state,
            "removing the only member did not restore the exact initial state bytes"
        );
        let StateValue::Array(remove_slots) = removed_state.data.get_ref() else {
            anyhow::bail!("expected removed root state slots");
        };
        let Some(StateValue::Map(removed_members)) = remove_slots.get(0) else {
            anyhow::bail!("expected removed root RecordSet");
        };
        ensure!(
            removed_members.size() == 0 && removed_members.get(&key).is_none(),
            "finalized RecordSet retained the removed aligned Field key"
        );

        let receipt = |stage: &str, value: &FinalizedReceipt| {
            json!({
                "stage": stage,
                "height": value.height,
                "finalizedHeight": value.finalized_height,
                "finalizedHash": value.finalized_hash,
                "transactionId": value.transaction_id,
                "stateBytes": value.contract_state.len(),
                "stateSha256": hex::encode(Sha256::digest(&value.contract_state)),
            })
        };
        println!(
            "{}",
            json!({
                "manifestSha256": manifest,
                "profile": crate::profile::NAME,
                "k": circuit.k(),
                "receipts": [
                    receipt("deploy", &deployment),
                    receipt("insert", &insert),
                    receipt("remove", &remove),
                ],
                "insertReturns": insert_returns,
                "removeReturns": remove_returns,
                "exactAlignedFieldMemberAfterInsert": true,
                "exactAlignedFieldMemberAbsentAfterRemove": true,
            })
        );
        Ok(())
    })
}

#[test]
#[ignore = "requires authenticated NativeSet bundles and the funded development node"]
fn native_sets_finalize_on_funded_ledger() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        load_circuit,
        proof::WitnessContractTarget,
    };
    use anyhow::{Context, ensure};
    use base_crypto::{fab::AlignedValue, hash::HashOutput};
    use coin_structure::contract::ContractAddress;
    use futures::executor::block_on;
    use onchain_runtime::state::{ContractState, StateValue};
    use rand::{SeedableRng, rngs::StdRng};
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::{curve::Fr, proofs::Zkir};

    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let directory = setting("NOCTIUM_NATIVE_SET_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_NATIVE_SET_MANIFESTS")?)?;
        let entries = ["inspect", "update"];
        let mut bundles = Vec::new();
        let mut plans = BTreeMap::new();
        let mut circuits = BTreeMap::new();
        let mut degrees = BTreeMap::new();
        for entry in entries {
            let pin = pins.get(entry).context("missing operation manifest pin")?;
            let bundle = artifacts::verify(&Path::new(&directory).join(entry), Some(pin))?;
            let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
            let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
            degrees.insert(entry, circuit.k());
            plans.insert(entry, plan);
            circuits.insert(entry, circuit);
            bundles.push(bundle);
        }
        let cache = ProofCache::new(
            setting("NOCTIUM_NATIVE_SET_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_NATIVE_SET_NODE")?, &cache).await?;
        let mut parameters = BTreeMap::new();
        for (entry, degree) in &degrees {
            parameters.insert(*entry, cache.parameters(*degree).await?);
        }
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            br#"{"state":{}}"#,
            ttl,
            &mut rng,
        )?;
        let update = target.operation("update", &parameters["update"], ttl)?;
        let inspect = target.operation("inspect", &parameters["inspect"], ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "update").await?;
        let mut current = Some(deployed);
        let address = ContractAddress(HashOutput(
            hex::decode(target.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid fixture address"))?,
        ));
        let update_inputs = |adding, removing, clearing| {
            BTreeMap::from([
                ("bucket".into(), json!("7")),
                (
                    "tag".into(),
                    json!({"kind":"bytes", "values":vec![7u8; 32]}),
                ),
                ("adding".into(), json!(adding)),
                ("removing".into(), json!(removing)),
                ("clearing".into(), json!(clearing)),
            ])
        };
        let inspect_inputs = |bucket: u64, enabled: bool| {
            BTreeMap::from([
                ("bucket".into(), json!(bucket.to_string())),
                ("enabled".into(), json!(enabled)),
            ])
        };
        let update_returns = |present, group_present, total: u64, group_size: u64| {
            BTreeMap::from([
                ("containsTag".into(), json!(present)),
                ("groupContainsTag".into(), json!(group_present)),
                ("totalTags".into(), json!(total.to_string())),
                ("groupTags".into(), json!(group_size.to_string())),
                ("isEmpty".into(), json!(total == 0)),
            ])
        };
        let check_state = |receipt: &FinalizedReceipt,
                           expected_root: &[[u8; 32]],
                           expected_groups: &[(u64, Vec<[u8; 32]>)]|
         -> anyhow::Result<ContractState<Db>> {
            let state: ContractState<Db> = native_decode(&receipt.contract_state)?;
            let StateValue::Array(slots) = state.data.get_ref() else {
                anyhow::bail!("expected native state slots");
            };
            let Some(StateValue::Map(root)) = slots.get(0) else {
                anyhow::bail!("expected root Set in slot 0");
            };
            ensure!(root.size() == expected_root.len(), "root Set differs");
            for member in expected_root {
                ensure!(
                    matches!(root.get(&AlignedValue::from(*member)), Some(value) if matches!(&*value, StateValue::Null)),
                    "root Set member differs"
                );
            }
            let Some(StateValue::Map(groups)) = slots.get(1) else {
                anyhow::bail!("expected nested Set map in slot 1");
            };
            ensure!(
                groups.size() == expected_groups.len(),
                "nested Set keys differ"
            );
            for (bucket, members) in expected_groups {
                let key = crate::field_value(Fr::from(*bucket));
                let Some(group) = groups.get(&key) else {
                    anyhow::bail!("nested Set bucket is missing");
                };
                let StateValue::Map(group) = &*group else {
                    anyhow::bail!("expected nested Set");
                };
                ensure!(group.size() == members.len(), "nested Set differs");
                for member in members {
                    ensure!(
                        matches!(group.get(&AlignedValue::from(*member)), Some(value) if matches!(&*value, StateValue::Null)),
                        "nested Set member differs"
                    );
                }
            }
            Ok(state)
        };
        let simulate = |entry: &str,
                        state_bytes: &[u8],
                        inputs: &BTreeMap<String, Json>,
                        expected_returns: BTreeMap<String, Json>|
         -> anyhow::Result<crate::Execution> {
            let state: ContractState<Db> = native_decode(state_bytes)?;
            let execution = crate::prepare(
                &plans[entry],
                inputs,
                &state.data,
                &funded.node.sync()?.state.parameters,
                address,
            )?;
            crate::check(&execution, &circuits[entry])?;
            ensure!(
                execution.returns_json() == expected_returns,
                "{entry} return values differ from Compact oracle semantics"
            );
            Ok(execution)
        };

        check_state(&deployment, &[], &[])?;
        let mut refusals = crate::refusal::Refusals::default();
        RefusedCall {
            operation: &inspect,
            parameters: &parameters["inspect"],
            plan: &plans["inspect"],
            inputs: inspect_inputs(9, true),
            state: &deployment.contract_state,
        }
        .refuse(
            &funded,
            &mut current,
            &mut refusals,
            (
                "an inspection of a bucket that does not exist",
                "missing map path key",
            ),
        )?;

        let tag = [7u8; 32];
        let updates = [
            (
                update_inputs(true, false, false),
                update_returns(true, true, 1, 1),
                vec![tag],
                vec![(7, vec![tag])],
            ),
            (
                update_inputs(true, false, false),
                update_returns(true, true, 1, 1),
                vec![tag],
                vec![(7, vec![tag])],
            ),
            (
                update_inputs(false, true, false),
                update_returns(false, false, 0, 0),
                vec![],
                vec![(7, vec![])],
            ),
            (
                update_inputs(true, false, true),
                update_returns(false, false, 0, 0),
                vec![],
                vec![(7, vec![])],
            ),
        ];
        let mut receipts = Vec::new();
        let mut before = deployment.contract_state.clone();
        for (index, (inputs, expected, root, groups)) in updates.into_iter().enumerate() {
            let execution = simulate("update", &before, &inputs, expected.clone())?;
            let receipt = funded
                .call(&update, &mut current, &parameters["update"], inputs)
                .await?;
            let observed = check_state(&receipt, &root, &groups)?;
            ensure!(
                execution.after.state == observed.data,
                "finalized Set state differs from checked native preparation"
            );
            if index == 1 {
                ensure!(
                    receipt.contract_state == before,
                    "duplicate Set insertion changed finalized state"
                );
            }
            before = receipt.contract_state.clone();
            receipts.push((expected, receipt));
        }

        let inspection_inputs = inspect_inputs(7, true);
        let inspection = simulate(
            "inspect",
            &before,
            &inspection_inputs,
            BTreeMap::from([
                ("registeredEmpty".into(), json!(true)),
                ("groupsEmpty".into(), json!(false)),
                ("selectedEmpty".into(), json!(true)),
            ]),
        )?;
        let read = funded
            .call(
                &inspect,
                &mut current,
                &parameters["inspect"],
                inspection_inputs,
            )
            .await?;
        let observed = check_state(&read, &[], &[(7, vec![])])?;
        ensure!(
            inspection.after.state == observed.data && read.contract_state == before,
            "inspection changed or misread finalized Set state"
        );
        println!(
            "{}",
            json!({
                "contractAddress": target.contract_address(),
                "deployment": [deployment.height, deployment.transaction_id],
                "calls": receipts.iter().map(|(returns, receipt)| json!({
                    "height": receipt.height,
                    "transactionId": receipt.transaction_id,
                    "checkedSourceReturns": returns,
                })).chain(std::iter::once(json!({
                    "height": read.height,
                    "transactionId": read.transaction_id,
                    "checkedSourceReturns": inspection.returns_json(),
                }))).collect::<Vec<_>>(),
                "environment": ["NOCTIUM_NATIVE_SET_NODE", "NOCTIUM_NATIVE_SET_BUNDLES",
                    "NOCTIUM_NATIVE_SET_MANIFESTS", "NOCTIUM_NATIVE_SET_PARAMETER_CACHE"],
                "scope": "root and nested Bytes32 Set insertion, duplicate, membership, size, emptiness, removal, reset, and absent active path rejection",
                "refused": refusals.reasons(),
                "duplicateInsertionUnchanged": true,
                "rootAndNestedSetsMatchedExactAfterState": true,
                "compactOracle": "tests/compact/NativeSet.compact",
                "compactComparison": "expected return values and state semantics; no Compact-generated bundle executed",
                "bundleManifestSha256": pins,
                "k": degrees,
            })
        );
        Ok(())
    })
}
