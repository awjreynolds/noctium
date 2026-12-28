    #[test]
    #[ignore = "requires authenticated NativeMapReset bundles and the funded development node"]
    fn native_map_reset_finalizes_an_exact_empty_state() -> anyhow::Result<()> {
        use crate::{
            artifacts::{self, ContractBundleSet, Role},
            proof::WitnessContractTarget,
            load_circuit,
        };
        use anyhow::{Context, ensure};
        use futures::executor::block_on;
        use onchain_runtime::state::{ContractState, StateValue};
        use rand::{SeedableRng, rngs::StdRng};
        use std::{env, path::Path};
        use storage::storage::HashMap;
        use transient_crypto::{curve::Fr, proofs::Zkir};

        block_on(async {
            let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
            let directory = setting("NOCTIUM_MAP_RESET_BUNDLES")?;
            let pins: BTreeMap<String, String> =
                serde_json::from_str(&setting("NOCTIUM_MAP_RESET_MANIFESTS")?)?;
            let bundle = |operation: &str| {
                let pin = pins
                    .get(operation)
                    .with_context(|| format!("missing {operation} manifest pin"))?;
                Ok::<_, anyhow::Error>(artifacts::verify(
                    &Path::new(&directory).join(operation),
                    Some(pin),
                )?)
            };
            let seed_bundle = bundle("seed")?;
            let clear_bundle = bundle("clearMap")?;
            let seed_degree = load_circuit(seed_bundle.file(Role::Circuit)?)?.k();
            let clear_degree = load_circuit(clear_bundle.file(Role::Circuit)?)?.k();
            let cache = ProofCache::new(
                setting("NOCTIUM_MAP_RESET_PARAMETER_CACHE")?.into(),
                "https://srs.midnight.network/".parse()?,
            )?;
            let funded =
                FundedLedgerTest::connect(&setting("NOCTIUM_MAP_RESET_NODE")?, &cache).await?;
            let seed_parameters = cache.parameters(seed_degree).await?;
            let clear_parameters = cache.parameters(clear_degree).await?;
            let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
            let mut rng = StdRng::from_entropy();
            let target = WitnessContractTarget::from_state_config(
                ContractBundleSet::new(vec![seed_bundle, clear_bundle])?,
                br#"{"state":{}}"#,
                ttl,
                &mut rng,
            )?;
            let seed = target.operation("seed", &seed_parameters, ttl)?;
            let clear_map = target.operation("clearMap", &clear_parameters, ttl)?;
            let (deployed, deployment) = funded.deploy(&target, "seed").await?;
            let mut current = Some(deployed);
            let seed_inputs = |key: u64, amount: u64| {
                BTreeMap::from([
                    ("key".into(), json!(key.to_string())),
                    ("amount".into(), json!(amount.to_string())),
                ])
            };
            let first = funded
                .call(&seed, &mut current, &seed_parameters, seed_inputs(1, 19))
                .await?;
            let seeded = funded
                .call(&seed, &mut current, &seed_parameters, seed_inputs(2, 23))
                .await?;
            let seeded_state: ContractState<Db> = native_decode(&seeded.contract_state)?;
            let StateValue::Array(slots) = seeded_state.data.get_ref() else {
                anyhow::bail!("expected native state slots")
            };
            let Some(StateValue::Map(values)) = slots.get(0) else {
                anyhow::bail!("expected seeded Map")
            };
            ensure!(values.size() == 2, "expected two seeded Map entries");
            for (key, expected) in [(1u64, 19u64), (2, 23)] {
                let entry = values.get(&crate::field_value(Fr::from(key)));
                let Some(StateValue::Cell(value)) = entry.as_deref() else {
                    anyhow::bail!("expected seeded Map cell for key {key}")
                };
                ensure!(
                    **value == crate::field_value(Fr::from(expected)),
                    "seeded Map value differs for key {key}"
                );
            }

            let cleared = funded
                .call(
                    &clear_map,
                    &mut current,
                    &clear_parameters,
                    BTreeMap::from([("key".into(), json!("1"))]),
                )
                .await?;
            let final_state: ContractState<Db> = native_decode(&cleared.contract_state)?;
            let expected_empty: StateValue<Db> =
                StateValue::Array(vec![StateValue::Map(HashMap::new())].into());
            ensure!(
                *final_state.data.get_ref() == expected_empty,
                "clearMap did not finalize the exact empty Map state"
            );
            println!(
                "{}",
                json!({
                    "contractAddress": target.contract_address(),
                    "deploymentHeight": deployment.height,
                    "seedHeights": [first.height, seeded.height],
                    "clearMapHeight": cleared.height,
                    "transactionIds": [first.transaction_id, seeded.transaction_id, cleared.transaction_id],
                    "seededEntries": 2,
                    "finalEntries": 0,
                    "exactEmptyStateAccepted": true,
                    "bundleManifestSha256": pins,
                    "k": {"seed": seed_degree, "clearMap": clear_degree},
                })
            );
            Ok(())
        })
    }

    #[test]
    #[ignore = "requires the authenticated RecordMapCollections update bundle and funded development node"]
    fn record_map_collections_finalize_distinct_keys_noop_and_reset() -> anyhow::Result<()> {
        use crate::{
            artifacts::{self, ContractBundleSet, Role},
            proof::WitnessContractTarget,
            load_circuit,
        };
        use anyhow::{Context, ensure};
        use futures::executor::block_on;
        use onchain_runtime::state::{ChargedState, ContractState, StateValue};
        use rand::{SeedableRng, rngs::StdRng};
        use serde_json::json;
        use sha2::Digest;
        use std::{collections::BTreeMap, env, path::Path};
        use transient_crypto::proofs::Zkir;

        block_on(async {
            let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
            let endpoint = setting("NOCTIUM_RECORD_MAP_COLLECTIONS_NODE")?;
            let manifest = setting("NOCTIUM_RECORD_MAP_COLLECTIONS_MANIFEST")?;
            let bundle = artifacts::verify(
                Path::new(&setting("NOCTIUM_RECORD_MAP_COLLECTIONS_BUNDLE")?),
                Some(&manifest),
            )?;
            let bundle_digest = bundle
                .authenticated_manifest_sha256()
                .context("verified bundle omitted its authenticated manifest pin")?
                .to_owned();
            let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
            ensure!(
                plan.entrypoint == "update",
                "expected RecordMapCollections.update"
            );
            let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
            let degree = circuit.k();
            let cache = ProofCache::new(
                setting("NOCTIUM_RECORD_MAP_COLLECTIONS_PARAMETER_CACHE")?.into(),
                "https://srs.midnight.network/".parse()?,
            )?;
            let parameters = cache.parameters(degree).await?;
            let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
            let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
            let mut rng = StdRng::from_entropy();
            let target = WitnessContractTarget::from_state_config(
                ContractBundleSet::new(vec![bundle])?,
                br#"{"state":{}}"#,
                ttl,
                &mut rng,
            )?;
            let update = target.operation("update", &parameters, ttl)?;
            let empty_config = BTreeMap::from([
                ("scalars".to_owned(), json!([])),
                ("records".to_owned(), json!([])),
            ]);
            let mut model_state = crate::create_state(&plan, &empty_config)?;
            let (deployed, deployment) = funded.deploy(&target, "update").await?;
            let deployed_state: ContractState<Db> = native_decode(&deployment.contract_state)?;
            ensure!(
                deployment.contract_address == target.contract_address(),
                "deployment receipt belongs to another contract address"
            );
            ensure!(
                deployed_state.data.get_ref() == model_state.get_ref(),
                "deployed RecordMapCollections state differs from the exact empty constructor state"
            );
            let mut current = Some(deployed);
            let address = ContractAddress(HashOutput(
                hex::decode(target.contract_address())?
                    .try_into()
                    .map_err(|_| anyhow::anyhow!("invalid target contract address"))?,
            ));

            let call_inputs = |active, amount: u16, adding, clear| {
                BTreeMap::from([
                    ("active".into(), json!(active)),
                    ("amount".into(), json!(amount.to_string())),
                    ("adding".into(), json!(adding)),
                    ("clear".into(), json!(clear)),
                ])
            };
            let simulate = |before: &ChargedState<Db>,
                            inputs: &BTreeMap<String, Json>,
                            expected_size: u64| {
                let snapshot = funded.node.sync()?;
                let execution =
                    crate::prepare(&plan, inputs, before, &snapshot.state.parameters, address)?;
                ensure!(
                    crate::check(&execution, &circuit)? == execution.activity_schedule,
                    "native RecordMapCollections relation did not check"
                );
                let expected_returns = BTreeMap::from([
                    ("scalarSize".into(), json!(expected_size.to_string())),
                    ("scalarEmpty".into(), json!(expected_size == 0)),
                    ("recordSize".into(), json!(expected_size.to_string())),
                    ("recordEmpty".into(), json!(expected_size == 0)),
                ]);
                ensure!(
                    execution.returns_json() == expected_returns,
                    "native RecordMapCollections return values differ from the expected size and emptiness"
                );
                Ok::<_, anyhow::Error>(execution)
            };
            let verify_receipt = |bound: &BoundTransaction,
                                  receipt: &FinalizedReceipt,
                                  execution: &crate::Execution|
             -> anyhow::Result<()> {
                bound.check_receipt(receipt)?;
                ensure!(
                    receipt.chain.genesis == DEVELOPMENT_GENESIS,
                    "finalized receipt belongs to another genesis"
                );
                ensure!(
                    receipt.contract_address == target.contract_address(),
                    "finalized receipt belongs to another contract address"
                );
                ensure!(
                    receipt.contract_state == bound.expected_state(),
                    "finalized receipt bytes differ from the bound expected state"
                );
                let decoded: ContractState<Db> = native_decode(&receipt.contract_state)?;
                ensure!(
                    decoded.data.get_ref() == execution.after.state.get_ref(),
                    "decoded finalized RecordMap data differs from checked native execution"
                );
                Ok(())
            };
            let receipt_record = |receipt: &FinalizedReceipt| {
                json!({
                    "height": receipt.height,
                    "finalizedHeight": receipt.finalized_height,
                    "blockHash": receipt.block_hash,
                    "finalizedHash": receipt.finalized_hash,
                    "extrinsicHash": receipt.extrinsic_hash,
                    "transactionId": receipt.transaction_id,
                    "intentId": receipt.intent_id,
                    "stateBytes": receipt.contract_state.len(),
                    "stateSha256": hex::encode(sha2::Sha256::digest(&receipt.contract_state)),
                })
            };

            let mut receipts = Vec::new();
            let mut previous_receipt_state = deployment.contract_state.clone();
            let mut reset_finalized = false;
            for (active, adding, clear, size) in [
                (true, true, false, 1u64),
                (true, true, false, 1),
                (false, true, false, 2),
                (false, false, false, 2),
                (true, false, true, 0),
            ] {
                let inputs = call_inputs(active, 513, adding, clear);
                let execution = simulate(&model_state, &inputs, size)?;
                let (bound, receipt) = funded
                    .call_with_bound(&update, &mut current, &parameters, inputs)
                    .await?;
                verify_receipt(&bound, &receipt, &execution)?;
                if !adding && !clear {
                    ensure!(
                        receipt.contract_state == previous_receipt_state,
                        "inactive update changed finalized state bytes"
                    );
                }
                if clear {
                    let reset_state: ContractState<Db> = native_decode(&receipt.contract_state)?;
                    let StateValue::Array(slots) = reset_state.data.get_ref() else {
                        anyhow::bail!("expected finalized native state slots")
                    };
                    ensure!(
                        slots.len() == 2
                            && matches!(slots.get(0), Some(StateValue::Map(map)) if map.size() == 0)
                            && matches!(slots.get(1), Some(StateValue::Map(map)) if map.size() == 0),
                        "reset did not finalize two empty root Maps"
                    );
                    reset_finalized = true;
                }
                let checked_returns = execution.returns_json();
                model_state = execution.after.state;
                previous_receipt_state = receipt.contract_state.clone();
                let mut record = receipt_record(&receipt);
                record["checkedReturns"] = json!(checked_returns);
                receipts.push(record);
            }
            ensure!(reset_finalized, "reset receipt was not checked");

            println!(
                "{}",
                json!({
                    "profile": crate::profile::NAME,
                    "genesis": funded.node.policy.genesis,
                    "contractAddress": target.contract_address(),
                    "bundleManifestSha256": bundle_digest,
                    "degree": degree,
                    "deployment": receipt_record(&deployment),
                    "calls": receipts,
                    "distinctKeysDifferByActiveBool": true,
                    "inactiveUpdatePreservedExactFinalizedBytes": true,
                    "resetFinalizedBothMapsEmpty": true,
                })
            );
            Ok(())
        })
    }

    #[test]
    #[ignore = "submits funded NestedRecordMap calls to the authorized isolated localnet"]
    fn nested_record_map_finalizes_and_preserves_outer_and_inner_siblings() -> anyhow::Result<()> {
        use crate::{
            artifacts::{self, ContractBundleSet, Role},
            proof::WitnessContractTarget,
            load_circuit,
        };
        use anyhow::{Context, ensure};
        use futures::executor::block_on;
        use onchain_runtime::state::{ContractState, StateValue};
        use rand::{SeedableRng, rngs::StdRng};
        use sha2::Digest;
        use std::{collections::BTreeMap, env, path::Path};
        use transient_crypto::proofs::Zkir;

        block_on(async {
            let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
            let endpoint = live_endpoint()?;
            let directory = setting("NOCTIUM_NESTED_RECORD_MAP_BUNDLES")?;
            let pins: BTreeMap<String, String> =
                serde_json::from_str(&setting("NOCTIUM_NESTED_RECORD_MAP_MANIFESTS")?)?;
            let entries = ["initializeOwner", "upsert", "lookup", "removeMemo"];
            let mut bundles = Vec::with_capacity(entries.len());
            let mut degrees = BTreeMap::new();
            let mut plans = BTreeMap::new();
            let mut circuits = BTreeMap::new();
            for entry in entries {
                let pin = pins
                    .get(entry)
                    .with_context(|| format!("missing {entry} manifest pin"))?;
                let bundle = artifacts::verify(&Path::new(&directory).join(entry), Some(pin))?;
                let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
                ensure!(
                    plan.entrypoint == entry,
                    "unexpected NestedRecordMap entrypoint"
                );
                let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
                degrees.insert(entry.to_owned(), circuit.k());
                plans.insert(entry.to_owned(), plan);
                circuits.insert(entry.to_owned(), circuit);
                bundles.push(bundle);
            }

            let cache = ProofCache::new(
                setting("NOCTIUM_NESTED_RECORD_MAP_PARAMETER_CACHE")?.into(),
                "https://srs.midnight.network/".parse()?,
            )?;
            let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
            let mut parameters = BTreeMap::new();
            for entry in entries {
                parameters.insert(entry, cache.parameters(degrees[entry]).await?);
            }
            let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
            let target = WitnessContractTarget::from_state_config(
                ContractBundleSet::new(bundles)?,
                br#"{"state":{}}"#,
                ttl,
                &mut StdRng::from_entropy(),
            )?;
            let mut operations = BTreeMap::new();
            for entry in entries {
                operations.insert(entry, target.operation(entry, &parameters[entry], ttl)?);
            }
            let state_config = BTreeMap::from([("memos".to_owned(), json!([]))]);
            let mut model_state = crate::create_state(&plans["initializeOwner"], &state_config)?;
            let (deployed_state, deployment) = funded.deploy(&target, "initializeOwner").await?;
            let mut current = Some(deployed_state);
            let deployed: ContractState<Db> = native_decode(&deployment.contract_state)?;
            ensure!(
                deployment.contract_address == target.contract_address()
                    && deployed.data.get_ref() == model_state.get_ref(),
                "deployed NestedRecordMap state differs from its empty constructor"
            );
            let address = ContractAddress(HashOutput(
                hex::decode(target.contract_address())?
                    .try_into()
                    .map_err(|_| anyhow::anyhow!("invalid target contract address"))?,
            ));
            let bytes = |byte: u8| json!({"kind":"bytes", "values":vec![byte; 32]});
            let key_inputs = |owner: u8, active: bool, amount: u16| {
                BTreeMap::from([
                    ("owner".into(), bytes(owner)),
                    ("active".into(), json!(active)),
                    ("amount".into(), json!(amount.to_string())),
                ])
            };
            let init_inputs = |owner| BTreeMap::from([("owner".into(), bytes(owner))]);
            type Step<'a> = (&'a str, BTreeMap<String, Json>, BTreeMap<String, Json>);
            let mut steps: Vec<Step<'_>> = Vec::new();
            for owner in [1, 2] {
                steps.push(("initializeOwner", init_inputs(owner), BTreeMap::new()));
            }
            for (owner, active, value) in [(1, true, 11u16), (1, false, 22), (2, true, 99)] {
                let mut inputs = key_inputs(owner, active, 513);
                inputs.insert("value".into(), json!(value.to_string()));
                steps.push((
                    "upsert",
                    inputs,
                    BTreeMap::from([
                        ("presentBefore".into(), json!(false)),
                        ("presentAfter".into(), json!(true)),
                        ("storedValue".into(), json!(value.to_string())),
                    ]),
                ));
            }
            let mut lookup_inputs = key_inputs(1, true, 513);
            lookup_inputs.insert("shouldRead".into(), json!(true));
            steps.push((
                "lookup",
                lookup_inputs,
                BTreeMap::from([
                    ("present".into(), json!(true)),
                    ("storedValue".into(), json!("11")),
                ]),
            ));
            let mut removal_inputs = key_inputs(1, false, 513);
            removal_inputs.insert("removeIt".into(), json!(true));
            steps.push((
                "removeMemo",
                removal_inputs,
                BTreeMap::from([
                    ("presentBefore".into(), json!(true)),
                    ("presentAfter".into(), json!(false)),
                ]),
            ));

            let receipt_record = |receipt: &FinalizedReceipt| {
                json!({
                    "height": receipt.height,
                    "finalizedHeight": receipt.finalized_height,
                    "finalizedHash": receipt.finalized_hash,
                    "transactionId": receipt.transaction_id,
                    "stateBytes": receipt.contract_state.len(),
                    "stateSha256": hex::encode(sha2::Sha256::digest(&receipt.contract_state)),
                })
            };
            let mut calls = Vec::with_capacity(steps.len());
            for (entry, inputs, expected_returns) in steps {
                let snapshot = funded.node.sync()?;
                let execution = crate::prepare(
                    &plans[entry],
                    &inputs,
                    &model_state,
                    &snapshot.state.parameters,
                    address,
                )?;
                ensure!(
                    crate::check(&execution, &circuits[entry])? == execution.activity_schedule,
                    "native NestedRecordMap {entry} relation did not check"
                );
                ensure!(
                    execution.returns_json() == expected_returns,
                    "native NestedRecordMap {entry} returns differ from expectations"
                );
                let (bound, receipt) = funded
                    .call_with_bound(&operations[entry], &mut current, &parameters[entry], inputs)
                    .await?;
                bound.check_receipt(&receipt)?;
                ensure!(
                    receipt.chain.genesis == DEVELOPMENT_GENESIS
                        && receipt.contract_address == target.contract_address()
                        && receipt.contract_state == bound.expected_state(),
                    "finalized NestedRecordMap receipt has the wrong chain, contract, or state bytes"
                );
                let decoded: ContractState<Db> = native_decode(&receipt.contract_state)?;
                ensure!(
                    decoded.data.get_ref() == execution.after.state.get_ref(),
                    "decoded finalized NestedRecordMap state differs from checked native execution"
                );
                let mut record = receipt_record(&receipt);
                record["entrypoint"] = json!(entry);
                record["checkedReturns"] = json!(execution.returns_json());
                calls.push(record);
                model_state = execution.after.state;
            }

            let snapshot = funded.node.sync()?;
            let stored = snapshot.state.contract.get(&address);
            let stored = stored.context("the node has no NestedRecordMap contract")?;
            let StateValue::Array(slots) = stored.data.get_ref() else {
                anyhow::bail!("expected final NestedRecordMap state slots")
            };
            let owners = match slots.get(0) {
                Some(StateValue::Map(owners)) if slots.len() == 1 => owners,
                _ => anyhow::bail!("expected one NestedRecordMap field"),
            };
            ensure!(owners.size() == 2, "the node must hold exactly two owners");
            let removed = stored_memo(owners, 1, (false, 513));
            let kept = [1, 2].map(|owner| stored_memo(owners, owner, (true, 513)));
            ensure!(
                removed.is_none() && kept == [Some(11), Some(99)],
                "the node holds other memos: {removed:?} {kept:?}"
            );
            println!(
                "{}",
                json!({
                    "contractAddress": target.contract_address(),
                    "genesis": funded.node.policy.genesis,
                    "bundleManifestSha256": pins,
                    "k": degrees,
                    "deployment": receipt_record(&deployment),
                    "calls": calls,
                    "finalOwners": owners.size(),
                    "nativeStateMatchedEveryFinalizedReceipt": true,
                    "memosAfterRemoval": {
                        "ownerOne": kept[0], "ownerOneRemoved": removed, "ownerTwo": kept[1],
                    },
                })
            );
            Ok(())
        })
    }
