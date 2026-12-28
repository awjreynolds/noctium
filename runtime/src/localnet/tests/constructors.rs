#[test]
#[ignore = "requires authenticated SealedMapConstructor bundles and the funded development node"]
fn sealed_map_constructor_finalizes_exact_seeded_map_and_read_only_get() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        load_circuit,
        proof::WitnessContractTarget,
    };
    use anyhow::{Context, ensure};
    use base_crypto::fab::AlignedValue;
    use futures::executor::block_on;
    use onchain_runtime::state::{ContractState, StateValue};
    use rand::{SeedableRng, rngs::StdRng};
    use sha2::Digest;
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::{curve::Fr, proofs::Zkir};

    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let directory = setting("NOCTIUM_SEALED_MAP_FUNDED_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_SEALED_MAP_FUNDED_MANIFESTS")?)?;
        let bundle = |entry: &str| {
            let pin = pins
                .get(entry)
                .with_context(|| format!("missing {entry} manifest pin"))?;
            Ok::<_, anyhow::Error>(artifacts::verify(
                &Path::new(&directory).join(entry),
                Some(pin),
            )?)
        };
        let get_bundle = bundle("get")?;
        let touch_bundle = bundle("touch")?;
        let get_k = load_circuit(get_bundle.file(Role::Circuit)?)?.k();
        let touch_k = load_circuit(touch_bundle.file(Role::Circuit)?)?.k();
        let get_plan: crate::Plan = serde_json::from_slice(get_bundle.file(Role::Plan)?)?;
        let constructor_arguments =
            BTreeMap::from([("key".into(), json!("5")), ("value".into(), json!("42"))]);
        let expected_state = crate::construct_state(&get_plan, &constructor_arguments)?;
        let StateValue::Array(expected_slots) = expected_state.get_ref() else {
            anyhow::bail!("native constructor did not produce state slots")
        };
        let Some(StateValue::Map(expected_entries)) = expected_slots.get(0) else {
            anyhow::bail!("native constructor did not seed the sealed Map")
        };
        ensure!(
            expected_entries.size() == 1,
            "native constructor Map does not have exactly one entry"
        );
        let expected_key = crate::field_value(Fr::from(5u64));
        let expected_entry = expected_entries.get(&expected_key);
        let Some(StateValue::Cell(expected_value)) = expected_entry.as_deref() else {
            anyhow::bail!("native constructor omitted the seeded Map value")
        };
        ensure!(
            **expected_value == AlignedValue::from(42u64),
            "native constructor seeded the wrong Map value"
        );
        ensure!(
            matches!(expected_slots.get(1), Some(StateValue::Map(map)) if map.size() == 0),
            "native constructor did not leave the neighboring sealed Map empty"
        );
        let state_config = br#"{"state":{"key":"5","value":"42"}}"#;
        let cache = ProofCache::new(
            setting("NOCTIUM_SEALED_MAP_FUNDED_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_SEALED_MAP_FUNDED_NODE")?, &cache).await?;
        let get_parameters = cache.parameters(get_k).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![get_bundle, touch_bundle])?,
            state_config,
            ttl,
            &mut rng,
        )?;
        let get = target.operation("get", &get_parameters, ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "get").await?;
        let deployed_state: ContractState<Db> = native_decode(&deployment.contract_state)?;
        ensure!(
            deployed_state.data.get_ref() == expected_state.get_ref(),
            "deployment state does not match the exact native constructor state"
        );

        let mut current = Some(deployed);
        let read = funded
            .call(
                &get,
                &mut current,
                &get_parameters,
                BTreeMap::from([("key".into(), json!("5"))]),
            )
            .await?;
        let final_state: ContractState<Db> = native_decode(&read.contract_state)?;
        ensure!(
            final_state.data.get_ref() == expected_state.get_ref(),
            "funded get changed the finalized constructor state"
        );

        let receipt = |stage: &str, item: &crate::client::FinalizedReceipt| {
            json!({
                "stage": stage,
                "chain": &item.chain,
                "height": item.height,
                "blockHash": item.block_hash,
                "finalizedHeight": item.finalized_height,
                "finalizedHash": item.finalized_hash,
                "extrinsicHash": item.extrinsic_hash,
                "extrinsicIndex": item.extrinsic_index,
                "transactionId": item.transaction_id,
                "intentId": item.intent_id,
                "contractAddress": item.contract_address,
                "contractStateSha256": hex::encode(sha2::Sha256::digest(&item.contract_state)),
            })
        };
        println!(
            "{}",
            json!({
                "contractAddress": target.contract_address(),
                "constructorArguments": {"key":"5","value":"42"},
                "deploymentMatchedExactConstructState": true,
                "getFinalizedStateMatchedExactConstructState": true,
                "neighboringEmptySealedMapPreserved": true,
                "receipts": [receipt("deployment", &deployment), receipt("get", &read)],
                "bundleManifestSha256": pins,
                "k": {"get":get_k,"touch":touch_k},
                "environment": [
                    "NOCTIUM_SEALED_MAP_FUNDED_BUNDLES",
                    "NOCTIUM_SEALED_MAP_FUNDED_MANIFESTS",
                    "NOCTIUM_SEALED_MAP_FUNDED_PARAMETER_CACHE",
                    "NOCTIUM_SEALED_MAP_FUNDED_NODE",
                ],
            })
        );
        Ok(())
    })
}

#[test]
#[ignore = "requires an authenticated RecordConstructor bundle and funded development node"]
fn funded_record_constructor_deploys_and_reads_initialized_state() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        load_circuit,
        proof::WitnessContractTarget,
    };
    use anyhow::{Context, ensure};
    use onchain_runtime::state::ContractState;
    use rand::{SeedableRng, rngs::StdRng};
    use sha2::Digest;
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::proofs::Zkir;

    futures::executor::block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let manifest = setting("NOCTIUM_RECORD_CONSTRUCTOR_FUNDED_MANIFEST_SHA256")?;
        let bundle = artifacts::verify(
            Path::new(&setting("NOCTIUM_RECORD_CONSTRUCTOR_FUNDED_BUNDLE")?),
            Some(&manifest),
        )?;
        let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        ensure!(
            plan.entrypoint == "inspect",
            "unexpected record constructor entrypoint"
        );
        let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
        let degree = circuit.k();
        let cache = ProofCache::new(
            setting("NOCTIUM_RECORD_CONSTRUCTOR_FUNDED_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_RECORD_CONSTRUCTOR_FUNDED_NODE")?, &cache)
                .await?;
        let parameters = cache.parameters(degree).await?;
        let owner = json!({"kind": "bytes", "values": ([1u8; 32])});
        let arguments = BTreeMap::from([
            ("owner".into(), owner.clone()),
            ("amount".into(), json!("19")),
            ("count".into(), json!("7")),
            ("active".into(), json!(true)),
        ]);
        let expected_state = crate::construct_state(&plan, &arguments)?;
        let state_config = serde_json::to_vec(&json!({"state": arguments}))?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![bundle])?,
            &state_config,
            ttl,
            &mut StdRng::from_entropy(),
        )?;
        let (deployed, deployment) = funded.deploy(&target, "inspect").await?;
        let state: ContractState<Db> = native_decode(&deployment.contract_state)?;
        ensure!(
            state.data.get_ref() == expected_state.get_ref(),
            "finalized deployment differs from the checked constructor"
        );
        let address = ContractAddress(HashOutput(
            hex::decode(target.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid contract address"))?,
        ));
        let inputs = BTreeMap::from([("owner".into(), owner)]);
        let snapshot = funded.node.sync()?;
        let execution = crate::prepare(
            &plan,
            &inputs,
            &state.data,
            &snapshot.state.parameters,
            address,
        )?;
        ensure!(
            crate::check(&execution, &circuit)? == execution.activity_schedule,
            "constructor read does not match the native circuit"
        );
        let returns = execution.returns_json();
        ensure!(
            returns
                == BTreeMap::from([
                    ("cellAmount".into(), json!("19")),
                    ("cellCount".into(), json!("7")),
                    ("cellActive".into(), json!(true)),
                    ("mapAmount".into(), json!("19")),
                    ("mapCount".into(), json!("7")),
                    ("mapActive".into(), json!(true)),
                ]),
            "record constructor read returned unexpected fields"
        );
        let operation = target.operation("inspect", &parameters, ttl)?;
        let call = funded
            .call(&operation, &mut Some(deployed), &parameters, inputs)
            .await?;
        ensure!(
            call.contract_state == deployment.contract_state,
            "read changed the finalized record state"
        );
        let receipt = |item: &FinalizedReceipt| {
            json!({
                "height": item.height,
                "blockHash": item.block_hash,
                "finalizedHash": item.finalized_hash,
                "transactionId": item.transaction_id,
                "stateSha256": hex::encode(sha2::Sha256::digest(&item.contract_state)),
            })
        };
        println!(
            "{}",
            json!({
                "profile": crate::profile::NAME,
                "genesis": funded.node.policy.genesis,
                "contractAddress": target.contract_address(),
                "bundleManifestSha256": manifest,
                "degree": degree,
                "deployment": receipt(&deployment),
                "inspect": receipt(&call),
                "checkedReturns": returns,
                "stateUnchanged": true,
            })
        );
        Ok(())
    })
}
