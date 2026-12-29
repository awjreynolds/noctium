#[test]
#[ignore = "requires authenticated NativeMapDefault bundles and the funded development node"]
fn native_map_default_inserts_and_preserves_siblings() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        load_circuit,
        proof::WitnessContractTarget,
    };
    use anyhow::{Context, ensure};
    use futures::executor::block_on;
    use onchain_runtime::state::{ContractState, StateValue};
    use rand::{SeedableRng, rngs::StdRng};
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::{curve::Fr, proofs::Zkir};

    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let directory = setting("NOCTIUM_MAP_DEFAULT_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_MAP_DEFAULT_MANIFESTS")?)?;
        let entries = [
            "seed",
            "defaultValue",
            "clear",
            "defaults",
            "missingParent",
            "defaultHistoric",
            "appendHistoric",
            "checkHistoricZero",
            "resetHistoric",
        ];
        let mut bundles = Vec::with_capacity(entries.len());
        let mut degrees = BTreeMap::<String, u8>::new();
        let mut plans = BTreeMap::<String, crate::Plan>::new();
        for entry in entries {
            let pin = pins
                .get(entry)
                .with_context(|| format!("missing {entry} manifest pin"))?;
            let bundle = artifacts::verify(&Path::new(&directory).join(entry), Some(pin))?;
            if matches!(entry, "seed" | "defaultValue") {
                degrees.insert(
                    entry.to_owned(),
                    load_circuit(bundle.file(Role::Circuit)?)?.k(),
                );
                plans.insert(
                    entry.to_owned(),
                    serde_json::from_slice(bundle.file(Role::Plan)?)?,
                );
            }
            bundles.push(bundle);
        }
        let seed_degree = degrees["seed"];
        let default_degree = degrees["defaultValue"];
        let cache = ProofCache::new(
            setting("NOCTIUM_MAP_DEFAULT_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_MAP_DEFAULT_NODE")?, &cache).await?;
        let seed_parameters = cache.parameters(seed_degree).await?;
        let default_parameters = cache.parameters(default_degree).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let empty_state_config = br#"{"state":{}}"#;
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            empty_state_config,
            ttl,
            &mut rng,
        )?;
        let seed = target.operation("seed", &seed_parameters, ttl)?;
        let default = target.operation("defaultValue", &default_parameters, ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "seed").await?;
        let mut current = Some(deployed);
        let inputs = |plan: &crate::Plan, key: u64, amount: u64| {
            plan.circuit
                .inputs
                .iter()
                .map(|input| {
                    let value = match input.name.as_str() {
                        "owner" => json!({"kind":"bytes","values":vec![7u8;32]}),
                        "key" => json!(key.to_string()),
                        "amount" => json!(amount.to_string()),
                        "enabled" => json!(true),
                        other => panic!("unexpected NativeMapDefault input {other}"),
                    };
                    (input.name.clone(), value)
                })
                .collect::<BTreeMap<_, _>>()
        };
        let assert_values = |receipt: &FinalizedReceipt, expected: &[(u64, u64)]| {
            let state: ContractState<Db> = native_decode(&receipt.contract_state)?;
            let StateValue::Array(slots) = state.data.get_ref() else {
                anyhow::bail!("expected native state slots")
            };
            let Some(StateValue::Map(values)) = slots.get(0) else {
                anyhow::bail!("expected root values Map in slot zero")
            };
            ensure!(
                values.size() == expected.len(),
                "Map entry count differs from expected finalized state"
            );
            for &(key, amount) in expected {
                let entry = values.get(&crate::field_value(Fr::from(key)));
                let Some(StateValue::Cell(value)) = entry.as_deref() else {
                    anyhow::bail!("expected Map cell at key {key}")
                };
                ensure!(
                    **value == crate::field_value(Fr::from(amount)),
                    "finalized Map value differs at key {key}"
                );
            }
            Ok::<_, anyhow::Error>(())
        };

        let seeded_one = funded
            .call(
                &seed,
                &mut current,
                &seed_parameters,
                inputs(&plans["seed"], 1, 19),
            )
            .await?;
        let seeded = funded
            .call(
                &seed,
                &mut current,
                &seed_parameters,
                inputs(&plans["seed"], 2, 23),
            )
            .await?;
        assert_values(&seeded, &[(1, 19), (2, 23)])?;
        let inserted_default = funded
            .call(
                &default,
                &mut current,
                &default_parameters,
                inputs(&plans["defaultValue"], 3, 99),
            )
            .await?;
        assert_values(&inserted_default, &[(1, 19), (2, 23), (3, 0)])?;
        let replaced = funded
            .call(
                &default,
                &mut current,
                &default_parameters,
                inputs(&plans["defaultValue"], 1, 99),
            )
            .await?;
        assert_values(&replaced, &[(1, 0), (2, 23), (3, 0)])?;

        println!(
            "{}",
            json!({
                "contractAddress": target.contract_address(),
                "deploymentHeight": deployment.height,
                "seedHeights": [seeded_one.height, seeded.height],
                "missingDefaultHeight": inserted_default.height,
                "replacementHeight": replaced.height,
                "transactionIds": [seeded_one.transaction_id, seeded.transaction_id, inserted_default.transaction_id, replaced.transaction_id],
                "finalValues": [[1, 0], [2, 23], [3, 0]],
                "missingKeyInsertedAsZero": true,
                "nonzeroKeyReplacedWithZero": true,
                "siblingValuesPreserved": true,
                "bundleManifestSha256": pins,
                "k": {"seed": seed_degree, "defaultValue": default_degree},
            })
        );
        Ok(())
    })
}

#[test]
#[ignore = "requires authenticated NativeMapRemove bundles and the funded development node"]
fn nested_map_remove_finalizes_and_preserves_siblings() -> anyhow::Result<()> {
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
    use std::{env, path::Path};
    use storage::{arena::Sp, storage::HashMap};
    use transient_crypto::{curve::Fr, proofs::Zkir};

    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let directory = setting("NOCTIUM_MAP_REMOVE_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_MAP_REMOVE_MANIFESTS")?)?;
        let bundle = |operation: &str| {
            let pin = pins
                .get(operation)
                .context("missing operation manifest pin")?;
            Ok::<_, anyhow::Error>(artifacts::verify(
                &Path::new(&directory).join(operation),
                Some(pin),
            )?)
        };
        let seed_bundle = bundle("seed")?;
        let remove_bundle = bundle("remove")?;
        let remove_plan: crate::Plan = serde_json::from_slice(remove_bundle.file(Role::Plan)?)?;
        let subtree_bundle = bundle("removeOwner")?;
        let seed_degree = load_circuit(seed_bundle.file(Role::Circuit)?)?.k();
        let remove_degree = load_circuit(remove_bundle.file(Role::Circuit)?)?.k();
        let subtree_degree = load_circuit(subtree_bundle.file(Role::Circuit)?)?.k();
        let cache = ProofCache::new(
            setting("NOCTIUM_MAP_REMOVE_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_MAP_REMOVE_NODE")?, &cache).await?;
        let seed_parameters = cache.parameters(seed_degree).await?;
        let remove_parameters = cache.parameters(remove_degree).await?;
        let subtree_parameters = cache.parameters(subtree_degree).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![seed_bundle, remove_bundle, subtree_bundle])?,
            br#"{"state":{}}"#,
            ttl,
            &mut rng,
        )?;
        let seed = target.operation("seed", &seed_parameters, ttl)?;
        let remove = target.operation("remove", &remove_parameters, ttl)?;
        let remove_owner = target.operation("removeOwner", &subtree_parameters, ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "seed").await?;
        let mut current = Some(deployed);

        let bytes = |byte: u8| json!({"kind":"bytes","values":vec![byte;32]});
        let remove_inputs = |owner| {
            BTreeMap::from([
                ("owner".into(), bytes(owner)),
                ("spender".into(), bytes(1)),
                ("enabled".into(), json!(true)),
            ])
        };
        let seed_inputs = BTreeMap::from([
            ("ownerA".into(), bytes(0)),
            ("ownerB".into(), bytes(3)),
            ("target".into(), bytes(1)),
            ("sibling".into(), bytes(2)),
        ]);
        let seeded = funded
            .call(&seed, &mut current, &seed_parameters, seed_inputs)
            .await?;
        let mut refusals = crate::refusal::Refusals::default();
        RefusedCall {
            operation: &remove,
            parameters: &remove_parameters,
            plan: &remove_plan,
            inputs: remove_inputs(9),
            state: &seeded.contract_state,
        }
        .refuse(
            &funded,
            &mut current,
            &mut refusals,
            (
                "a removal below a parent that does not exist",
                "native state transcript rejected",
            ),
        )?;
        let removed = funded
            .call(&remove, &mut current, &remove_parameters, remove_inputs(0))
            .await?;
        let repeated = funded
            .call(&remove, &mut current, &remove_parameters, remove_inputs(0))
            .await?;
        ensure!(
            removed.contract_state == repeated.contract_state,
            "repeat removal changed state"
        );

        let subtree_inputs = |owner, enabled| {
            BTreeMap::from([
                ("owner".into(), bytes(owner)),
                ("enabled".into(), json!(enabled)),
            ])
        };
        let subtree = funded
            .call(
                &remove_owner,
                &mut current,
                &subtree_parameters,
                subtree_inputs(0, true),
            )
            .await?;
        let repeated_subtree = funded
            .call(
                &remove_owner,
                &mut current,
                &subtree_parameters,
                subtree_inputs(0, true),
            )
            .await?;
        let inactive_subtree = funded
            .call(
                &remove_owner,
                &mut current,
                &subtree_parameters,
                subtree_inputs(3, false),
            )
            .await?;
        ensure!(
            subtree.contract_state == repeated_subtree.contract_state
                && subtree.contract_state == inactive_subtree.contract_state,
            "repeat or inactive subtree removal changed state"
        );

        let expected = |keep_owner, keep_target| {
            let record = |x: u64| {
                StateValue::Cell(Sp::new(AlignedValue::concat(&[
                    crate::field_value(Fr::from(x)),
                    crate::field_value(Fr::from(x + 1)),
                ])))
            };
            let mut owner_a = HashMap::new().insert([2u8; 32].into(), record(20));
            if keep_target {
                owner_a = owner_a.insert([1u8; 32].into(), record(10));
            }
            let owner_b = HashMap::new().insert([1u8; 32].into(), record(30));
            let mut owners = HashMap::new().insert([3u8; 32].into(), StateValue::Map(owner_b));
            if keep_owner {
                owners = owners.insert([0u8; 32].into(), StateValue::Map(owner_a));
            }
            StateValue::Array(vec![StateValue::Map(owners)].into())
        };
        let seed_state: ContractState<Db> = native_decode(&seeded.contract_state)?;
        let final_state: ContractState<Db> = native_decode(&removed.contract_state)?;
        ensure!(
            *seed_state.data.get_ref() == expected(true, true),
            "seeded records differ"
        );
        ensure!(
            *final_state.data.get_ref() == expected(true, false),
            "removed record or survivors differ"
        );
        let subtree_state: ContractState<Db> = native_decode(&subtree.contract_state)?;
        ensure!(
            *subtree_state.data.get_ref() == expected(false, false),
            "removed subtree or surviving owner differs"
        );
        println!(
            "{}",
            json!({
                "contractAddress": target.contract_address(),
                "deploymentHeight": deployment.height,
                "seedHeight": seeded.height,
                "removeHeight": removed.height,
                "repeatHeight": repeated.height,
                "removeOwnerHeight": subtree.height,
                "repeatOwnerHeight": repeated_subtree.height,
                "inactiveOwnerHeight": inactive_subtree.height,
                "transactionIds": [seeded.transaction_id, removed.transaction_id, repeated.transaction_id,
                    subtree.transaction_id, repeated_subtree.transaction_id, inactive_subtree.transaction_id],
                "refused": refusals.reasons(),
                "siblingRecordsPreserved": true,
                "repeatStateUnchanged": true,
                "subtreeRemovedAndOtherOwnerPreserved": true,
                "repeatAndInactiveSubtreeStateUnchanged": true,
                "exactPredictedStateAccepted": true,
                "bundleManifestSha256": pins,
                "k": {"seed":seed_degree,"remove":remove_degree,"removeOwner":subtree_degree},
            })
        );
        Ok(())
    })
}
