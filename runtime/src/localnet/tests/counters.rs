#[test]
#[ignore = "requires authenticated CounterCompare bundles and the funded development node"]
fn counter_comparison_finalizes_on_ledger() -> anyhow::Result<()> {
    use crate::load_circuit;
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        proof::WitnessContractTarget,
    };
    use anyhow::{Context, ensure};
    use base_crypto::fab::AlignedValue;
    use futures::executor::block_on;
    use onchain_runtime::state::{ContractState, StateValue};
    use rand::{SeedableRng, rngs::StdRng};
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::proofs::Zkir;

    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let directory = setting("NOCTIUM_COUNTER_COMPARE_BUNDLES")?;
        let manifest_pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_COUNTER_COMPARE_MANIFESTS")?)?;
        let entries = ["inspect", "seedNested", "inspectNested"];
        let mut bundles = Vec::new();
        let mut degrees = BTreeMap::new();
        let mut plans = BTreeMap::<_, crate::Plan>::new();
        for entry in entries {
            let digest = manifest_pins
                .get(entry)
                .context("missing operation manifest pin")?;
            let bundle = artifacts::verify(&Path::new(&directory).join(entry), Some(digest))?;
            degrees.insert(entry, load_circuit(bundle.file(Role::Circuit)?)?.k());
            plans.insert(entry, serde_json::from_slice(bundle.file(Role::Plan)?)?);
            bundles.push(bundle);
        }
        let cache = ProofCache::new(
            setting("NOCTIUM_COUNTER_COMPARE_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_COUNTER_COMPARE_NODE")?, &cache).await?;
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
        let (deployed, deploy_receipt) = funded.deploy(&target, "inspect").await?;
        let mut current = Some(deployed);
        let inputs = BTreeMap::from([
            ("owner".into(), json!({"kind":"bytes","values":vec![1; 32]})),
            (
                "spender".into(),
                json!({"kind":"bytes","values":vec![2; 32]}),
            ),
            ("threshold".into(), json!("301")),
            ("enabled".into(), json!(true)),
        ]);
        let nested = target.operation("inspectNested", &parameters["inspectNested"], ttl)?;
        let mut refusals = crate::refusal::Refusals::default();
        RefusedCall {
            operation: &nested,
            parameters: &parameters["inspectNested"],
            plan: &plans["inspectNested"],
            inputs: inputs.clone(),
            state: &deploy_receipt.contract_state,
        }
        .refuse(
            &funded,
            &mut current,
            &mut refusals,
            (
                "a comparison of a Counter that does not exist",
                "missing map path key",
            ),
        )?;

        let mut receipts = Vec::new();
        for entry in entries {
            let params = &parameters[entry];
            let operation = target.operation(entry, params, ttl)?;
            receipts.push(
                funded
                    .call(&operation, &mut current, params, inputs.clone())
                    .await?,
            );
        }
        let [standalone, seed, nested] = receipts.as_slice() else {
            anyhow::bail!("expected three finalized operations");
        };
        ensure!(
            seed.contract_state == nested.contract_state,
            "ordered read changed finalized state"
        );
        let state: ContractState<Db> = native_decode(&nested.contract_state)?;
        let StateValue::Array(slots) = state.data.get_ref() else {
            anyhow::bail!("expected native state slots");
        };
        let Some(StateValue::Cell(counter)) = slots.get(0) else {
            anyhow::bail!("expected standalone counter");
        };
        ensure!(
            **counter == AlignedValue::from(300u64),
            "finalized counter did not reach 300"
        );
        let Some(StateValue::Map(owners)) = slots.get(1) else {
            anyhow::bail!("expected nested Counter map");
        };
        let owner = owners.get(&AlignedValue::from([1u8; 32]));
        let Some(StateValue::Map(spenders)) = owner.as_deref() else {
            anyhow::bail!("expected seeded owner map");
        };
        let spender = spenders.get(&AlignedValue::from([2u8; 32]));
        let Some(StateValue::Cell(nested_counter)) = spender.as_deref() else {
            anyhow::bail!("expected seeded nested Counter");
        };
        ensure!(
            **nested_counter == AlignedValue::from(300u64),
            "nested Counter differs from 300"
        );
        println!(
            "{}",
            json!({
                "contractAddress": target.contract_address(),
                "deploymentHeight": deploy_receipt.height,
                "callHeights": [standalone.height, seed.height, nested.height],
                "transactionIds": [standalone.transaction_id, seed.transaction_id, nested.transaction_id],
                "threshold": 301,
                "finalizedCounter": 300,
                "finalizedNestedCounter": 300,
                "refused": refusals.reasons(),
                "nestedReadStateUnchanged": true,
                "exactPredictedStateAccepted": true,
                "bundleManifestSha256": manifest_pins,
                "k": degrees,
            })
        );
        Ok(())
    })
}

#[test]
#[ignore = "requires authenticated CounterAmounts bundles and the funded development node"]
fn counter_amounts_finalize_dynamic_updates_on_ledger() -> anyhow::Result<()> {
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
    use transient_crypto::proofs::Zkir;

    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let directory = setting("NOCTIUM_COUNTER_AMOUNTS_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_COUNTER_AMOUNTS_MANIFESTS")?)?;
        let entries = ["apply", "reduce", "guarded"];
        let mut bundles = Vec::with_capacity(entries.len());
        let mut degrees = BTreeMap::new();
        let mut plans = BTreeMap::<_, crate::Plan>::new();
        for entry in entries {
            let pin = pins
                .get(entry)
                .with_context(|| format!("missing {entry} manifest pin"))?;
            let bundle = artifacts::verify(&Path::new(&directory).join(entry), Some(pin))?;
            degrees.insert(entry, load_circuit(bundle.file(Role::Circuit)?)?.k());
            plans.insert(entry, serde_json::from_slice(bundle.file(Role::Plan)?)?);
            bundles.push(bundle);
        }

        let cache = ProofCache::new(
            setting("NOCTIUM_COUNTER_AMOUNTS_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_COUNTER_AMOUNTS_NODE")?, &cache).await?;
        let mut parameters = BTreeMap::new();
        for (entry, degree) in &degrees {
            parameters.insert(*entry, cache.parameters(*degree).await?);
        }

        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            br#"{"state":{"initial":"10"}}"#,
            ttl,
            &mut rng,
        )?;
        let apply = target.operation("apply", &parameters["apply"], ttl)?;
        let reduce = target.operation("reduce", &parameters["reduce"], ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "apply").await?;
        let mut current = Some(deployed);

        let inputs = |amount: u16| {
            BTreeMap::from([
                ("owner".into(), json!({"kind":"bytes","values":vec![4; 32]})),
                (
                    "spender".into(),
                    json!({"kind":"bytes","values":vec![7; 32]}),
                ),
                ("amount".into(), json!(amount.to_string())),
                ("enabled".into(), json!(true)),
            ])
        };
        let mut refusals = crate::refusal::Refusals::default();
        RefusedCall {
            operation: &reduce,
            parameters: &parameters["reduce"],
            plan: &plans["reduce"],
            inputs: inputs(1),
            state: &deployment.contract_state,
        }
        .refuse(
            &funded,
            &mut current,
            &mut refusals,
            (
                "a reduction of a Counter that does not exist",
                "missing map path key",
            ),
        )?;

        let zero = funded
            .call(&apply, &mut current, &parameters["apply"], inputs(0))
            .await?;
        let increased = funded
            .call(&apply, &mut current, &parameters["apply"], inputs(3))
            .await?;
        let reduced = funded
            .call(&reduce, &mut current, &parameters["reduce"], inputs(2))
            .await?;

        let assert_finalized = |receipt: &FinalizedReceipt, total: u64, epoch: Option<u64>| {
            let state: ContractState<Db> = native_decode(&receipt.contract_state)?;
            let StateValue::Array(slots) = state.data.get_ref() else {
                anyhow::bail!("expected native CounterAmounts state slots")
            };
            let Some(StateValue::Cell(counter)) = slots.get(0) else {
                anyhow::bail!("expected standalone Counter")
            };
            ensure!(
                **counter == AlignedValue::from(total),
                "finalized standalone Counter differs from {total}"
            );
            let Some(StateValue::Map(owners)) = slots.get(1) else {
                anyhow::bail!("expected nested Counter map")
            };
            let owner = owners.get(&AlignedValue::from([4u8; 32]));
            match (owner.as_deref(), epoch) {
                (None, None) => {}
                (Some(StateValue::Map(spenders)), Some(expected)) => {
                    let spender = spenders.get(&AlignedValue::from([7u8; 32]));
                    let Some(StateValue::Cell(counter)) = spender.as_deref() else {
                        anyhow::bail!("expected nested spender Counter")
                    };
                    ensure!(
                        **counter == AlignedValue::from(expected),
                        "finalized nested Counter differs from {expected}"
                    );
                }
                _ => anyhow::bail!("nested Counter presence differs from expectation"),
            }
            Ok::<_, anyhow::Error>(())
        };
        assert_finalized(&deployment, 10, None)?;
        assert_finalized(&zero, 10, Some(0))?;
        assert_finalized(&increased, 13, Some(3))?;
        assert_finalized(&reduced, 11, Some(1))?;

        println!(
            "{}",
            json!({
                "contractAddress": target.contract_address(),
                "deploymentHeight": deployment.height,
                "callHeights": [zero.height, increased.height, reduced.height],
                "bundleManifestSha256": pins,
                "k": degrees,
                "operations": ["apply(amount=0)", "apply(amount=3)", "reduce(amount=2)"],
                "refused": refusals.reasons(),
                "finalizedStates": [
                    {"total":10,"nested":null},
                    {"total":10,"nested":0},
                    {"total":13,"nested":3},
                    {"total":11,"nested":1}
                ]
            })
        );
        Ok(())
    })
}

#[test]
#[ignore = "requires authenticated NativeCounter bundles and the funded development node"]
fn counter_reads_and_resets_finalize_on_ledger() -> anyhow::Result<()> {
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
    use transient_crypto::proofs::Zkir;

    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let directory = setting("NOCTIUM_COUNTER_TRANSITIONS_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_COUNTER_TRANSITIONS_MANIFESTS")?)?;
        let entries = [
            "bump",
            "reduce",
            "resetCounters",
            "guarded",
            "readCounters",
            "readTotal",
        ];
        let mut bundles = Vec::new();
        let mut artifacts = BTreeMap::new();
        for entry in entries {
            let pin = pins.get(entry).context("missing operation manifest pin")?;
            let bundle = artifacts::verify(&Path::new(&directory).join(entry), Some(pin))?;
            let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
            artifacts.insert(entry, (plan, load_circuit(bundle.file(Role::Circuit)?)?));
            bundles.push(bundle);
        }
        let cache = ProofCache::new(
            setting("NOCTIUM_COUNTER_TRANSITIONS_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_COUNTER_TRANSITIONS_NODE")?, &cache)
                .await?;
        let mut parameters = BTreeMap::new();
        for (entry, (_, circuit)) in &artifacts {
            parameters.insert(*entry, cache.parameters(circuit.k()).await?);
        }
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            br#"{"state":{}}"#,
            ttl,
            &mut rng,
        )?;
        let (deployed, deployment) = funded.deploy(&target, "readTotal").await?;
        let mut current = Some(deployed);
        let inputs = |entry: &str, spender: u8| {
            artifacts[entry]
                .0
                .circuit
                .inputs
                .iter()
                .map(|input| {
                    let value = match input.name.as_str() {
                        "owner" => json!({"kind":"bytes","values":vec![0u8;32]}),
                        "spender" => json!({"kind":"bytes","values":vec![spender;32]}),
                        "enabled" => json!(true),
                        other => panic!("unexpected Counter fixture input {other}"),
                    };
                    (input.name.clone(), value)
                })
                .collect::<BTreeMap<_, _>>()
        };
        let call =
            async |entry: &str, spender, state: &mut Option<crate::proof::CurrentStateContext>| {
                let params = &parameters[entry];
                let operation = target.operation(entry, params, ttl)?;
                funded
                    .call(&operation, state, params, inputs(entry, spender))
                    .await
            };
        let mut refusals = crate::refusal::Refusals::default();
        let mut refuse = |entry: &str,
                          spender,
                          state: &[u8],
                          current: &mut Option<crate::proof::CurrentStateContext>,
                          expected|
         -> anyhow::Result<()> {
            let parameters = &parameters[entry];
            RefusedCall {
                operation: &target.operation(entry, parameters, ttl)?,
                parameters,
                plan: &artifacts[entry].0,
                inputs: inputs(entry, spender),
                state,
            }
            .refuse(&funded, current, &mut refusals, expected)
        };
        let values = |receipt: &FinalizedReceipt,
                      total,
                      expected_epochs: &[(u8, u64)]|
         -> anyhow::Result<()> {
            let state: ContractState<Db> = native_decode(&receipt.contract_state)?;
            let StateValue::Array(slots) = state.data.get_ref() else {
                anyhow::bail!("expected native state slots");
            };
            let Some(StateValue::Cell(counter)) = slots.get(0) else {
                anyhow::bail!("expected standalone Counter");
            };
            ensure!(
                **counter == AlignedValue::from(total),
                "standalone Counter differs"
            );
            let Some(StateValue::Map(owners)) = slots.get(1) else {
                anyhow::bail!("expected owner map");
            };
            if expected_epochs.is_empty() {
                ensure!(owners.size() == 0, "initial owner map differs");
            } else {
                let owner = owners.get(&AlignedValue::from([0u8; 32]));
                let Some(StateValue::Map(epochs)) = owner.as_deref() else {
                    anyhow::bail!("expected epoch map");
                };
                ensure!(
                    owners.size() == 1 && epochs.size() == expected_epochs.len(),
                    "unexpected Counter keys"
                );
                for &(key, amount) in expected_epochs {
                    let entry = epochs.get(&AlignedValue::from([key; 32]));
                    let Some(StateValue::Cell(counter)) = entry.as_deref() else {
                        anyhow::bail!("missing epoch Counter");
                    };
                    ensure!(
                        **counter == AlignedValue::from(amount),
                        "nested Counter differs"
                    );
                }
            }
            Ok(())
        };

        refuse(
            "resetCounters",
            1,
            &deployment.contract_state,
            &mut current,
            (
                "a reset below a parent that does not exist",
                "native state prefix rejected",
            ),
        )?;
        let initial = call("readTotal", 1, &mut current).await?;
        ensure!(
            initial.contract_state == deployment.contract_state,
            "standalone read changed state"
        );
        values(&initial, 0u64, &[])?;
        let bumped = call("bump", 1, &mut current).await?;
        values(&bumped, 3u64, &[(1, 1)])?;
        let bumped_twice = call("bump", 1, &mut current).await?;
        values(&bumped_twice, 6u64, &[(1, 2)])?;
        let reduced = call("reduce", 1, &mut current).await?;
        values(&reduced, 4u64, &[(1, 1)])?;
        refuse(
            "readCounters",
            2,
            &reduced.contract_state,
            &mut current,
            (
                "a read of a Counter that does not exist",
                "missing map path key",
            ),
        )?;
        let created = call("resetCounters", 2, &mut current).await?;
        values(&created, 0u64, &[(1, 1), (2, 0)])?;
        let reset = call("resetCounters", 1, &mut current).await?;
        values(&reset, 0u64, &[(1, 0), (2, 0)])?;
        let read = call("readCounters", 1, &mut current).await?;
        ensure!(
            read.contract_state == reset.contract_state,
            "nested read changed state"
        );

        let state: ContractState<Db> = native_decode(&read.contract_state)?;
        let address = ContractAddress(HashOutput(
            hex::decode(target.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid fixture address"))?,
        ));
        let (plan, circuit) = &artifacts["readCounters"];
        let execution = crate::prepare(
            plan,
            &inputs("readCounters", 1),
            &state.data,
            &funded.node.sync()?.state.parameters,
            address,
        )?;
        crate::check(&execution, circuit)?;
        ensure!(
            execution.returns_json()
                == BTreeMap::from([
                    ("epochValue".into(), json!("0")),
                    ("totalValue".into(), json!("0")),
                ]),
            "committed read values differ from the finalized counters"
        );
        let receipts = [initial, bumped, bumped_twice, reduced, created, reset, read];
        println!(
            "{}",
            json!({
                "contractAddress": target.contract_address(),
                "deploymentHeight": deployment.height,
                "calls": receipts.iter().map(|receipt| json!([receipt.height,receipt.transaction_id])).collect::<Vec<_>>(),
                "exactPredictedStateAccepted": true,
                "readsUnchanged": true,
                "refused": refusals.reasons(),
                "resetCreatedAbsentLeaf": true,
                "resetPreservedSibling": true,
                "committedReadValues": execution.returns_json(),
                "bundleManifestSha256": pins,
            })
        );
        Ok(())
    })
}
