#[test]
#[ignore = "requires authenticated NativeCellReset bundles and the funded development node"]
fn cell_resets_finalize_canonical_defaults_on_ledger() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        load_circuit,
        proof::WitnessContractTarget,
    };
    use anyhow::{Context, ensure};
    use futures::executor::block_on;
    use onchain_runtime::state::ContractState;
    use rand::{SeedableRng, rngs::StdRng};
    use sha2::Digest;
    use std::{env, path::Path};
    use transient_crypto::proofs::Zkir;

    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let directory = setting("NOCTIUM_CELL_RESET_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_CELL_RESET_MANIFESTS")?)?;
        let bundle = |entry: &str| {
            let pin = pins.get(entry).context("missing operation manifest pin")?;
            Ok::<_, anyhow::Error>(artifacts::verify(
                &Path::new(&directory).join(entry),
                Some(pin),
            )?)
        };
        let seed_bundle = bundle("seed")?;
        let clear_bundle = bundle("clear")?;
        let seed_k = load_circuit(seed_bundle.file(Role::Circuit)?)?.k();
        let clear_k = load_circuit(clear_bundle.file(Role::Circuit)?)?.k();
        let clear_plan: crate::Plan = serde_json::from_slice(clear_bundle.file(Role::Plan)?)?;
        let values = |amount: &str, nonce: &str, active: bool, memo: [u8; 4]| {
            BTreeMap::from([
                ("amount".into(), json!(amount)),
                ("nonce".into(), json!(nonce)),
                ("active".into(), json!(active)),
                ("memo".into(), json!({"kind":"bytes","values":memo})),
            ])
        };
        let expected_seeded =
            crate::create_state(&clear_plan, &values("42", "17", true, *b"seed"))?;
        let expected_cleared = crate::create_state(&clear_plan, &values("0", "0", false, [0; 4]))?;
        let cache = ProofCache::new(
            setting("NOCTIUM_CELL_RESET_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_CELL_RESET_NODE")?, &cache).await?;
        let seed_parameters = cache.parameters(seed_k).await?;
        let clear_parameters = cache.parameters(clear_k).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![seed_bundle, clear_bundle])?,
            br#"{"state":{}}"#,
            ttl,
            &mut rng,
        )?;
        let (deployed, deployment) = funded.deploy(&target, "clear").await?;
        let mut current = Some(deployed);
        let seed = target.operation("seed", &seed_parameters, ttl)?;
        let clear = target.operation("clear", &clear_parameters, ttl)?;
        let seeded = funded
            .call(&seed, &mut current, &seed_parameters, BTreeMap::new())
            .await?;
        let seeded_state: ContractState<Db> = native_decode(&seeded.contract_state)?;
        ensure!(
            seeded_state.data.get_ref() == expected_seeded.get_ref(),
            "finalized seed does not match the fixture's typed cells"
        );
        let inactive = funded
            .call(
                &clear,
                &mut current,
                &clear_parameters,
                BTreeMap::from([("enabled".into(), json!(false))]),
            )
            .await?;
        ensure!(
            inactive.contract_state == seeded.contract_state,
            "inactive clear changed finalized state"
        );
        let cleared = funded
            .call(
                &clear,
                &mut current,
                &clear_parameters,
                BTreeMap::from([("enabled".into(), json!(true))]),
            )
            .await?;

        let cleared_state: ContractState<Db> = native_decode(&cleared.contract_state)?;
        ensure!(
            cleared_state.data.get_ref() == expected_cleared.get_ref(),
            "finalized clear does not match the fixture's typed defaults"
        );

        println!(
            "{}",
            json!({
                "contractAddress": target.contract_address(),
                "deploymentHeight": deployment.height,
                "receipts": [
                    json!({"stage":"deployment","height":deployment.height,"transactionId":deployment.transaction_id}),
                    json!({"stage":"seed","height":seeded.height,"transactionId":seeded.transaction_id}),
                    json!({"stage":"inactiveClear","height":inactive.height,"transactionId":inactive.transaction_id}),
                    json!({"stage":"activeClear","height":cleared.height,"transactionId":cleared.transaction_id}),
                ],
                "inactiveClearPreservedExactState": true,
                "seedCellsMatchedFixture": true,
                "resetCellsMatchedCanonicalFabDefaults": true,
                "finalState": {
                    "contractStateSha256": hex::encode(sha2::Sha256::digest(&cleared.contract_state)),
                    "finalizedHash": cleared.finalized_hash,
                    "amount": "0",
                    "nonce": "0",
                    "active": false,
                    "memo": [0, 0, 0, 0],
                },
                "bundleManifestSha256": pins,
                "k": {"seed":seed_k,"clear":clear_k},
            })
        );
        Ok(())
    })
}

#[test]
#[ignore = "requires authenticated OpaqueCells bundles and a funded development node"]
fn opaque_root_cells_finalize_typed_store_and_reads() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        assembly::NativeIntent,
        load_circuit,
        proof::{LocalProver, WitnessContractTarget},
    };
    use anyhow::{Context, ensure};
    use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value, ValueAtom};
    use ledger::structure::{ContractAction, ProofPreimageVersioned};
    use onchain_runtime::state::ContractState;
    use rand::{SeedableRng, rngs::StdRng};
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::{fab::AlignedValueExt, proofs::Zkir};

    futures::executor::block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let root = setting("NOCTIUM_OPAQUE_CELLS_FUNDED_BUNDLES")?;
        let directory = Path::new(&root);
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_OPAQUE_CELLS_FUNDED_MANIFESTS")?)?;
        let mut bundles = Vec::new();
        let mut plans = BTreeMap::new();
        let mut degrees = BTreeMap::new();
        for entry in ["store", "readText", "readBytes"] {
            let pin = pins.get(entry).context("missing entrypoint manifest pin")?;
            let bundle = artifacts::verify(&directory.join(format!("{entry}-bundle")), Some(pin))?;
            let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
            ensure!(
                plan.entrypoint == entry,
                "unexpected opaque Cell bundle plan"
            );
            degrees.insert(entry, load_circuit(bundle.file(Role::Circuit)?)?.k());
            plans.insert(entry, plan);
            bundles.push(bundle);
        }

        let cache = ProofCache::new(
            setting("NOCTIUM_OPAQUE_CELLS_FUNDED_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_OPAQUE_CELLS_FUNDED_NODE")?, &cache)
                .await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let text = "é\0λ";
        let bytes = [0u8, 1, 255];
        let payloads = BTreeMap::from([
            ("text".into(), json!({"kind":"opaqueString", "value":text})),
            (
                "bytes".into(),
                json!({"kind":"opaqueBytes", "values":bytes}),
            ),
        ]);
        let defaults = BTreeMap::from([
            ("text".into(), json!({"kind":"opaqueString", "value":""})),
            ("bytes".into(), json!({"kind":"opaqueBytes", "values":[]})),
        ]);
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            br#"{"state":{}}"#,
            ttl,
            &mut rng,
        )?;
        let (state, deployment) = funded.deploy(&target, "store").await?;
        let deployed: ContractState<Db> = native_decode(&deployment.contract_state)?;
        ensure!(
            deployed.data.get_ref() == crate::create_state(&plans["store"], &defaults)?.get_ref(),
            "deployed opaque Cells differ from canonical empty values"
        );

        let store_parameters = cache.parameters(degrees["store"]).await?;
        let store = target.operation("store", &store_parameters, ttl)?;
        let mut current = Some(state);
        let stored = funded
            .call(
                &store,
                &mut current,
                &store_parameters,
                BTreeMap::from([
                    ("nextText".into(), payloads["text"].clone()),
                    ("nextBytes".into(), payloads["bytes"].clone()),
                ]),
            )
            .await?;
        let stored_state: ContractState<Db> = native_decode(&stored.contract_state)?;
        ensure!(
            stored_state.data.get_ref()
                == crate::create_state(&plans["store"], &payloads)?.get_ref(),
            "finalized opaque Cells differ from exact stored values"
        );

        // The suffix-01-v1 codec stores nonempty opaque bytes with a final 1.
        let stored_bytes = [0u8, 1, 255, 1];
        let mut read_receipts = BTreeMap::new();
        for (entry, name, slot, raw) in [
            ("readText", "textValue", "text", text.as_bytes()),
            ("readBytes", "bytesValue", "bytes", stored_bytes.as_slice()),
        ] {
            let parameters = cache.parameters(degrees[entry]).await?;
            let operation = target.operation(entry, &parameters, ttl)?;
            let prepared = operation.prepare_call(
                &mut current,
                &parameters,
                BTreeMap::new(),
                &funded.node.sync()?.state.parameters,
                &mut rng,
            )?;
            let native: NativeIntent = native_decode(&prepared.private_intent_bytes()?)?;
            let Some(ContractAction::Call(call)) = native.actions.get(0) else {
                anyhow::bail!("missing opaque read call");
            };
            let ProofPreimageVersioned::V2(preimage) = &call.proof else {
                anyhow::bail!("unexpected opaque read proof version");
            };
            let aligned = AlignedValue::new(
                Value(vec![ValueAtom::from(raw)]),
                Alignment::singleton(AlignmentAtom::Compress),
            )
            .context("expected canonical Compress atom")?;
            let mut projection = Vec::new();
            aligned.value_only_field_repr(&mut projection);
            ensure!(
                projection.len() == 1 && preimage.public_transcript_outputs == projection,
                "{entry} proof did not bind exactly the expected Compress field ({} output fields)",
                preimage.public_transcript_outputs.len()
            );
            let live = funded.node.sync()?;
            let execution = crate::prepare(
                &plans[entry],
                &BTreeMap::new(),
                &stored_state.data,
                &live.state.parameters,
                call.address,
            )?;
            ensure!(
                execution.returns_json().get(name) == Some(&payloads[slot]),
                "opaque read return differs from the typed payload"
            );
            let proved = prepared
                .prove(
                    &LocalProver::new(StdRng::from_entropy()),
                    &parameters,
                    1_048_576,
                    futures::future::pending(),
                )
                .await?;
            let (bound, receipt) = funded.finalize(&proved).await?;
            ensure!(
                receipt.contract_state == stored.contract_state,
                "opaque read changed finalized state"
            );
            current = Some(
                proved
                    .contract_binding()
                    .context("missing opaque read binding")?
                    .admit_committed_state(
                        &receipt.contract_state,
                        bound.expected_state(),
                        &receipt.finalized_hash,
                        false,
                    )?,
            );
            read_receipts.insert(
                entry,
                json!({
                    "height": receipt.height, "finalizedHash": receipt.finalized_hash,
                    "transactionId": receipt.transaction_id, "returned": payloads[slot],
                }),
            );
        }
        println!(
            "{}",
            json!({
                "contractAddress": target.contract_address(),
                "deployment": {
                    "height": deployment.height, "finalizedHash": deployment.finalized_hash,
                    "transactionId": deployment.transaction_id,
                },
                "store": {
                    "height": stored.height, "finalizedHash": stored.finalized_hash,
                    "transactionId": stored.transaction_id,
                },
                "reads": read_receipts,
                "readStateBytesUnchanged": true,
                "bundleManifestSha256": pins,
                "k": degrees,
            })
        );
        Ok(())
    })
}

#[test]
#[ignore = "requires authenticated OpaqueCellReset bundles and a funded development node"]
fn guarded_opaque_cell_resets_finalize_on_development_ledger() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        assembly::NativeIntent,
        load_circuit,
        proof::{LocalProver, WitnessContractTarget},
    };
    use anyhow::{Context, ensure};
    use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value, ValueAtom};
    use ledger::structure::{ContractAction, ProofPreimageVersioned};
    use onchain_runtime::state::ContractState;
    use rand::{SeedableRng, rngs::StdRng};
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::{curve::Fr, fab::AlignedValueExt, proofs::Zkir};

    futures::executor::block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let root = setting("NOCTIUM_OPAQUE_RESET_FUNDED_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_OPAQUE_RESET_FUNDED_MANIFESTS")?)?;
        let mut bundles = Vec::new();
        let mut degrees = BTreeMap::new();
        for entry in ["seed", "clear"] {
            let pin = pins
                .get(entry)
                .context("missing opaque reset manifest pin")?;
            let directory = Path::new(&root).join(format!("{entry}-bundle"));
            let bundle = artifacts::verify(&directory, Some(pin))?;
            let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
            ensure!(
                plan.entrypoint == entry,
                "unexpected opaque reset bundle plan"
            );
            degrees.insert(entry, load_circuit(bundle.file(Role::Circuit)?)?.k());
            bundles.push(bundle);
        }
        let seed_plan: crate::Plan = serde_json::from_slice(bundles[0].file(Role::Plan)?)?;
        let cache = ProofCache::new(
            setting("NOCTIUM_OPAQUE_RESET_FUNDED_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_OPAQUE_RESET_FUNDED_NODE")?, &cache)
                .await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let empty_values = BTreeMap::from([
            ("text".into(), json!({"kind":"opaqueString","value":""})),
            ("bytes".into(), json!({"kind":"opaqueBytes","values":[]})),
        ]);
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            br#"{"state":{}}"#,
            ttl,
            &mut rng,
        )?;
        let (state, deployment) = funded.deploy(&target, "seed").await?;
        let deployed: ContractState<Db> = native_decode(&deployment.contract_state)?;
        ensure!(
            deployed.data.get_ref() == crate::create_state(&seed_plan, &empty_values)?.get_ref(),
            "deployment did not store canonical empty opaque Cells"
        );

        let text = "é\0λ";
        let bytes = [0u8, 1, 255];
        let text_value = json!({"kind":"opaqueString","value":text});
        let bytes_value = json!({"kind":"opaqueBytes","values":bytes});
        let seed_parameters = cache.parameters(degrees["seed"]).await?;
        let seed = target.operation("seed", &seed_parameters, ttl)?;
        let mut current = Some(state);
        let stored = funded
            .call(
                &seed,
                &mut current,
                &seed_parameters,
                BTreeMap::from([
                    ("nextText".into(), text_value.clone()),
                    ("nextBytes".into(), bytes_value.clone()),
                ]),
            )
            .await?;
        let stored_state: ContractState<Db> = native_decode(&stored.contract_state)?;
        let expected_storage = crate::create_state(
            &seed_plan,
            &BTreeMap::from([("text".into(), text_value), ("bytes".into(), bytes_value)]),
        )?;
        ensure!(
            stored_state.data.get_ref() == expected_storage.get_ref(),
            "seed mismatch"
        );

        let receipt_details = |receipt: &FinalizedReceipt| {
            json!({
                "height": receipt.height, "finalizedHash": receipt.finalized_hash,
                "transactionId": receipt.transaction_id,
            })
        };
        let clear_parameters = cache.parameters(degrees["clear"]).await?;
        let clear = target.operation("clear", &clear_parameters, ttl)?;
        // The suffix-01-v1 codec stores nonempty opaque bytes with a final 1.
        let stored_bytes = [0u8, 1, 255, 1];
        let mut resets = BTreeMap::new();
        for (name, enabled, expected, raw) in [
            (
                "inactive",
                false,
                &stored,
                [text.as_bytes(), stored_bytes.as_slice()],
            ),
            (
                "active",
                true,
                &deployment,
                [b"".as_slice(), b"".as_slice()],
            ),
        ] {
            let prepared = clear.prepare_call(
                &mut current,
                &clear_parameters,
                BTreeMap::from([("enabled".into(), json!(enabled))]),
                &funded.node.sync()?.state.parameters,
                &mut rng,
            )?;
            let native: NativeIntent = native_decode(&prepared.private_intent_bytes()?)?;
            let Some(ContractAction::Call(call)) = native.actions.get(0) else {
                anyhow::bail!("missing opaque reset call");
            };
            let ProofPreimageVersioned::V2(preimage) = &call.proof else {
                anyhow::bail!("unexpected opaque reset proof version");
            };
            let mut projection = vec![Fr::from(u64::from(enabled))];
            for value in raw {
                AlignedValue::new(
                    Value(vec![ValueAtom::from(value)]),
                    Alignment::singleton(AlignmentAtom::Compress),
                )
                .context("expected canonical Compress atom")?
                .value_only_field_repr(&mut projection);
            }
            ensure!(
                preimage.public_transcript_outputs == projection,
                "{name} reset proof did not bind both expected opaque returns"
            );
            let proved = prepared
                .prove(
                    &LocalProver::new(StdRng::from_entropy()),
                    &clear_parameters,
                    1_048_576,
                    futures::future::pending(),
                )
                .await?;
            let (bound, receipt) = funded.finalize(&proved).await?;
            ensure!(
                receipt.contract_state == expected.contract_state,
                "{name} reset state changed unexpectedly"
            );
            current = Some(
                proved
                    .contract_binding()
                    .context("missing opaque reset binding")?
                    .admit_committed_state(
                        &receipt.contract_state,
                        bound.expected_state(),
                        &receipt.finalized_hash,
                        false,
                    )?,
            );
            resets.insert(name, receipt_details(&receipt));
        }
        println!(
            "{}",
            json!({
                "contractAddress": target.contract_address(),
                "bundleManifestSha256": pins,
                "k": degrees,
                "deployment": receipt_details(&deployment),
                "seed": receipt_details(&stored),
                "resets": resets,
                "inactivePreservedExactSeededState": true,
                "activeRestoredExactEmptyState": true,
                "bothReturnsBoundPerGuard": true,
            })
        );
        Ok(())
    })
}
