fn finalized_contract_logs(
    node: &Node,
    bound: &BoundTransaction,
    receipt: &FinalizedReceipt,
) -> anyhow::Result<Vec<FinalizedContractLog>> {
    use anyhow::{Context, ensure};

    bound.check_receipt(receipt)?;
    let mut cache = node.cache.borrow().clone();
    ensure!(
        cache
            .as_ref()
            .is_some_and(|cache| cache.height < receipt.height),
        "no pre-inclusion replay state is available"
    );
    let address = ContractAddress(HashOutput(
        hex::decode(bound.contract_address())?
            .try_into()
            .map_err(|_| anyhow::anyhow!("invalid bound contract address"))?,
    ));
    let mut replay = PartialReplay {
        transaction: bound.bytes(),
        address,
        partial: false,
        result: None,
        logs: None,
    };
    let snapshot = node.replay_to(&receipt.block_hash, &mut cache, Some(&mut replay))?;
    ensure!(
        snapshot.height == receipt.height && snapshot.finalized_hash == receipt.block_hash,
        "captured block differs from finalized receipt"
    );
    let contract = snapshot
        .state
        .contract
        .get(&address)
        .context("replayed contract state is missing")?;
    let mut state = Vec::new();
    serialize::tagged_serialize(contract, &mut state)
        .map_err(|_| anyhow::anyhow!("cannot encode replayed contract state"))?;
    ensure!(
        state == receipt.contract_state,
        "replayed contract state differs from the checked receipt"
    );
    replay
        .logs
        .context("exact finalized transaction emitted no replay capture")
}

#[test]
#[ignore = "spends the published development wallet on the pinned isolated localnet"]
fn standard_event_helper_finalizes_logs() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        load_circuit,
        proof::WitnessContractTarget,
    };
    use anyhow::{Context, ensure};
    use base_crypto::fab::{Alignment, AlignmentAtom};
    use futures::executor::block_on;
    use onchain_runtime::{ops::LogEventType, state::StateValue};
    use rand::{SeedableRng, rngs::StdRng};
    use serde_json::json;
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::proofs::Zkir;

    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let directory = setting("NOCTIUM_STANDARD_EVENTS_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_STANDARD_EVENTS_MANIFESTS")?)?;
        let mut bundles = Vec::new();
        let mut helper_k = None;
        for entry in ["logSpend", "logCatalog", "logHelperSpend"] {
            let pin = pins
                .get(entry)
                .with_context(|| format!("missing {entry} manifest pin"))?;
            let bundle = artifacts::verify(&Path::new(&directory).join(entry), Some(pin))?;
            let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
            ensure!(
                plan.entrypoint == entry,
                "bundle directory does not match operation"
            );
            if entry == "logHelperSpend" {
                helper_k = Some(load_circuit(bundle.file(Role::Circuit)?)?.k());
            }
            bundles.push(bundle);
        }
        let cache = ProofCache::new(
            setting("NOCTIUM_STANDARD_EVENTS_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let parameters = cache
            .parameters(helper_k.context("missing helper event circuit")?)
            .await?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_STANDARD_EVENTS_NODE")?, &cache).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            br#"{"state":{}}"#,
            ttl,
            &mut rng,
        )?;
        let operation = target.operation("logHelperSpend", &parameters, ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "logHelperSpend").await?;
        let mut current = Some(deployed);
        let nullifier: Vec<u8> = (1..=32).collect();
        let call = |active| {
            BTreeMap::from([
                ("active".into(), json!(active)),
                (
                    "nullifier".into(),
                    json!({"kind":"bytes","values":nullifier}),
                ),
            ])
        };
        let (active_bound, active_receipt) = funded
            .call_with_bound(&operation, &mut current, &parameters, call(true))
            .await?;
        let active_logs = finalized_contract_logs(&funded.node, &active_bound, &active_receipt)?;
        let (inactive_bound, inactive_receipt) = funded
            .call_with_bound(&operation, &mut current, &parameters, call(false))
            .await?;
        let inactive_logs =
            finalized_contract_logs(&funded.node, &inactive_bound, &inactive_receipt)?;

        fn payload(log: &FinalizedContractLog) -> anyhow::Result<&[u8]> {
            let StateValue::Cell(data) = &log.item.data else {
                anyhow::bail!("event payload is not a byte cell")
            };
            let [atom] = data.value.0.as_slice() else {
                anyhow::bail!("expected one event byte payload")
            };
            ensure!(
                data.alignment
                    == Alignment::singleton(AlignmentAtom::Bytes {
                        length: atom.0.len() as u32
                    }),
                "event payload alignment differs from its bytes"
            );
            Ok(&atom.0)
        }
        let expected_address = hex::encode(hex::decode(active_bound.contract_address())?);
        let assert_logs =
            |logs: &[FinalizedContractLog], kinds: &[LogEventType]| -> anyhow::Result<()> {
                ensure!(
                    logs.len() == kinds.len(),
                    "unexpected finalized event count"
                );
                for (log, kind) in logs.iter().zip(kinds) {
                    ensure!(
                        hex::encode(log.address.0.0) == expected_address,
                        "event belongs to another contract"
                    );
                    ensure!(
                        log.entry_point
                            == onchain_runtime::state::EntryPointBuf(b"logHelperSpend".to_vec()),
                        "event belongs to another entrypoint"
                    );
                    ensure!(log.item.version == 1, "unexpected event schema version");
                    ensure!(log.item.event_type == *kind, "finalized event tag differs");
                }
                Ok(())
            };
        assert_logs(
            &active_logs,
            &[
                LogEventType::Paused,
                LogEventType::ShieldedSpend,
                LogEventType::Unpaused,
            ],
        )?;
        assert_logs(
            &inactive_logs,
            &[LogEventType::Paused, LogEventType::Unpaused],
        )?;
        ensure!(
            payload(&active_logs[0])?.is_empty(),
            "Paused payload is not empty"
        );
        ensure!(
            payload(&active_logs[1])? == nullifier.as_slice(),
            "helper payload differs"
        );
        ensure!(
            payload(&active_logs[2])?.is_empty(),
            "Unpaused payload is not empty"
        );
        ensure!(
            payload(&inactive_logs[0])?.is_empty() && payload(&inactive_logs[1])?.is_empty(),
            "inactive branch emitted an unexpected helper payload"
        );

        let receipt_logs = |logs: &[FinalizedContractLog]| -> anyhow::Result<Vec<_>> {
            logs.iter()
                .map(|log| {
                    let bytes = payload(log)?;
                    Ok(json!({
                        "version": log.item.version,
                        "tag": log.item.event_type as u8,
                        "payloadLength": bytes.len(),
                        "payloadSha256": hex::encode(sha2::Sha256::digest(bytes)),
                        "payloadHex": hex::encode(bytes),
                    }))
                })
                .collect()
        };
        println!(
            "{}",
            json!({
                "profile": crate::profile::NAME,
                "contractAddress": active_receipt.contract_address,
                "deployment": {"height": deployment.height, "transactionId": deployment.transaction_id},
                "active": {"height": active_receipt.height, "blockHash": active_receipt.block_hash, "transactionId": active_receipt.transaction_id, "events": receipt_logs(&active_logs)?},
                "inactive": {"height": inactive_receipt.height, "blockHash": inactive_receipt.block_hash, "transactionId": inactive_receipt.transaction_id, "events": receipt_logs(&inactive_logs)?},
                "exactFinalizedEventBytesChecked": true,
            })
        );
        Ok(())
    })
}

#[test]
#[ignore = "spends the published development wallet on the pinned isolated localnet"]
fn standard_event_catalog_finalizes_all_logs() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        load_circuit,
        proof::WitnessContractTarget,
    };
    use anyhow::{Context, ensure};
    use base_crypto::fab::{Alignment, AlignmentAtom};
    use futures::executor::block_on;
    use onchain_runtime::state::StateValue;
    use rand::{SeedableRng, rngs::StdRng};
    use serde_json::json;
    use sha2::{Digest, Sha256};
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::proofs::Zkir;

    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let directory = setting("NOCTIUM_STANDARD_EVENTS_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_STANDARD_EVENTS_MANIFESTS")?)?;
        let mut bundles = Vec::new();
        let mut catalog_k = None;
        let mut catalog_compiler = None;
        let mut catalog_artifacts = None;
        for entry in ["logSpend", "logCatalog", "logHelperSpend"] {
            let pin = pins
                .get(entry)
                .with_context(|| format!("missing {entry} manifest pin"))?;
            let bundle = artifacts::verify(&Path::new(&directory).join(entry), Some(pin))?;
            let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
            ensure!(
                plan.entrypoint == entry,
                "bundle directory does not match operation"
            );
            if entry == "logCatalog" {
                let circuit = load_circuit(bundle.file(Role::Circuit)?)?;
                catalog_k = Some(circuit.k());
                catalog_compiler = Some(bundle.manifest().compiler.clone());
                catalog_artifacts = Some(bundle.manifest().entries.clone());
            }
            bundles.push(bundle);
        }
        let catalog_k = catalog_k.context("missing logCatalog circuit")?;
        let catalog_compiler = catalog_compiler.context("missing logCatalog compiler identity")?;
        let catalog_artifacts = catalog_artifacts.context("missing logCatalog artifacts")?;
        let manifest_pin = pins
            .get("logCatalog")
            .context("missing logCatalog manifest pin")?;
        let cache = ProofCache::new(
            setting("NOCTIUM_STANDARD_EVENTS_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let parameters = cache.parameters(catalog_k).await?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_STANDARD_EVENTS_NODE")?, &cache).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            br#"{"state":{}}"#,
            ttl,
            &mut rng,
        )?;
        let operation = target.operation("logCatalog", &parameters, ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "logCatalog").await?;
        let mut current = Some(deployed);
        let bytes = |length: usize, start: usize| {
            let values: Vec<_> = (0..length)
                .map(|index| ((start + index) % 256) as u8)
                .collect();
            json!({"kind":"bytes","values":values})
        };
        let inputs = BTreeMap::from([
            ("commitment".into(), bytes(32, 1)),
            ("domain".into(), bytes(32, 225)),
            ("ciphertext".into(), bytes(512, 1)),
            ("memo".into(), bytes(256, 2)),
            (
                "value".into(),
                json!(((1u128 << 127) + 0x10203).to_string()),
            ),
        ]);
        let (bound, call_receipt) = funded
            .call_with_bound(&operation, &mut current, &parameters, inputs)
            .await?;
        ensure!(
            deployment.contract_state == call_receipt.contract_state,
            "catalog call changed contract state"
        );
        let logs = finalized_contract_logs(&funded.node, &bound, &call_receipt)?;
        let reference_bytes =
            include_bytes!("../../../../tests/standard-event-catalog-compact.json");
        let compact_source =
            include_bytes!("../../../../tests/compact/StandardEventCatalog.compact");
        let compact_runner = include_bytes!("../../../../tests/compact/standard-event-catalog.mjs");
        let reference: serde_json::Value = serde_json::from_slice(reference_bytes)?;
        let expected = reference["events"]
            .as_array()
            .context("missing Compact event list")?;
        ensure!(
            expected.len() == 11 && logs.len() == expected.len(),
            "catalog log count differs"
        );
        let contract_address = bound.contract_address().to_owned();
        let entrypoint = onchain_runtime::state::EntryPointBuf(b"logCatalog".to_vec());
        let mut observed = Vec::with_capacity(logs.len());
        for (log, expected) in logs.iter().zip(expected) {
            ensure!(
                hex::encode(log.address.0.0) == contract_address,
                "event belongs to another contract"
            );
            ensure!(
                log.entry_point == entrypoint,
                "event belongs to another entrypoint"
            );
            let version = expected["version"]
                .as_u64()
                .context("missing event version")? as u32;
            let tag = expected["tag"].as_u64().context("missing event tag")? as u8;
            let payload_length = expected["payloadLength"]
                .as_u64()
                .context("missing payload length")? as u32;
            let digest = expected["payloadSha256"]
                .as_str()
                .context("missing Compact payload digest")?;
            ensure!(
                log.item.version == version,
                "finalized event version differs from Compact"
            );
            ensure!(
                log.item.event_type as u8 == tag,
                "finalized event tag differs from Compact"
            );
            let StateValue::Cell(data) = &log.item.data else {
                anyhow::bail!("finalized event payload is not a byte cell")
            };
            ensure!(
                data.alignment
                    == Alignment::singleton(AlignmentAtom::Bytes {
                        length: payload_length
                    }),
                "finalized event payload width differs from Compact"
            );
            let [atom] = data.value.0.as_slice() else {
                anyhow::bail!("expected one finalized event byte atom")
            };
            ensure!(
                atom.0.len() <= payload_length as usize,
                "event payload exceeds declared width"
            );
            let mut payload = atom.0.clone();
            payload.resize(payload_length as usize, 0);
            let payload_sha256 = hex::encode(Sha256::digest(&payload));
            ensure!(
                payload_sha256 == digest,
                "finalized event payload digest differs from Compact"
            );
            observed.push(json!({
                "version": version,
                "tag": tag,
                "payloadLength": payload_length,
                "payloadSha256": payload_sha256,
            }));
        }
        let entry_hash = |role: Role, name: Option<&str>| -> anyhow::Result<String> {
            catalog_artifacts
                .iter()
                .find(|entry| entry.role == role && name.is_none_or(|name| entry.name == name))
                .map(|entry| entry.sha256.clone())
                .context("missing bundle manifest entry")
        };
        let receipt_fields = |value: &FinalizedReceipt| {
            json!({
                "blockHash": value.block_hash,
                "height": value.height,
                "finalizedHash": value.finalized_hash,
                "finalizedHeight": value.finalized_height,
                "extrinsicHash": value.extrinsic_hash,
                "extrinsicIndex": value.extrinsic_index,
                "transactionId": value.transaction_id,
            })
        };
        println!(
            "{}",
            json!({
                "schemaVersion": 1,
                "profile": crate::profile::NAME,
                "network": call_receipt.chain,
                "compiler": catalog_compiler,
                "sourceSha256": entry_hash(Role::Source, Some("examples/StandardEvents.lean"))?,
                "compactReference": {
                    "compiler": reference["compiler"],
                    "runtime": reference["runtime"],
                    "sourceSha256": hex::encode(Sha256::digest(compact_source)),
                    "runnerSha256": hex::encode(Sha256::digest(compact_runner)),
                    "payloadReferenceSha256": hex::encode(Sha256::digest(reference_bytes)),
                },
                "artifacts": {
                    "bundleManifestSha256": manifest_pin,
                    "circuitSha256": entry_hash(Role::Circuit, None)?,
                    "impactPlanSha256": entry_hash(Role::Plan, None)?,
                    "profileSha256": entry_hash(Role::Profile, None)?,
                    "proverKeySha256": entry_hash(Role::ProverKey, None)?,
                    "verifierKeySha256": entry_hash(Role::VerifierKey, None)?,
                    "toolchainSha256": entry_hash(Role::Toolchain, None)?,
                    "k": catalog_k,
                },
                "contractAddress": contract_address,
                "deployment": receipt_fields(&deployment),
                "call": receipt_fields(&call_receipt),
                "logs": observed,
                "stateUnchanged": true,
                "allElevenFinalizedLogsMatchPinnedCompact": true,
                "scope": "One fresh deployment and one logCatalog call. The call uses hasCiphertext=true, hasContractAddress=false, hasAmount=true, and the user/contract branches shown by the input fixture. Alternate option and address branch combinations remain unqualified.",
            })
        );
        Ok(())
    })
}

#[test]
#[ignore = "spends the published development wallet on the pinned isolated localnet"]
fn standard_event_flag_branches_finalize_on_localnet() -> anyhow::Result<()> {
    use crate::{
        artifacts::{self, ContractBundleSet, Role},
        load_circuit,
        proof::WitnessContractTarget,
    };
    use anyhow::{Context, ensure};
    use base_crypto::fab::{Alignment, AlignmentAtom};
    use futures::executor::block_on;
    use onchain_runtime::state::StateValue;
    use rand::{SeedableRng, rngs::StdRng};
    use serde_json::{Value as Json, json};
    use sha2::{Digest, Sha256};
    use std::{collections::BTreeMap, env, path::Path};
    use transient_crypto::proofs::Zkir;

    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let directory = setting("NOCTIUM_EVENT_FLAG_BUNDLE")?;
        let pin = setting("NOCTIUM_EVENT_FLAG_MANIFEST")?;
        let bundle = artifacts::verify(Path::new(&directory), Some(&pin))?;
        let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        let entrypoint = "emitFlagBranches";
        ensure!(plan.entrypoint == entrypoint, "wrong standard event plan");
        let k = load_circuit(bundle.file(Role::Circuit)?)?.k();
        let compiler = bundle.manifest().compiler.clone();
        let artifacts = bundle.manifest().entries.clone();
        let reference_bytes =
            include_bytes!("../../../../tests/standard-event-flag-branches-compact.json");
        let reference: Json = serde_json::from_slice(reference_bytes)?;
        let compact_source =
            include_bytes!("../../../../tests/compact/StandardEventFlagBranches.compact");
        let compact_runner =
            include_bytes!("../../../../tests/compact/standard-event-flag-branches.mjs");
        let fixed_inputs: BTreeMap<String, Json> =
            serde_json::from_value(reference["nativeInputs"].clone())?;
        let cases = reference["cases"]
            .as_array()
            .context("missing Compact flag cases")?;
        let cache = ProofCache::new(
            setting("NOCTIUM_EVENT_FLAG_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let parameters = cache.parameters(k).await?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_EVENT_FLAG_NODE")?, &cache).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![bundle])?,
            br#"{"state":{}}"#,
            ttl,
            &mut rng,
        )?;
        let operation = target.operation(entrypoint, &parameters, ttl)?;
        let (deployed, deployment) = funded.deploy(&target, entrypoint).await?;
        let mut current = Some(deployed);
        let receipt_fields = |receipt: &FinalizedReceipt| {
            json!({
                "height": receipt.height, "blockHash": receipt.block_hash,
                "finalizedHeight": receipt.finalized_height, "finalizedHash": receipt.finalized_hash,
                "extrinsicIndex": receipt.extrinsic_index, "extrinsicHash": receipt.extrinsic_hash,
                "transactionId": receipt.transaction_id,
            })
        };
        let mut observed = Vec::new();
        for (present, route) in [(false, false), (false, true), (true, false), (true, true)] {
            let expected = cases
                .iter()
                .find(|case| case["present"] == json!(present) && case["route"] == json!(route))
                .context("missing selected Compact flag case")?;
            let expected_logs = expected["events"]
                .as_array()
                .context("missing Compact events")?;
            let mut inputs = fixed_inputs.clone();
            inputs.insert("present".into(), json!(present));
            inputs.insert("route".into(), json!(route));
            let (bound, receipt) = funded
                .call_with_bound(&operation, &mut current, &parameters, inputs)
                .await?;
            ensure!(
                receipt.contract_state == deployment.contract_state,
                "event call changed contract state"
            );
            let logs = finalized_contract_logs(&funded.node, &bound, &receipt)?;
            ensure!(
                logs.len() == 6 && logs.len() == expected_logs.len(),
                "wrong finalized event count"
            );
            let address = bound.contract_address().to_owned();
            let expected_entrypoint =
                onchain_runtime::state::EntryPointBuf(entrypoint.as_bytes().to_vec());
            for (order, (log, expected)) in logs.iter().zip(expected_logs).enumerate() {
                ensure!(hex::encode(log.address.0.0) == address, "wrong log address");
                ensure!(
                    log.entry_point == expected_entrypoint,
                    "wrong log entrypoint"
                );
                ensure!(
                    expected["order"] == json!(order),
                    "wrong Compact event order"
                );
                ensure!(
                    expected["version"] == json!(log.item.version),
                    "wrong log version"
                );
                ensure!(
                    expected["tag"] == json!(log.item.event_type as u8),
                    "wrong log tag"
                );
                let width = u32::try_from(
                    expected["payloadLength"]
                        .as_u64()
                        .context("missing byte width")?,
                )?;
                let StateValue::Cell(data) = &log.item.data else {
                    anyhow::bail!("expected a byte cell event");
                };
                ensure!(
                    data.alignment == Alignment::singleton(AlignmentAtom::Bytes { length: width }),
                    "wrong event alignment"
                );
                let [atom] = data.value.0.as_slice() else {
                    anyhow::bail!("expected one byte atom");
                };
                let mut padded = atom.0.clone();
                ensure!(
                    padded.len() <= width as usize,
                    "event bytes exceed the alignment"
                );
                padded.resize(width as usize, 0);
                ensure!(
                    expected["payloadSha256"] == json!(hex::encode(Sha256::digest(&padded))),
                    "wrong event digest"
                );
            }
            observed.push(json!({
                "present": present, "route": route, "contractAddress": address,
                "confirmation": receipt_fields(&receipt), "events": expected_logs,
            }));
        }
        println!(
            "{}",
            json!({
                "schemaVersion": 1, "profile": crate::profile::NAME,
                "network": deployment.chain, "entrypoint": entrypoint, "k": k,
                "compiler": compiler, "artifactEntries": artifacts, "bundleManifestSha256": pin,
                "compactReference": {
                    "compiler": reference["compiler"], "runtime": reference["runtime"],
                    "source": "tests/compact/StandardEventFlagBranches.compact",
                    "sourceSha256": hex::encode(Sha256::digest(compact_source)),
                    "runnerSha256": hex::encode(Sha256::digest(compact_runner)),
                    "referenceSha256": hex::encode(Sha256::digest(reference_bytes)),
                },
                "deployment": receipt_fields(&deployment), "calls": observed, "stateUnchanged": true,
            })
        );
        Ok(())
    })
}
