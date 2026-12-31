fn prepared_runtime(attempt: &str, address: &str, entrypoint: &str) -> crate::host::Runtime {
    let context = serde_json::from_value(json!({"protocolVersion":1,"namespace":"qualification","baseRevision":"r0","attemptId":attempt,"capabilities":[{"id":"store","namespace":"qualification","keyPrefix":"claims/","operations":[crate::host::STAGE,crate::host::CAS]}],"operations":[],"providers":[],"commitCapability":"store"})).unwrap();
    let mut runtime = crate::host::Runtime::new(
        context,
        &std::collections::BTreeMap::new(),
        address.into(),
        entrypoint.into(),
    )
    .unwrap();
    runtime
        .stage(crate::host::Stage {
            abi_version: 1,
            operation: crate::host::STAGE.into(),
            capability: "store".into(),
            key: "claims/used".into(),
            ty: "Bool".into(),
            value: json!(true),
        })
        .unwrap();
    runtime.execution_finished(true).unwrap();
    runtime
}
struct LostAcknowledgement<'a>(&'a Node);
impl crate::client::ChainAdapter for LostAcknowledgement<'_> {
    async fn snapshot(&self) -> std::result::Result<Snapshot, crate::client::HostFailure> {
        self.0.snapshot().await
    }
    async fn submit(
        &self,
        transaction: &crate::client::BoundTransaction,
    ) -> std::result::Result<crate::client::Submission, crate::client::HostFailure> {
        assert_eq!(
            self.0.submit(transaction).await?,
            crate::client::Submission::Broadcast
        );
        Ok(crate::client::Submission::Uncertain)
    }
    async fn observe(
        &self,
        transaction: &crate::client::BoundTransaction,
    ) -> std::result::Result<crate::client::Observation, crate::client::HostFailure> {
        self.0.observe(transaction).await
    }
}
#[test]
#[ignore = "deploys and calls on the explicitly authorized isolated local development chain"]
fn real_rust_only_funded_deploy_and_call() {
    use crate::{
        artifacts,
        client::{
            ChainAdapter, ContractEvent, Error as ClientError, Submission, SubmissionAttempt,
        },
        proof::{LocalProver, PreparedProof},
    };
    use futures::{executor::block_on, future::pending};
    use rand::{SeedableRng, rngs::OsRng};
    block_on(async {
        let policy = NetworkPolicy {
            network_id: "undeployed".into(),
            genesis: "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf".into(),
            spec_version: 3000000,
            transaction_version: 4,
            profile: crate::profile::NAME.into(),
            max_dust: 10u128.pow(22),
        };
        let mut node = Node::connect(
            "http://127.0.0.1:29944",
            policy.clone(),
            Duration::from_secs(30),
            64 * 1024 * 1024,
            10_000,
        )
        .unwrap();
        let mut seed = [0u8; 32];
        seed[31] = 1;
        node.attach_dust_seed(&seed).unwrap();
        let snapshot = node.sync().unwrap();
        node.metadata.fingerprint[0] ^= 1;
        assert_eq!(node.sync().err(), Some(Error::Metadata));
        node.metadata.fingerprint[0] ^= 1;
        let code = node.runtime_code.clone();
        node.runtime_code = "0".repeat(64);
        assert_eq!(node.sync().err(), Some(Error::Metadata));
        node.runtime_code = code;
        let cache = ProofCache::new(
            std::env::var_os("NOCTIUM_TEST_PARAMETER_CACHE")
                .unwrap()
                .into(),
            reqwest::Url::parse("https://srs.midnight.network/").unwrap(),
        )
        .unwrap();
        let material = cache.dust().await.unwrap();
        let dust_srs = cache.parameters(material.k()).await.unwrap();
        let bundle = artifacts::verify(
            std::path::Path::new(&std::env::var("NOCTIUM_TEST_BUNDLE").unwrap()),
            Some(&std::env::var("NOCTIUM_TEST_MANIFEST_SHA256").unwrap()),
        )
        .unwrap();
        let config = zeroize::Zeroizing::new(
            std::fs::read(std::env::var("NOCTIUM_TEST_PRIVATE_CONFIG").unwrap()).unwrap(),
        );
        bundle
            .check_keys(&crate::circuit_keys::local_parameters().unwrap())
            .unwrap();
        let prepared = PreparedProof::from_config(
            &bundle,
            &config,
            &snapshot.state.parameters,
            snapshot.block.tblock.to_secs() + 1800,
            &mut OsRng,
        )
        .unwrap();
        let private = crate::parse_private_config(&config).unwrap();
        let plan: crate::Plan =
            serde_json::from_slice(bundle.file(artifacts::Role::Plan).unwrap()).unwrap();
        let entrypoint = plan.entrypoint.clone();
        let has_inputs = !private.inputs.is_empty();
        assert_eq!(private.negative_cases.len(), if has_inputs { 5 } else { 0 });
        let mut negative_claims = Vec::new();
        for case in &private.negative_cases {
            let mut modified: Json = serde_json::from_slice(&config).unwrap();
            modified["inputs"] = serde_json::to_value(&case.inputs).unwrap();
            let encoded = zeroize::Zeroizing::new(serde_json::to_vec(&modified).unwrap());
            assert!(matches!(
                PreparedProof::from_config(
                    &bundle,
                    &encoded,
                    &snapshot.state.parameters,
                    snapshot.block.tblock.to_secs() + 1800,
                    &mut OsRng
                ),
                Err(crate::proof::Error::InvalidPrivateInput)
            ));
            negative_claims.push(case.name.clone());
        }
        let mut wrong_genesis = policy.clone();
        wrong_genesis.genesis = "0".repeat(64);
        assert_eq!(
            Node::connect(
                "http://127.0.0.1:29944",
                wrong_genesis,
                Duration::from_secs(30),
                64 * 1024 * 1024,
                10_000
            )
            .err(),
            Some(Error::Network)
        );
        let mut wrong_profile = policy.clone();
        wrong_profile.profile = "unsupported-profile".into();
        assert_eq!(
            Node::connect(
                "http://127.0.0.1:29944",
                wrong_profile,
                Duration::from_secs(30),
                64 * 1024 * 1024,
                10_000
            )
            .err(),
            Some(Error::Policy)
        );
        let call_srs = cache.parameters(prepared.k()).await.unwrap();
        let call = prepared
            .prove(
                &LocalProver::new(rand::rngs::StdRng::from_entropy()),
                &call_srs,
                1_048_576,
                pending(),
            )
            .await
            .unwrap();
        let provider = zswap::prove::zkir_v4::ZkirV4ProvingProvider {
            rng: rand::rngs::StdRng::from_entropy(),
            resolver: &material,
            params: &dust_srs,
        };
        let (_, deploy) = prepared
            .deployment_intent()
            .unwrap()
            .prove(
                crate::funding::CONTRACT_SEGMENT,
                provider,
                &snapshot.state.parameters.cost_model.runtime_cost_model,
            )
            .await
            .unwrap();
        let journal_dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TEST_BUNDLE").unwrap())
            .with_file_name(format!("journal-{}", snapshot.height));
        let mut evidence = Vec::new();
        let mut accepted = Vec::new();
        let mut refusals = BTreeMap::new();
        let new_funding = || {
            DevelopmentFunding::new(
                &node,
                &material,
                &dust_srs,
                crate::funding::FeePolicy {
                    max_dust: policy.max_dust,
                    margin_blocks: 3,
                    max_spends: 8,
                },
                rand::rngs::StdRng::from_entropy(),
            )
        };
        for (kind, intent) in [
            (ContractEvent::Deploy, &deploy),
            (ContractEvent::Call, call.native()),
        ] {
            let funding = new_funding();
            let mut mismatched = node.sync().unwrap();
            mismatched.height += 1;
            assert!(matches!(
                crate::client::FundingAdapter::fund(&funding, intent, &mismatched, &policy).await,
                Err(crate::client::HostFailure)
            ));
            assert!(funding.rng.borrow().is_some());
            let signing = ExplicitSeal::new(
                |_: &crate::funding::UnsealedTransaction, p: &NetworkPolicy| {
                    p.genesis == "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf"
                        && p.max_dust <= 10u128.pow(22)
                },
                rand::rngs::StdRng::from_entropy(),
            );
            let bound = match kind {
                ContractEvent::Call => crate::client::TransactionSource::Call(&call),
                _ => crate::client::TransactionSource::Action(intent),
            }
            .bind(policy.clone(), &node, &funding, &signing)
            .await
            .unwrap();
            assert_eq!(bound.event(), kind);
            if kind == ContractEvent::Call {
                refusals = node_refusals::of_changed_transactions(&node, &bound);
                if let Some(nullifier) = private.inputs.get("suppliedNullifier") {
                    let nullifier = nullifier.as_str().unwrap();
                    let funding = new_funding();
                    let refusal =
                        node_refusals::of_another_nullifier(&node, &funding, intent, nullifier)
                            .await;
                    refusals.insert("anotherNullifier", refusal);
                }
            }
            let attempt_id = hex::encode(sha2::Sha256::digest(format!(
                "{}:{}",
                bound.transaction_id(),
                snapshot.height
            )));
            let address = bound.contract_address().to_owned();
            let expected_bytes = bound.bytes().to_vec();
            let store =
                journal::DirectoryJournal::new(&journal_dir, Duration::from_secs(2)).unwrap();
            let mut runtime = prepared_runtime(&attempt_id, &address, &entrypoint);
            let mut attempt = SubmissionAttempt::new(bound, &attempt_id, &mut runtime).unwrap();
            assert_eq!(
                attempt
                    .submit_once(&mut runtime, &LostAcknowledgement(&node), &store)
                    .await
                    .unwrap(),
                Submission::Uncertain
            );
            assert_eq!(
                attempt.cancel(&mut runtime, &store).await,
                Err(ClientError::CancellationAfterBroadcast)
            );
            assert_eq!(
                attempt.deadline(&mut runtime, &store).await,
                Err(ClientError::Deadline)
            );
            drop((attempt, runtime, store));
            let store =
                journal::DirectoryJournal::new(&journal_dir, Duration::from_secs(2)).unwrap();
            let mut attempt = SubmissionAttempt::recover(&store, &attempt_id)
                .await
                .unwrap();
            assert_eq!(attempt.transaction().bytes(), expected_bytes);
            let mut runtime = prepared_runtime(&attempt_id, &address, &entrypoint);
            attempt.restore_runtime(&mut runtime).unwrap();
            // Retransmit only the durable sealed transaction after an unknown outcome.
            assert_eq!(
                attempt
                    .submit_once(&mut runtime, &node, &store)
                    .await
                    .unwrap(),
                Submission::Broadcast
            );
            let deadline = std::time::Instant::now() + Duration::from_secs(90);
            loop {
                if let Some(receipt) = attempt
                    .observe_once(&mut runtime, &node, &store)
                    .await
                    .unwrap()
                {
                    let crate::client::ObservedReceipt::Full(receipt) = receipt else {
                        panic!("expected a fully applied transaction");
                    };
                    let transaction = attempt.transaction();
                    for mutation in [
                        "genesis",
                        "profile",
                        "transaction",
                        "intent",
                        "address",
                        "state",
                        "finality",
                    ] {
                        let mut wrong = receipt.clone();
                        match mutation {
                            "genesis" => wrong.chain.genesis = "0".repeat(64),
                            "profile" => wrong.chain.profile = "wrong-profile".into(),
                            "transaction" => wrong.transaction_id = "0".repeat(64),
                            "intent" => wrong.intent_id = "0".repeat(64),
                            "address" => wrong.contract_address = "0".repeat(64),
                            "state" => wrong.contract_state.push(0),
                            "finality" => wrong.finalized_height = wrong.height - 1,
                            _ => unreachable!(),
                        }
                        let expected = match mutation {
                            "genesis" | "profile" => ClientError::Network,
                            "finality" => ClientError::StaleReceipt,
                            _ => ClientError::Receipt,
                        };
                        assert_eq!(
                            transaction.check_receipt(&wrong),
                            Err(expected),
                            "{mutation}"
                        );
                    }
                    let state_digest = hex::encode(sha2::Sha256::digest(&receipt.contract_state));
                    evidence.push(json!({"event":format!("{kind:?}"),"height":receipt.height,"blockHash":receipt.block_hash,"transactionId":transaction.transaction_id(),"intentId":transaction.intent_id(),"contractAddress":transaction.contract_address(),"contractStateBytes":receipt.contract_state.len(),"contractStateSha256":state_digest,"extrinsicHash":receipt.extrinsic_hash,"extrinsicIndex":receipt.extrinsic_index}));
                    eprintln!(
                        "native Rust {:?} finalized at height {}, transaction {}, contract {}, exact state SHA256 {}",
                        kind,
                        receipt.height,
                        transaction.transaction_id(),
                        transaction.contract_address(),
                        state_digest
                    );
                    break;
                }
                assert!(std::time::Instant::now() < deadline);
                std::thread::sleep(Duration::from_millis(500));
            }
            accepted.push((attempt, runtime));
        }
        let store = journal::DirectoryJournal::new(&journal_dir, Duration::from_secs(2)).unwrap();
        let (mut deployment, mut runtime) = accepted.remove(0);
        let deployment_id = deployment.record().identity().attempt_id.clone();
        let receipt = deployment
            .commit_private(&mut runtime, &store, 7)
            .await
            .unwrap();
        assert!(receipt.committed);
        assert_eq!(store.revision("qualification").unwrap(), "r1");
        assert_eq!(
            store
                .private_value("qualification", "claims/used")
                .unwrap()
                .unwrap()["value"],
            true
        );
        assert!(
            deployment
                .commit_private(&mut runtime, &store, 7)
                .await
                .unwrap()
                .committed
        );
        let (mut claim, mut runtime) = accepted.remove(0);
        let claim_receipt = claim.commit_private(&mut runtime, &store, 8).await.unwrap();
        assert!(!claim_receipt.committed);
        assert_eq!(claim_receipt.revision, "r1");
        assert_eq!(store.revision("qualification").unwrap(), "r1");
        drop(deployment);
        let mut recovered = SubmissionAttempt::recover(&store, &deployment_id)
            .await
            .unwrap();
        let mut runtime = prepared_runtime(
            &deployment_id,
            recovered.transaction().contract_address(),
            &entrypoint,
        );
        recovered.restore_runtime(&mut runtime).unwrap();
        assert_eq!(
            recovered
                .commit_private(&mut runtime, &store, 9)
                .await
                .err(),
            Some(ClientError::Receipt)
        );
        recovered
            .observe_once(&mut runtime, &node, &store)
            .await
            .unwrap()
            .unwrap();
        assert!(
            recovered
                .commit_private(&mut runtime, &store, 9)
                .await
                .unwrap()
                .committed
        );
        assert_eq!(store.revision("qualification").unwrap(), "r1");
        // The exact accepted transaction stays an idempotent client retry. A raw
        // duplicate submission is refused by the native pool and never rebuilt.
        assert_eq!(
            node.submit(&claim.transaction()).await.unwrap(),
            Submission::Broadcast
        );
        let replay = node_refusals::submit_bytes(&node, claim.transaction().bytes());
        assert!(
            replay.get("result").is_none() && node_refusals::replay_refused(&replay["error"]),
            "{replay}"
        );
        refusals.insert("sameTransaction", replay["error"].clone());
        if has_inputs {
            let funding = new_funding();
            let refusal = node_refusals::of_a_second_claim(&node, &funding, call.native()).await;
            refusals.insert("secondClaim", refusal);
        }
        let state: onchain_runtime::state::ContractState<Db> =
            native_decode(claim.transaction().expected_state()).unwrap();
        let address = coin_structure::contract::ContractAddress(HashOutput(
            hex::decode(claim.transaction().contract_address())
                .unwrap()
                .try_into()
                .unwrap(),
        ));
        let replay = crate::prepare(
            &plan,
            &private.inputs,
            &state.data,
            &node.sync().unwrap().state.parameters,
            address,
        );
        if has_inputs {
            refused(
                replay,
                "native state transcript rejected (spent nullifier or state mismatch)",
            );
        } else {
            replay.expect("a call without inputs replays");
        }
        if let Ok(path) = std::env::var("NOCTIUM_TEST_EVIDENCE") {
            let final_snapshot = node.sync().unwrap();
            let mut final_state = Vec::new();
            serialize::tagged_serialize(&final_snapshot.state, &mut final_state).unwrap();
            let value = json!({"runtimeCodeHash":node.runtime_code,"metadataVersion":16,"metadataSha256":hex::encode(&node.metadata.fingerprint),"contractParametersSha256":call_srs.sha256(),"dustParametersSha256":dust_srs.sha256(),"finalReplayHeight":final_snapshot.height,"finalReplayBlockHash":final_snapshot.finalized_hash,"nativeLedgerStateTaggedSha256":hex::encode(sha2::Sha256::digest(&final_state)),"nativeStoredLedgerRootMatchedRuntime":true,"schemaVersion":1,"scope":"native deploy and call, lost acknowledgement, durable restart, byte-identical retry, postbroadcast cancellation/deadline, exact finalized state, committed private CAS and accepted-chain private CAS conflict","profile":crate::profile::NAME,"manifestSha256":std::env::var("NOCTIUM_TEST_MANIFEST_SHA256").unwrap(),"genesis":policy.genesis,"specVersion":policy.spec_version,"transactionVersion":policy.transaction_version,"journalDirectory":journal_dir,"negativeClaims":negative_claims,"nodeRefusals":refusals,"wrongGenesisRefused":true,"wrongProfileRefused":true,"rawReplayRefused":true,"sameCallRefusedAfterwards":has_inputs,"wrongReceiptFieldsRefused":true,"metadataMismatchRefused":true,"runtimeCodeMismatchRefused":true,"fundingCacheMismatchRefusedBeforeEntropyUse":true,"records":evidence});
            std::fs::write(path, serde_json::to_vec_pretty(&value).unwrap()).unwrap();
        }
    });
}
