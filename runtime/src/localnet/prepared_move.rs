use super::{FundedLedgerTest, ProofCache, live_endpoint};
use crate::{
    Db, Plan,
    artifacts::{self, Role},
    assembly::NativeIntent,
    bundles::{Fixture, emitted_recipe},
    circuit_keys::local_parameters,
    client::{
        ComposedPair, Error, PublicPairStore, PublicTransactionReference, Submission,
        SubmissionAttempt,
    },
    create_state,
    deployment_audit::encode,
    funding::CONTRACT_SEGMENT,
    host,
};
use base_crypto::time::Timestamp;
use futures::executor::block_on;
use ledger::structure::ContractDeploy;
use onchain_runtime::state::{ContractState, EntryPointBuf};
use rand::{
    SeedableRng,
    rngs::{OsRng, StdRng},
};
use serde_json::json;
use std::{collections::BTreeMap, env, path::PathBuf};

fn empty_runtime(address: String, method: &str, attempt: &str) -> anyhow::Result<host::Runtime> {
    let context = serde_json::from_value(json!({
        "protocolVersion":1, "namespace":method, "baseRevision":"r0", "attemptId":attempt,
        "capabilities":[{"id":"store","namespace":method,"keyPrefix":"claims/","operations":[host::STAGE,host::CAS]}],
        "operations":[],"providers":[],"commitCapability":"store"
    }))?;
    let mut runtime = host::Runtime::new(context, &BTreeMap::new(), address, method.into())?;
    runtime.execution_finished(true)?;
    assert!(!runtime.has_staged_writes());
    Ok(runtime)
}

#[test]
#[ignore = "requires disposable localnet, published MIDNIGHT_PP and emitted ContractCaller"]
fn prepared_move_finalizes_and_checks_recovery_without_private_writes() -> anyhow::Result<()> {
    block_on(async {
        let endpoint = live_endpoint()?;
        let cache = ProofCache::new(env::var("MIDNIGHT_PP")?.into(), endpoint.parse()?)?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        funded.node.check_development_runtime()?;
        let emitted = PathBuf::from(env::var("NOCTIUM_CALLER_DIR")?);
        let folder = Fixture::new();
        let params = local_parameters()?;
        let operation = |name: &str, method: &str, values| -> anyhow::Result<_> {
            let mut recipe = emitted_recipe("tests/ContractCaller.lean", &emitted, name);
            recipe.compiler_digest = std::env::var("NOCTIUM_CALLER_COMPILER")?;
            artifacts::assemble(recipe, &params, &folder.path(method))?;
            let bundle = folder.verified(method);
            let key = bundle.check_keys(&params)?;
            let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
            let mut state = ContractState::<Db>::default();
            state.data = create_state(&plan, &values)?;
            state.operations = state
                .operations
                .insert(EntryPointBuf(method.as_bytes().to_vec()), key.operation());
            Ok((bundle, plan, ContractDeploy::new(&mut OsRng, state)))
        };
        let (parent_bundle, parent_plan, parent) = operation(
            "ForwardingCaller.forward",
            "forward",
            BTreeMap::from([("marker".into(), json!("0"))]),
        )?;
        let caller = parent.address();
        let state_values = |balance: &str| {
            BTreeMap::from([
                (
                    "permitted".into(),
                    json!({"kind":"bytes","values":caller.0.0}),
                ),
                ("balance".into(), json!(balance)),
                ("enforce".into(), json!(true)),
            ])
        };
        let (child_bundle, child_plan, child) =
            operation("ProtectedCallee.move", "move", state_values("10"))?;
        let target = child.address();
        let start = funded.node.sync()?;
        let ttl = start.block.tblock.to_secs() + 1800;
        for deployment in [&parent, &child] {
            let intent = NativeIntent::empty(&mut OsRng, Timestamp::from_secs(ttl))
                .add_deploy(deployment.clone());
            let (_, proved) = intent
                .prove(
                    CONTRACT_SEGMENT,
                    zswap::prove::zkir_v4::ZkirV4ProvingProvider {
                        rng: StdRng::from_entropy(),
                        resolver: &funded.dust,
                        params: &funded.dust_parameters,
                    },
                    &start.state.parameters.cost_model.runtime_cost_model,
                )
                .await?;
            let (_, receipt) = funded.finalize(&proved).await?;
            assert_eq!(receipt.contract_state, encode(&deployment.initial_state)?);
        }
        let live = funded.node.sync()?;
        let material = |bundle: &artifacts::VerifiedBundle,
                        name: &str,
                        address: [u8; 32]|
         -> anyhow::Result<_> {
            let k = bundle.key_size()?.k;
            let bytes = std::fs::read(
                PathBuf::from(env::var("MIDNIGHT_PP")?).join(format!("bls_midnight_2p{k}")),
            )?;
            Ok((
                json!({"address":hex::encode(address),"bundleDirectory":folder.path(name),
                "trustedManifestSha256":bundle.authenticated_manifest_sha256().unwrap(),
                "proofParametersSha256":artifacts::digest(&bytes)}),
                bytes,
            ))
        };
        let (parent_desc, parent_srs) = material(&parent_bundle, "forward", caller.0.0)?;
        let (child_desc, child_srs) = material(&child_bundle, "move", target.0.0)?;
        let invoke = |enabled: bool| -> anyhow::Result<_> {
            use crate::native_ffi::*;
            #[derive(serde::Serialize)]
            #[serde(rename_all = "camelCase")]
            struct Descriptor<'a> {
                abi_version: u32,
                endpoint: &'a str,
                policy: &'a crate::client::NetworkPolicy,
                ttl: u64,
                caller: &'a serde_json::Value,
                callee: Option<&'a serde_json::Value>,
            }
            let descriptor = serde_json::to_vec(&Descriptor {
                abi_version: 1,
                endpoint: &endpoint,
                policy: &funded.node.policy,
                ttl,
                caller: &parent_desc,
                callee: enabled.then_some(&child_desc),
            })?;
            let inputs =
                serde_json::to_vec(&json!({"target":{"kind":"bytes","values":target.0.0},
                "enabled":enabled,"amount":"3"}))?;
            let child = if enabled { child_srs.as_slice() } else { &[] };
            let mut token = 0;
            let status = unsafe {
                noctium_native_prepare_call(
                    descriptor.as_ptr(),
                    descriptor.len(),
                    inputs.as_ptr(),
                    inputs.len(),
                    parent_srs.as_ptr(),
                    parent_srs.len(),
                    child.as_ptr(),
                    child.len(),
                    &mut token,
                )
            };
            assert_eq!(status, OK, "prepare enabled={enabled}");
            let mut result = 0;
            assert_eq!(unsafe { noctium_native_advance(token, &mut result) }, OK);
            let mut bytes = vec![0; 4096];
            let mut size = 0;
            assert_eq!(
                unsafe {
                    noctium_native_result_copy(result, bytes.as_mut_ptr(), bytes.len(), &mut size)
                },
                OK
            );
            assert_eq!(noctium_native_result_free(result), OK);
            let summary: serde_json::Value = serde_json::from_slice(&bytes[..size])?;
            let mut private = 0;
            assert_eq!(unsafe { noctium_native_private_request(token, &mut private) }, OK);
            assert_eq!(
                unsafe {
                    noctium_native_private_copy(private, bytes.as_mut_ptr(), bytes.len(), &mut size)
                },
                OK
            );
            assert_eq!(noctium_native_private_free(private), OK);
            let outputs: serde_json::Value = serde_json::from_slice(&bytes[..size])?;
            assert_eq!(outputs, json!({"result":if enabled {"13"} else {"0"}}));
            let pending = take_prepared_call(token).unwrap();
            assert_eq!(take_prepared_call(token).err(), Some(INVALID_HANDLE));
            assert_eq!(
                summary,
                json!({"abiVersion":1,"block":pending.block,"height":pending.height,
                "calls":if enabled {2} else {1}})
            );
            eprintln!("typed call enabled={enabled} {summary}");
            Ok(pending.proved)
        };
        let skipped = invoke(false)?;
        assert_eq!(skipped.native().actions.len(), 1);
        let skipped_receipt = funded.finalize(&skipped).await?.1;
        assert_eq!(
            skipped_receipt.contract_state,
            encode(&parent.initial_state)?
        );
        assert!(skipped_receipt.secondary_states.is_empty());
        let proved = invoke(true)?;
        let bound = funded.bind(&proved, super::TestFunding::Ordinary).await?;
        let a = "a".repeat(64);
        let b = "b".repeat(64);
        let mut first = empty_runtime(hex::encode(caller.0.0), "forward", &a)?;
        let mut second = empty_runtime(hex::encode(target.0.0), "move", &b)?;
        assert_eq!(
            SubmissionAttempt::new(bound.clone(), &a, &mut first).err(),
            Some(Error::InvalidTransaction)
        );
        assert_eq!(
            SubmissionAttempt::new_composed_callee(bound.clone(), &b, &mut second).err(),
            Some(Error::State)
        );
        assert_eq!(
            ComposedPair::new(bound.clone(), &a, first, &b, second).err(),
            Some(Error::State)
        );
        let records = folder.path("records");
        let pins = folder.path("pins");
        std::fs::create_dir(&records)?;
        std::fs::create_dir(&pins)?;
        let store = PublicPairStore::new(&records, &pins)?;
        let hosts = [
            empty_runtime(hex::encode(caller.0.0), "forward", &a)?,
            empty_runtime(hex::encode(target.0.0), "move", &b)?,
        ];
        assert_ne!(
            store
                .submit_once(&funded.node, bound.clone(), hosts)
                .await?,
            Submission::Rejected
        );
        drop(store);
        let recovered = PublicPairStore::new(&records, &pins)?;
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(90);
        let receipt = loop {
            if let Some(receipt) = recovered
                .observe(&funded.node, bound.transaction_id())
                .await?
            {
                break receipt;
            }
            anyhow::ensure!(
                std::time::Instant::now() < deadline,
                "pair did not finalize"
            );
            std::thread::sleep(std::time::Duration::from_millis(500));
        };
        let mut expected = child.initial_state.clone();
        expected.data = create_state(&child_plan, &state_values("13"))?;
        let mut expected_parent = parent.initial_state.clone();
        expected_parent.data = create_state(
            &parent_plan,
            &BTreeMap::from([("marker".into(), json!("13"))]),
        )?;
        let before = encode(&expected_parent)?;
        let after = encode(&expected)?;
        assert_eq!(receipt.contract_state, before);
        assert_eq!(
            receipt.secondary_states,
            BTreeMap::from([(hex::encode(target.0.0), after.clone())])
        );
        let reference = PublicTransactionReference::from_composed_calls(
            funded.node.policy.clone(),
            bound.bytes(),
            live.height,
            [
                (&caller.0.0, b"forward", &before),
                (&target.0.0, b"move", &after),
            ],
        )?;
        reference.check_receipt(&receipt)?;
        eprintln!(
            "pair height {} block {} tx {} caller {} callee {} result 13",
            receipt.height,
            receipt.block_hash,
            receipt.transaction_id,
            hex::encode(caller.0.0),
            hex::encode(target.0.0)
        );
        Ok(())
    })
}
