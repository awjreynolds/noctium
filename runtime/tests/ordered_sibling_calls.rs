#![cfg(feature = "zkir-321")]

use anyhow::Result;
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::{
    construct::{PreTranscript, partition_transcripts},
    structure::{
        ContractAction, ContractCall, INITIAL_PARAMETERS, LedgerState, ProofPreimageVersioned,
        StandardTransaction,
    },
};
use noctium_runtime::{
    Db, Execution, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check, create_state, prepare,
    proof::{
        CompositionDraft, CompositionMaterial, Error, IndependentComposition, PreparedComposition,
        TrustedParameters,
    },
    zkir::IrSource,
};
use onchain_runtime::{
    context::QueryContext,
    error::TranscriptRejected,
    state::{ChargedState, ContractState, EntryPointBuf},
    vm_error::OnchainProgramError,
};
use rand::rngs::OsRng;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use storage::arena::Sp;
use transient_crypto::{curve::Fr, proofs::KeyLocation};

fn load(root: &PathBuf, stem: &str) -> Result<(Plan, IrSource)> {
    let plan = serde_json::from_reader(fs::File::open(root.join(format!("{stem}.impact.json")))?)?;
    let relation = IrSource::load(fs::File::open(root.join(format!("{stem}.zkir")))?)?;
    Ok((plan, relation))
}

fn address_json(address: ContractAddress) -> Json {
    json!({"kind":"bytes", "values":address.0.0})
}

fn delta_input(delta: &str) -> BTreeMap<String, Json> {
    BTreeMap::from([("delta".into(), json!(delta))])
}

fn parent_inputs(target: ContractAddress) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("target".into(), address_json(target)),
        ("firstOpening".into(), json!("101")),
        ("firstDelta".into(), json!("2")),
        ("firstExpected".into(), json!("12")),
        ("secondOpening".into(), json!("103")),
        ("secondDelta".into(), json!("3")),
        ("secondExpected".into(), json!("15")),
    ])
}

fn call<'a>(
    execution: &'a Execution,
    relation: &'a IrSource,
    state: ChargedState<Db>,
    address: ContractAddress,
    entry: &str,
    opening: u64,
) -> CheckedNativeCall<'a> {
    CheckedNativeCall {
        execution,
        circuit: relation,
        initial_context: QueryContext::new(state, address),
        entry_point: EntryPointBuf(entry.as_bytes().to_vec()),
        communication_commitment_rand: Fr::from(opening),
    }
}

#[test]
#[ignore = "requires fresh OrderedSiblingCalls artifacts in NOCTIUM_ORDERED_SIBLING_CALLS_DIR"]
fn same_callee_siblings_use_checked_intermediate_state_and_reject_stale_or_duplicate_calls()
-> Result<()> {
    let root = PathBuf::from(std::env::var("NOCTIUM_ORDERED_SIBLING_CALLS_DIR")?);
    let oracle: Json = serde_json::from_reader(fs::File::open(root.join("compact-oracle.json"))?)?;
    let evidence: Json = serde_json::from_str(include_str!(
        "../../tests/ordered-sibling-calls-evidence.json"
    ))?;
    let source_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    for (name, path) in [
        (
            "leanSource",
            source_root.join("tests/OrderedSiblingCalls.lean"),
        ),
        (
            "compactCalleeSource",
            source_root.join("tests/compact/OrderedSiblingCallee.compact"),
        ),
        (
            "compactCallerSource",
            source_root.join("tests/compact/OrderedSiblingCaller.compact"),
        ),
        (
            "compactRunner",
            source_root.join("tests/compact/ordered-sibling-calls.mjs"),
        ),
        (
            "calleePlan",
            root.join("OrderedSiblingCallee.advance.impact.json"),
        ),
        (
            "calleeCircuit",
            root.join("OrderedSiblingCallee.advance.zkir"),
        ),
        (
            "callerPlan",
            root.join("OrderedSiblingCaller.run.impact.json"),
        ),
        ("callerCircuit", root.join("OrderedSiblingCaller.run.zkir")),
        ("metadata", root.join("noctium.json")),
    ] {
        assert_eq!(
            hex::encode(Sha256::digest(fs::read(path)?)),
            evidence["artifactSha256"][name].as_str().unwrap()
        );
    }
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.36.1 (7fa3a117c")
    );
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(oracle["initialTotal"], "10");
    assert_eq!(oracle["increments"], json!(["2", "3"]));
    assert_eq!(oracle["observations"], json!(["12", "15"]));
    assert_eq!(oracle["staleSecond"], "13");
    assert_eq!(oracle["callerAddress"], evidence["callerAddress"]);
    assert_eq!(oracle["calleeAddress"], evidence["calleeAddress"]);
    assert_eq!(oracle["selector"], evidence["selector"]);
    assert_eq!(oracle["observations"], evidence["compact"]["observations"]);
    assert_eq!(oracle["staleSecond"], evidence["compact"]["staleSecond"]);
    assert_eq!(
        oracle["generatedJsSha256"],
        evidence["compactGeneratedJsSha256"]
    );

    let (parent_plan, parent_relation) = load(&root, "OrderedSiblingCaller.run")?;
    let (callee_plan, callee_relation) = load(&root, "OrderedSiblingCallee.advance")?;
    let parent_address = ContractAddress(HashOutput([0x33; 32]));
    let callee_address = ContractAddress(HashOutput([0x11; 32]));
    assert_ne!(parent_address, callee_address);
    assert_eq!(hex::encode(parent_address.0.0), oracle["callerAddress"]);
    assert_eq!(hex::encode(callee_address.0.0), oracle["calleeAddress"]);
    let entry = EntryPointBuf::from(b"advance".to_vec());
    assert_eq!(hex::encode(entry.ep_hash().0), oracle["selector"]);

    let parent_state = create_state(&parent_plan, &BTreeMap::new())?;
    let seed = create_state(
        &callee_plan,
        &BTreeMap::from([("total".into(), json!("10"))]),
    )?;
    let first = prepare(
        &callee_plan,
        &delta_input("2"),
        &seed,
        &INITIAL_PARAMETERS,
        callee_address,
    )?;
    check(&first, &callee_relation)?;
    assert_eq!(first.returns_json()["result"], "12");
    assert_eq!(
        first.after.state,
        create_state(
            &callee_plan,
            &BTreeMap::from([("total".into(), json!("12"))]),
        )?
    );
    let second = prepare(
        &callee_plan,
        &delta_input("3"),
        &first.after.state,
        &INITIAL_PARAMETERS,
        callee_address,
    )?;
    check(&second, &callee_relation)?;
    assert_eq!(second.returns_json()["result"], "15");
    assert_eq!(
        second.after.state,
        create_state(
            &callee_plan,
            &BTreeMap::from([("total".into(), json!("15"))]),
        )?
    );
    let stale = prepare(
        &callee_plan,
        &delta_input("3"),
        &seed,
        &INITIAL_PARAMETERS,
        callee_address,
    )?;
    check(&stale, &callee_relation)?;
    assert_eq!(stale.returns_json()["result"], "13");
    // Replay the stale transcript in the ledger VM on the actual successor.
    // The read must fail before any second write takes effect.
    let successor = QueryContext::new(first.after.state.clone(), callee_address);
    assert!(matches!(
        successor.query(
            &stale.program,
            None,
            &INITIAL_PARAMETERS.cost_model.runtime_cost_model
        ),
        Err(TranscriptRejected::Execution(
            OnchainProgramError::ReadMismatch { .. }
        ))
    ));
    assert_eq!(
        successor
            .query(
                &second.program,
                None,
                &INITIAL_PARAMETERS.cost_model.runtime_cost_model
            )?
            .context
            .state,
        second.after.state
    );

    let parent = prepare(
        &parent_plan,
        &parent_inputs(callee_address),
        &parent_state,
        &INITIAL_PARAMETERS,
        parent_address,
    )?;
    check(&parent, &parent_relation)?;
    assert_eq!(parent.returns_json()["firstObserved"], "12");
    assert_eq!(parent.returns_json()["secondObserved"], "15");
    let mut claims: Vec<_> = parent.after.effects.claimed_contract_calls.iter().collect();
    claims.sort_by_key(|claim| (***claim).into_inner().0);
    assert_eq!(claims.len(), 2);

    let matched = [
        call(
            &parent,
            &parent_relation,
            parent_state.clone(),
            parent_address,
            "run",
            53,
        ),
        call(
            &first,
            &callee_relation,
            seed.clone(),
            callee_address,
            "advance",
            101,
        ),
        call(
            &second,
            &callee_relation,
            first.after.state.clone(),
            callee_address,
            "advance",
            103,
        ),
    ];
    let first_commitment = matched[1]
        .composition_offer(&INITIAL_PARAMETERS)?
        .commitment();
    let second_commitment = matched[2]
        .composition_offer(&INITIAL_PARAMETERS)?
        .commitment();
    assert_ne!(first_commitment, second_commitment);
    assert_eq!(
        format!("{first_commitment:?}"),
        evidence["native"]["commitments"][0].as_str().unwrap()
    );
    assert_eq!(
        format!("{second_commitment:?}"),
        evidence["native"]["commitments"][1].as_str().unwrap()
    );
    for (index, claim) in claims.iter().enumerate() {
        let (sequence, address, selector, commitment) = (***claim).into_inner();
        assert_eq!(sequence, index as u64);
        assert_eq!(address, callee_address);
        assert_eq!(selector, entry.ep_hash());
        assert_eq!(
            commitment,
            if index == 0 {
                first_commitment
            } else {
                second_commitment
            }
        );
        assert_eq!(
            sequence.to_string(),
            oracle["orderedClaims"][index]["sequence"]
        );
        assert_eq!(
            hex::encode(address.0.0),
            oracle["orderedClaims"][index]["target"]
        );
        assert_eq!(
            hex::encode(selector.0),
            oracle["orderedClaims"][index]["selector"]
        );
    }
    let intent = assemble_checked_calls(&matched, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)?;
    let calls = intent.calls().collect::<Vec<_>>();
    assert_eq!(calls.len(), 3);
    assert_eq!(calls[0].address, parent_address);
    assert_eq!(calls[1].address, callee_address);
    assert_eq!(calls[2].address, callee_address);
    assert!(calls[0].calls(calls[1]));
    assert!(calls[0].calls(calls[2]));
    assert!(!calls[1].calls(calls[2]));

    // Both claims match in this case. The second invocation still starts at 10,
    // although executing the first invocation has already stored 12.
    let mut inputs = parent_inputs(callee_address);
    inputs.insert("secondExpected".into(), json!("13"));
    let stale_parent = prepare(
        &parent_plan,
        &inputs,
        &parent_state,
        &INITIAL_PARAMETERS,
        parent_address,
    )?;
    check(&stale_parent, &parent_relation)?;
    assert_eq!(stale_parent.returns_json()["secondObserved"], "13");
    let mut stale_calls = [
        call(
            &parent,
            &parent_relation,
            parent_state.clone(),
            parent_address,
            "run",
            53,
        ),
        call(
            &first,
            &callee_relation,
            seed.clone(),
            callee_address,
            "advance",
            101,
        ),
        call(
            &stale,
            &callee_relation,
            seed.clone(),
            callee_address,
            "advance",
            103,
        ),
    ];
    assert!(
        assemble_checked_calls(&stale_calls, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)
            .is_err()
    );
    stale_calls[0].execution = &stale_parent;
    let stale_error =
        assemble_checked_calls(&stale_calls, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)
            .err()
            .expect("matching both commitments must not authorize stale state");
    assert_eq!(
        stale_error.to_string(),
        "native call starts from stale contract state"
    );
    // Direct intent import bypasses host offer assembly. Partition each real
    // execution using its supplied context and bind both stale commitments.
    let mut snapshot = LedgerState::<Db>::new("local");
    let mut deployed = ContractState::default();
    deployed.data = seed.clone();
    snapshot.contract = snapshot.contract.insert(callee_address, deployed);
    // Keep every checked offer and commitment fixed, changing only the
    // snapshot's initial total. Both draft construction and import must replay.
    let offers = matched
        .iter()
        .map(|call| call.composition_offer(&INITIAL_PARAMETERS))
        .collect::<Result<Vec<_>>>()?;
    let coordinator =
        IndependentComposition::freeze(&offers, &snapshot, 1_800_000_000, &mut OsRng)?;
    let draft = coordinator.draft();
    let bytes = draft.public_bytes()?;
    let restored = CompositionDraft::from_public_bytes(&bytes, &snapshot)?;
    assert_eq!(restored.public_bytes()?, bytes);
    let mut changed = snapshot.clone();
    let mut wrong_seed = changed.index(callee_address).unwrap();
    wrong_seed.data = create_state(
        &callee_plan,
        &BTreeMap::from([("total".into(), json!("11"))]),
    )?;
    changed.contract = changed.contract.insert(callee_address, wrong_seed);
    assert_eq!(
        CompositionDraft::from_offers(&offers, &changed, draft.binding_commitment(), draft.ttl())
            .err(),
        Some(Error::BindingMismatch)
    );
    assert_eq!(
        CompositionDraft::from_public_bytes(&bytes, &changed).err(),
        Some(Error::BindingMismatch)
    );
    assert_eq!(
        IndependentComposition::freeze(&offers, &changed, draft.ttl(), &mut OsRng).err(),
        Some(Error::BindingMismatch)
    );

    // The empty bundle selection marks the boundary before proving. Correct
    // state reaches artifact selection, stale state must fail earlier. This
    // synthetic k=1 encoding is used only to construct the request.
    let mut encoding = 1u32.to_le_bytes().to_vec();
    for size in [96, 96, 96, 96, 192, 192] {
        let mut infinity = vec![0; size];
        infinity[0] = 0x40;
        encoding.extend(infinity);
    }
    let parameters =
        TrustedParameters::from_bytes(&encoding, 1, &hex::encode(Sha256::digest(&encoding)))?;
    let selections = [0; 3].map(|_| CompositionMaterial {
        bundle: &[],
        parameters: &parameters,
    });
    let responses = [0; 3].map(|_| Vec::new());
    for (ledger, expected) in [
        (&snapshot, Error::InvalidArtifacts),
        (&changed, Error::BindingMismatch),
    ] {
        assert_eq!(
            PreparedComposition::from_intent(intent.clone(), ledger, &selections).err(),
            Some(expected),
        );
        assert_eq!(
            futures::executor::block_on(restored.prove_call(
                1,
                &matched[1],
                ledger,
                &selections[1],
                OsRng
            ))
            .err(),
            Some(expected),
        );
        assert_eq!(
            coordinator.attach(&responses, ledger, &selections).err(),
            Some(expected)
        );
    }

    let transcripts = stale_calls
        .iter()
        .map(|call| {
            Ok(PreTranscript {
                context: call.initial_context.clone(),
                program: call.execution.program.clone(),
                comm_comm: Some(call.composition_offer(&INITIAL_PARAMETERS)?.commitment()),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let partition = partition_transcripts(&transcripts, &INITIAL_PARAMETERS).unwrap();
    let mut imported = intent.clone();
    imported.actions = stale_calls
        .iter()
        .zip(&transcripts)
        .zip(partition)
        .map(|((call, transcript), (guaranteed, fallible))| {
            let commitment = transcript.comm_comm.unwrap();
            let mut proof = call.execution.preimage.clone();
            proof.key_location = KeyLocation(
                format!(
                    "{}:{}",
                    hex::encode(call.initial_context.address.0.0),
                    proof.key_location.0
                )
                .into(),
            );
            proof.communications_commitment =
                Some((commitment, call.communication_commitment_rand));
            assert_eq!(
                proof.check(call.circuit).unwrap(),
                call.execution.activity_schedule
            );
            ContractAction::Call(Sp::new(ContractCall::new(
                call.initial_context.address,
                call.entry_point.clone(),
                guaranteed,
                fallible,
                commitment,
                ProofPreimageVersioned::V2(proof.into()),
            )))
        })
        .collect();
    let imported_calls = imported.calls().collect::<Vec<_>>();
    assert!(imported_calls[0].calls(imported_calls[1]));
    assert!(imported_calls[0].calls(imported_calls[2]));
    StandardTransaction::new(
        "local",
        [(1, imported.clone())].into_iter().collect(),
        None,
        Default::default(),
    )
    .sequencing_check()
    .unwrap();
    assert_eq!(
        PreparedComposition::from_intent(imported, &snapshot, &selections).err(),
        Some(Error::BindingMismatch)
    );
    assert!(
        assemble_checked_calls(
            &matched[..2],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng
        )
        .is_err()
    );

    let duplicated = [
        call(
            &parent,
            &parent_relation,
            parent_state,
            parent_address,
            "run",
            53,
        ),
        call(
            &first,
            &callee_relation,
            seed.clone(),
            callee_address,
            "advance",
            101,
        ),
        call(
            &first,
            &callee_relation,
            seed,
            callee_address,
            "advance",
            101,
        ),
    ];
    let duplicate_error =
        assemble_checked_calls(&duplicated, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)
            .err()
            .expect("duplicate opening and payload commitment must reject");
    assert!(
        duplicate_error
            .to_string()
            .contains("unique communication commitments")
    );
    println!(
        "ordered sibling native commitments: first={first_commitment:?}, second={second_commitment:?}; state=10->12->15"
    );
    Ok(())
}
