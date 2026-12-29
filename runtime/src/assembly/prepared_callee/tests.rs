use super::*;
use crate::{
    artifacts,
    bundles::{Fixture, emitted_recipe},
    circuit_keys::local_parameters,
};
use base_crypto::hash::HashOutput;
use ledger::structure::LedgerState;

#[test]
#[ignore = "requires emitted ContractCaller and published MIDNIGHT_PP"]
fn prepared_move_binds_parent_state_key_and_single_result() -> Result<()> {
    let emitted = PathBuf::from(std::env::var_os("NOCTIUM_CALLER_DIR").unwrap());
    let folder = Fixture::new();
    let parameters = local_parameters()?;
    let mut recipe = emitted_recipe(
        "tests/ContractCaller.lean",
        &emitted,
        "ProtectedCallee.move",
    );
    recipe.compiler_digest = std::env::var("NOCTIUM_CALLER_COMPILER")?;
    artifacts::assemble(recipe, &parameters, &folder.path("move"))?;
    let bundle = folder.verified("move");
    let verifier = bundle.check_keys(&parameters)?;
    let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    let caller = ContractAddress(HashOutput([21; 32]));
    let mut state = ContractState::<Db> {
        data: create_state(
            &plan,
            &BTreeMap::from([
                (
                    "permitted".into(),
                    json!({"kind":"bytes","values":caller.0.0}),
                ),
                ("balance".into(), json!("10")),
                ("enforce".into(), json!(true)),
            ]),
        )?,
        ..Default::default()
    };
    let entry = EntryPointBuf(b"move".to_vec());
    state.operations = state.operations.insert(entry.clone(), verifier.operation());
    let target = ContractDeploy::new(&mut OsRng, state.clone()).address();
    let mut ledger = LedgerState::<Db>::new("local");
    ledger.contract = ledger
        .contract
        .insert(caller, ContractState::default())
        .insert(target, state.clone());
    let args = [Field {
        name: "amount".into(),
        ty: "Native".into(),
        nominal: None,
    }];
    let returns = [Field {
        name: "result".into(),
        ty: "Native".into(),
        nominal: None,
    }];
    let pin = "2".repeat(64);
    let other_pin = "3".repeat(64);
    let site = || CallSite {
        finalized_hash: &pin,
        caller,
        target,
        method: "move",
        parameters: &args,
        argument_group: None,
        returns: &returns,
        group: None,
    };
    let block = BlockContext {
        parent_block_hash: HashOutput([17; 32]),
        ..Default::default()
    };
    let snapshot = |state| Snapshot {
        chain: crate::client::ChainIdentity {
            network_id: "local".into(),
            genesis: "1".repeat(64),
            spec_version: 3_000_000,
            transaction_version: 4,
            profile: crate::profile::NAME.into(),
        },
        finalized_hash: pin.clone(),
        height: 20,
        state,
        block: block.clone(),
    };
    let current = snapshot(ledger.clone());
    let prepare = |site, expected| {
        PreparedCallee::prepare(
            site,
            &current,
            expected,
            &bundle,
            &Arguments::Ordered(vec![Value::Native(Fr::from(3u64))]),
        )
    };
    let mut pending = prepare(site(), &state)?;
    let call = pending.resume()?;
    assert_eq!(
        call.execution.returns_json(),
        BTreeMap::from([("result".into(), json!("13"))])
    );
    assert_eq!(
        call.context.call_context.parent_block_hash,
        block.parent_block_hash
    );
    assert!(std::ptr::eq(call.snapshot, &current));
    assert_ne!(call.opening, prepare(site(), &state)?.resume()?.opening);
    assert_eq!(
        pending.resume().err().unwrap().to_string(),
        "contract call already resumed"
    );
    assert_eq!(
        prepare(
            CallSite {
                finalized_hash: &other_pin,
                ..site()
            },
            &state
        )
        .err()
        .unwrap()
        .to_string(),
        "stale call snapshot"
    );
    let mut stale = state.clone();
    stale.data = ContractState::<Db>::default().data;
    assert_eq!(
        prepare(site(), &stale).err().unwrap().to_string(),
        "stale callee state"
    );
    assert_eq!(
        prepare(
            CallSite {
                caller: target,
                ..site()
            },
            &state
        )
        .err()
        .unwrap()
        .to_string(),
        "recursive contract call"
    );
    assert_eq!(
        prepare(
            CallSite {
                method: "other",
                ..site()
            },
            &state
        )
        .err()
        .unwrap()
        .to_string(),
        "wrong callee method"
    );
    let mut wrong = ledger.clone();
    let mut changed = state.clone();
    changed.operations = changed
        .operations
        .insert(entry, ContractOperation::new(None, None));
    wrong.contract = wrong.contract.insert(target, changed.clone());
    assert_eq!(
        PreparedCallee::prepare(
            site(),
            &snapshot(wrong),
            &changed,
            &bundle,
            &Arguments::Ordered(vec![Value::Native(Fr::from(3u64))])
        )
        .err()
        .unwrap()
        .to_string(),
        "wrong callee key"
    );
    assert_eq!(
        decode(
            &[("result".into(), Value::Bool(true))],
            &[("result".into(), "Native".into())]
        )
        .unwrap_err()
        .to_string(),
        "malformed callee return"
    );
    use crate::assembly::continuation::{Material, prepare_call};
    use crate::proof::TrustedParameters;
    let mut parent_recipe = emitted_recipe(
        "tests/ContractCaller.lean",
        &emitted,
        "ForwardingCaller.forward",
    );
    parent_recipe.compiler_digest = std::env::var("NOCTIUM_CALLER_COMPILER")?;
    artifacts::assemble(parent_recipe, &parameters, &folder.path("forward"))?;
    let material = |name| -> Result<Material> {
        let bundle = folder.verified(name);
        let k = bundle.key_size()?.k;
        let bytes = std::fs::read(
            PathBuf::from(std::env::var("MIDNIGHT_PP")?).join(format!("bls_midnight_2p{k}")),
        )?;
        let parameters = TrustedParameters::from_bytes(&bytes, k, &artifacts::digest(&bytes))?;
        Ok(Material { bundle, parameters })
    };
    let parent = material("forward")?;
    let source: Plan = serde_json::from_slice(parent.bundle.file(Role::Plan)?)?;
    let mut deployed = ContractState::<Db>::default();
    deployed.data = create_state(&source, &BTreeMap::from([("marker".into(), json!("0"))]))?;
    deployed.operations = deployed.operations.insert(
        EntryPointBuf(b"forward".to_vec()),
        parent.bundle.check_keys(&parent.parameters)?.operation(),
    );
    ledger.contract = ledger.contract.insert(caller, deployed.clone());
    let pinned = snapshot(ledger);
    let mut inputs = BTreeMap::from([
        ("target".into(), json!({"kind":"bytes","values":target.0.0})),
        ("enabled".into(), json!(false)),
        ("amount".into(), json!("3")),
    ]);
    let resolve = |address, method: &str| {
        assert_eq!(target, address);
        assert_eq!(method, "move");
        material("move")
    };
    let ttl = 1_800_000_000;
    let skipped = prepare_call(&pinned, caller, &parent, &inputs, ttl, |_, _| {
        panic!("resolved skipped call")
    })?;
    assert!(!skipped.active());
    assert_eq!(skipped.outputs()["result"], json!("0"));
    inputs.insert("enabled".into(), json!(true));
    let active = prepare_call(&pinned, caller, &parent, &inputs, ttl, resolve)?;
    assert!(active.active());
    assert_eq!(active.outputs()["result"], json!("13"));
    assert_eq!(
        prepare_call(&current, caller, &parent, &inputs, ttl, resolve)
            .err()
            .unwrap()
            .to_string(),
        "wrong caller key"
    );
    for wire in source.circuit.inputs.iter().skip(inputs.len()) {
        let mut injected = inputs.clone();
        injected.insert(wire.name.clone(), json!("42"));
        assert_eq!(
            prepare_call(&pinned, caller, &parent, &injected, ttl, resolve)
                .err()
                .unwrap()
                .to_string(),
            "caller inputs must exclude continuation wires"
        );
        assert!(
            crate::prepare(
                &source,
                &injected,
                &deployed.data,
                &pinned.state.parameters,
                caller
            )
            .err()
            .unwrap()
            .to_string()
            .contains("typed call requires continuation preparation")
        );
    }
    Ok(())
}

fn receipt() -> (crate::ReturnView, Vec<Field>) {
    let view = serde_json::from_value(json!({
        "name":"receipt", "fields":["out0","out1","out2"],
        "schema":{
            "schemaVersion":1,
            "typeFingerprint":"NoctiumCompositeTypeV1;r1:RNoctiumCompositeLayoutV1;1;R1:R3;f6:amountsU255;f3:feesU255;f8:approvedsB0;",
            "counts":{"leaves":3,"expandedNodes":4,"layoutNodes":4},
            "layout":{"kind":"struct","id":"R","fields":[
                {"name":"amount","layout":{"kind":"scalar","leaf":{"kind":"uint","maximum":"255"}}},
                {"name":"fee","layout":{"kind":"scalar","leaf":{"kind":"uint","maximum":"255"}}},
                {"name":"approved","layout":{"kind":"scalar","leaf":{"kind":"bool"}}}
            ]}
        }
    })).unwrap();
    let fields = serde_json::from_value(json!([
        {"name":"amount","type":"UIntRange<256>"},
        {"name":"fee","type":"UIntRange<256>"},
        {"name":"approved","type":"Bool"}
    ]))
    .unwrap();
    (view, fields)
}

#[test]
fn grouped_result_checks_each_member_and_nominal_identity() -> Result<()> {
    let (mut view, mut fields) = receipt();
    check_group(&view, "receipt", &fields)?;
    crate::refusal::refused(
        check_group(&view, "other", &fields),
        "callee return layout mismatch",
    );
    for i in 0..fields.len() {
        let mut changed = fields.clone();
        changed[i].name.push('x');
        crate::refusal::refused(
            check_group(&view, "receipt", &changed),
            "callee return layout mismatch",
        );
        changed = fields.clone();
        changed[i].ty = "Native".into();
        crate::refusal::refused(
            check_group(&view, "receipt", &changed),
            "callee return layout mismatch",
        );
        changed = fields.clone();
        changed[i].nominal = Some("Amount".into());
        crate::refusal::refused(
            check_group(&view, "receipt", &changed),
            "callee return layout mismatch",
        );
        changed = fields.clone();
        changed.remove(i);
        crate::refusal::refused(
            check_group(&view, "receipt", &changed),
            "callee return layout mismatch",
        );
        changed = fields.clone();
        changed.insert(i, fields[i].clone());
        crate::refusal::refused(
            check_group(&view, "receipt", &changed),
            "callee return layout mismatch",
        );
        changed = fields.clone();
        changed.swap(i, (i + 1) % fields.len());
        crate::refusal::refused(
            check_group(&view, "receipt", &changed),
            "callee return layout mismatch",
        );
    }
    fields[0].nominal = Some("Amount".into());
    view.nominal_uint_fields
        .push(crate::NominalUIntReturnField {
            path: vec!["amount".into()],
            name: "Amount".into(),
            maximum: "255".into(),
        });
    check_group(&view, "receipt", &fields)?;
    fields[0].nominal = Some("Count".into());
    crate::refusal::refused(
        check_group(&view, "receipt", &fields),
        "callee return nominal type mismatch",
    );
    Ok(())
}

#[test]
fn grouped_result_preserves_amount_order_and_canonical_approval() -> Result<()> {
    let (_, fields) = receipt();
    let outputs = |amount, fee, flag| {
        [amount, fee, flag]
            .into_iter()
            .enumerate()
            .map(|(i, n): (usize, u64)| (format!("out{i}"), Value::Native(Fr::from(n))))
            .collect::<Vec<_>>()
    };
    let original = project(&outputs(7, 3, 1), &fields)?;
    assert_eq!(
        original.iter().map(Value::public_json).collect::<Vec<_>>(),
        [json!("7"), json!("3"), json!(true)]
    );
    assert_ne!(original, project(&outputs(3, 7, 1), &fields)?);
    assert_ne!(original, project(&outputs(7, 3, 0), &fields)?);
    crate::refusal::refused(
        project(&outputs(7, 3, 2), &fields),
        "noncanonical callee result",
    );
    crate::refusal::refused(
        project(&outputs(256, 3, 1), &fields),
        "unsigned value outside declared type",
    );
    Ok(())
}

#[test]
fn grouped_result_binds_positional_arguments_to_callee_names() -> Result<()> {
    let mut plan: Plan = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/contract-caller/321/ProtectedCallee.move.impact.json"
    ))?;
    plan.call_inputs = vec!["qty".into()];
    plan.circuit.inputs[0].name = "qty".into();
    plan.circuit.inputs[0].ty = "UIntRange<256>".into();
    let parameters = [Field {
        name: "requested".into(),
        ty: "UIntRange<256>".into(),
        nominal: None,
    }];
    let args = Arguments::Ordered(vec![Value::UInt {
        number: 7u8.into(),
        maximum: 255u8.into(),
    }]);
    assert_eq!(
        bind_arguments(&plan, None, &parameters, &args)?,
        BTreeMap::from([("qty".into(), json!("7"))])
    );
    plan.circuit.inputs[0].ty = "Bool".into();
    crate::refusal::refused(
        bind_arguments(&plan, None, &parameters, &args),
        "callee argument layout mismatch",
    );
    Ok(())
}

#[test]
fn callee_admission_and_unlinked_caller_effects() -> Result<()> {
    use crate::assembly::continuation::{Material, prepare_call};
    use crate::bundles::parameters::TestParameters;
    use crate::proof::TrustedParameters;
    use midnight_proofs::utils::SerdeFormat;
    use transient_crypto::proofs::ParamsProverProvider;
    let folder = Fixture::new();
    folder.assemble_with_conditions(&[("call", 0)]);
    let bundle = folder.verified("call");
    let k = bundle.key_size()?.k;
    let native = futures::executor::block_on(TestParameters.get_params(k))?;
    let mut encoded = Vec::new();
    native.0.write(&mut encoded, SerdeFormat::RawBytes)?;
    let parameters = TrustedParameters::from_bytes(&encoded, k, &artifacts::digest(&encoded))?;
    let caller = ContractAddress(HashOutput([1; 32]));
    let target = ContractAddress(HashOutput([2; 32]));
    let mut state = ContractState::<Db>::default();
    let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    state.data = create_state(&plan, &BTreeMap::new())?;
    state.operations = state.operations.insert(
        EntryPointBuf(b"call".to_vec()),
        bundle.check_keys(&parameters)?.operation(),
    );
    let mut snapshot = Snapshot {
        chain: crate::client::ChainIdentity {
            network_id: "local".into(),
            genesis: "1".repeat(64),
            spec_version: 3_000_000,
            transaction_version: 4,
            profile: crate::profile::NAME.into(),
        },
        finalized_hash: "2".repeat(64),
        height: 20,
        state: LedgerState::<Db>::new("local"),
        block: Default::default(),
    };
    snapshot.state.contract = snapshot
        .state
        .contract
        .insert(caller, ContractState::default())
        .insert(target, state.clone());
    let site = |caller| CallSite {
        finalized_hash: &snapshot.finalized_hash,
        caller,
        target,
        method: "call",
        parameters: &[],
        argument_group: None,
        returns: &[],
        group: None,
    };
    let arguments = Arguments::Ordered(vec![]);
    let prepare =
        |caller| PreparedCallee::prepare(site(caller), &snapshot, &state, &bundle, &arguments);
    assert_eq!(
        prepare(target).err().unwrap().to_string(),
        "recursive contract call"
    );
    let mut handle = prepare(caller)?;
    assert!(handle.resume()?.execution.returns().is_empty());
    assert_eq!(
        handle.resume().err().unwrap().to_string(),
        "contract call already resumed"
    );
    let parent = Material { bundle, parameters };
    let result = prepare_call(
        &snapshot,
        caller,
        &parent,
        &BTreeMap::new(),
        1_800_000_000,
        |_, _| panic!("unlinked caller resolved a child"),
    );
    assert_eq!(result.err().unwrap().to_string(), "expected one call site");
    Ok(())
}
