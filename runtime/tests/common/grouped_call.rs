use super::*;
use noctium_runtime::{
    assembly::continuation::{Material, prepare_and_prove},
    client::{FinalizedReceipt, TransactionSource},
    localnet::Node,
};

#[test]
#[ignore = "requires PaymentVault.forward and PaymentTarget.pay bundles and a funded local node"]
fn grouped_payment_finalizes_and_refuses_changed_receipts() {
    run_local_composition(LocalCase::GroupedResult);
}

pub(super) async fn qualify(
    node: &Node,
    deploy: impl AsyncFn(&ContractDeploy<Db>) -> FinalizedReceipt,
    submit: impl AsyncFn(TransactionSource<'_>) -> FinalizedReceipt,
) {
    let vault = |amount, approved| {
        BTreeMap::from([
            ("total".into(), json!(amount)),
            ("accepted".into(), json!(approved)),
        ])
    };
    let paid = |amount| BTreeMap::from([("paid".into(), json!(amount))]);
    let caller = Operation::load("caller", "forward", vault("0", false));
    let callee = Operation::load("callee", "pay", paid("0"));
    let parent = caller.deploy.address();
    let child = callee.deploy.address();
    deploy(&caller.deploy).await;
    deploy(&callee.deploy).await;
    let live = node.sync().unwrap();
    let ttl = live.block.tblock.to_secs() + 1800;
    let inputs = BTreeMap::from([
        ("target".into(), bytes32(child.0)),
        ("enabled".into(), json!(true)),
        ("requested".into(), json!("7")),
    ]);
    let mut raw: Json = serde_json::from_slice(caller.bundle.file(Role::Plan).unwrap()).unwrap();
    let sites = raw
        .as_object_mut()
        .unwrap()
        .remove("continuations")
        .unwrap();
    assert_eq!(sites.as_array().unwrap().len(), 1);
    let site = &sites[0];
    assert_eq!(site["layout"]["resultGroup"], "receipt");
    assert_eq!(site["wires"].as_array().unwrap().len(), 2);
    let relation: Plan = serde_json::from_value(raw).unwrap();
    let child_data = callee.deploy.initial_state.data.clone();
    let parent_data = caller.deploy.initial_state.data.clone();
    let payment = prepare(
        &callee.plan,
        &BTreeMap::from([("requested".into(), json!("7"))]),
        &child_data,
        &live.state.parameters,
        child,
    )
    .unwrap();
    check(&payment, &callee.circuit).unwrap();
    for (amount, approved) in [("7", true), ("9", true), ("7", false)] {
        let mut supplied = inputs.clone();
        for (wire, value) in [
            (&site["opening"], json!("101")),
            (&site["wires"][0], json!(amount)),
            (&site["wires"][1], json!(approved)),
        ] {
            supplied.insert(wire.as_str().unwrap().into(), value);
        }
        let result = prepare(
            &relation,
            &supplied,
            &parent_data,
            &live.state.parameters,
            parent,
        )
        .unwrap();
        check(&result, &caller.circuit).unwrap();
        let assembled = assemble_checked_calls(
            &[
                checked_call(
                    &result,
                    &caller.circuit,
                    parent_data.clone(),
                    parent,
                    caller.entry.clone(),
                    Fr::from(53u64),
                ),
                checked_call(
                    &payment,
                    &callee.circuit,
                    child_data.clone(),
                    child,
                    callee.entry.clone(),
                    Fr::from(101u64),
                ),
            ],
            &live.state.parameters,
            ttl,
            &mut OsRng,
        );
        if amount == "7" && approved {
            assembled.unwrap();
        } else {
            exact::refused(assembled, UNMATCHED_CLAIM);
        }
    }
    let (proved, outputs) = prepare_and_prove(
        &live,
        parent,
        &Material {
            bundle: caller.bundle,
            parameters: caller.srs,
        },
        &inputs,
        ttl,
        |address, method| {
            assert_eq!(address, child);
            assert_eq!(method, "pay");
            Ok(Material {
                bundle: callee.bundle,
                parameters: callee.srs,
            })
        },
    )
    .await
    .unwrap();
    assert_eq!(outputs["observed"], json!("7"));
    assert_eq!(outputs["allowed"], json!(true));
    let receipt = submit((&proved).into()).await;
    assert_eq!(receipt.contract_address, hex::encode(parent.0.0));
    assert_eq!(receipt.secondary_states.len(), 1);
    for (bytes, plan, expected) in [
        (&receipt.contract_state, &caller.plan, vault("7", true)),
        (
            &receipt.secondary_states[&hex::encode(child.0.0)],
            &callee.plan,
            paid("7"),
        ),
    ] {
        let state =
            serialize::tagged_deserialize::<ContractState<Db>>(&mut bytes.as_slice()).unwrap();
        assert_eq!(state.data, create_state(plan, &expected).unwrap());
    }
}
