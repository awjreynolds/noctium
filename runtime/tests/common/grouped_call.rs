use super::*;
use noctium_runtime::{
    assembly::continuation::{Material, prepare_and_prove},
    client::{FinalizedReceipt, TransactionSource},
    localnet::Node,
};

#[test]
#[ignore = "requires PaymentVault.forward and PaymentTarget.pay bundles and a funded local node"]
fn grouped_payment_finalizes_and_refuses_changed_receipts() {
    run_local_composition(LocalCase::Call(Case::results()));
}

#[test]
#[ignore = "requires OrderVault.forward and OrderTarget.pay bundles and a funded local node"]
fn grouped_order_finalizes_and_refuses_changed_fields() {
    run_local_composition(LocalCase::Call(Case::arguments()));
}

pub(super) struct Case {
    argument_group: Option<&'static str>,
    caller_inputs: Vec<(&'static str, Json)>,
    callee_inputs: BTreeMap<String, Json>,
    callee_cell: &'static str,
    callee_after: &'static str,
}

impl Case {
    pub(super) fn results() -> Self {
        Self {
            argument_group: None,
            caller_inputs: vec![("requested", json!("7"))],
            callee_inputs: BTreeMap::from([("qty".into(), json!("7"))]),
            callee_cell: "paid",
            callee_after: "7",
        }
    }

    pub(super) fn arguments() -> Self {
        Self {
            argument_group: Some("order"),
            caller_inputs: vec![("requested", json!("7")), ("charge", json!("3"))],
            callee_inputs: BTreeMap::from([
                ("request.amount".into(), json!("7")),
                ("request.fee".into(), json!("3")),
                ("request.approved".into(), json!("1")),
            ]),
            callee_cell: "calls",
            callee_after: "1",
        }
    }

    fn changed_callee_inputs(&self) -> Vec<BTreeMap<String, Json>> {
        self.callee_inputs
            .keys()
            .map(|name| {
                let mut changed = self.callee_inputs.clone();
                changed.insert(name.clone(), json!("0"));
                changed
            })
            .collect()
    }

    pub(super) async fn qualify(
        self,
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
        let paid = |amount| BTreeMap::from([(self.callee_cell.into(), json!(amount))]);
        let caller = Operation::load("caller", "forward", vault("0", false));
        let callee = Operation::load("callee", "pay", paid("0"));
        let parent = caller.deploy.address();
        let child = callee.deploy.address();
        deploy(&caller.deploy).await;
        deploy(&callee.deploy).await;
        let live = node.sync().unwrap();
        let ttl = live.block.tblock.to_secs() + 1800;
        let mut inputs = BTreeMap::from([
            ("target".into(), bytes32(child.0)),
            ("enabled".into(), json!(true)),
        ]);
        for (name, value) in &self.caller_inputs {
            inputs.insert((*name).into(), value.clone());
        }
        let mut raw: Json =
            serde_json::from_slice(caller.bundle.file(Role::Plan).unwrap()).unwrap();
        let sites = raw
            .as_object_mut()
            .unwrap()
            .remove("continuations")
            .unwrap();
        assert_eq!(sites.as_array().unwrap().len(), 1);
        let site = &sites[0];
        assert_eq!(site["layout"]["resultGroup"], "receipt");
        assert_eq!(
            site["layout"].get("argumentGroup").and_then(Json::as_str),
            self.argument_group
        );
        assert_eq!(site["arguments"].is_object(), self.argument_group.is_some());
        assert_eq!(site["wires"].as_array().unwrap().len(), 2);
        let relation: Plan = serde_json::from_value(raw).unwrap();
        let child_data = callee.deploy.initial_state.data.clone();
        let parent_data = caller.deploy.initial_state.data.clone();
        let pay = |inputs| {
            let payment = prepare(
                &callee.plan,
                inputs,
                &child_data,
                &live.state.parameters,
                child,
            )
            .unwrap();
            check(&payment, &callee.circuit).unwrap();
            payment
        };
        let changed = self.changed_callee_inputs();
        let cases = [("7", true), ("9", true), ("7", false)]
            .map(|(amount, approved)| (amount, approved, &self.callee_inputs))
            .into_iter()
            .chain(changed.iter().map(|inputs| ("7", true, inputs)));
        for (amount, approved, callee_inputs) in cases {
            let payment = pay(callee_inputs);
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
            if amount == "7" && approved && *callee_inputs == self.callee_inputs {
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
                paid(self.callee_after),
            ),
        ] {
            let state =
                serialize::tagged_deserialize::<ContractState<Db>>(&mut bytes.as_slice()).unwrap();
            assert_eq!(state.data, create_state(plan, &expected).unwrap());
        }
    }
}
