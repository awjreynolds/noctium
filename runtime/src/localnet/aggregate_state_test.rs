use super::{
    live_contract::{Inputs, LiveContract},
    *,
};
use futures::executor::block_on;
use onchain_runtime::state::ContractState;
use sha2::{Digest, Sha256};

#[test]
#[ignore = "requires the AggregateState bundle and a funded development node"]
fn aggregate_state_matches_compact_bytes() -> anyhow::Result<()> {
    block_on(async {
        let mut contract = LiveContract::deploy("NOCTIUM_AGGREGATE", &json!({})).await?;
        let inputs = |a: &str| Inputs::from([("a".into(), json!(a)), ("b".into(), json!("19"))]);
        contract.refuses(
            "store",
            inputs("256"),
            "unsigned value outside declared type",
        )?;
        let call = contract.call("store", inputs("7")).await?;
        assert_eq!(
            json!(call.returns),
            json!({
                "first":"7", "second":"19", "flag":true, "number":"7",
                "leftTag":false, "other":"19", "someTag":true, "payload":"19",
                "mapped":"19", "included":true
            })
        );
        let envelope = ContractState::<Db> {
            data: call.state,
            ..Default::default()
        };
        let mut bytes = Vec::new();
        serialize::tagged_serialize(&envelope, &mut bytes)?;
        let digest = hex::encode(Sha256::digest(bytes));
        assert_eq!(
            digest,
            "730077639d746f3ca23194e0a5141c502beb3a0d543bfda6e6fa405bb63ce790"
        );
        contract.report(json!({"compactStateSha256":digest}))
    })
}

#[test]
#[ignore = "requires the LedgerLocals bundle and a funded development node"]
fn ledger_locals_keep_the_first_read() -> anyhow::Result<()> {
    block_on(async {
        let mut contract = LiveContract::deploy("NOCTIUM_LOCALS", &json!({})).await?;
        let inputs = Inputs::from([("delta".into(), json!("7"))]);
        let call = contract.call("applyDelta", inputs).await?;
        assert_eq!(
            json!(call.returns),
            json!({"original":"10", "current":"17", "expected":"17"})
        );
        let expected = crate::create_state(
            contract.plan("applyDelta")?,
            &Inputs::from([
                ("total".into(), json!("17")),
                ("previous".into(), json!("10")),
            ]),
        )?;
        assert_eq!(call.state.get_ref(), expected.get_ref());
        contract.report(json!({"original":"10","updated":"17"}))
    })
}

#[test]
#[ignore = "requires the LedgerLoops bundle and a funded development node"]
fn ledger_loops_preserve_read_order() -> anyhow::Result<()> {
    block_on(async {
        let mut contract = LiveContract::deploy("NOCTIUM_LOOPS", &json!({})).await?;
        let inputs = Inputs::from([
            ("amounts.0".into(), json!("2")),
            ("amounts.1".into(), json!("4")),
            ("amounts.2".into(), json!("7")),
        ]);
        let call = contract.call("applyBatch", inputs).await?;
        assert_eq!(json!(call.returns), json!({"sum":"6247"}));
        let expected = crate::create_state(
            contract.plan("applyBatch")?,
            &Inputs::from([("total".into(), json!("6247"))]),
        )?;
        assert_eq!(call.state.get_ref(), expected.get_ref());
        contract.report(json!({"sum":"6247"}))
    })
}

#[test]
#[ignore = "requires the ImplicitDefaults bundle and a funded development node"]
fn implicit_defaults_match_compact() -> anyhow::Result<()> {
    block_on(async {
        let mut contract = LiveContract::deploy("NOCTIUM_DEFAULTS", &json!({})).await?;
        let plan = contract.plan("inspect")?;
        let values = Inputs::from([
            ("amount".into(), json!("0")),
            ("enabled".into(), json!(false)),
            ("total".into(), json!("0")),
            ("seen".into(), json!([])),
        ]);
        assert_eq!(contract.state(), &crate::create_state(plan, &values)?);
        assert_eq!(
            crate::constructor::deployment_state(plan, &values)
                .unwrap_err()
                .to_string(),
            "constructor argument schema mismatch"
        );
        let call = contract.call("inspect", Inputs::new()).await?;
        assert_eq!(
            json!(call.returns),
            json!({"value":"0", "active":false, "number":"0", "sizeResult":"0"})
        );
        assert!(!call.changed);
        contract.report(json!({"implicitDefaults":true}))
    })
}

#[test]
#[ignore = "requires ConstructorMerkle and a funded development node"]
fn constructor_merkle_matches_compact_bytes() -> anyhow::Result<()> {
    block_on(async {
        let mut contract = LiveContract::deploy("NOCTIUM_TREES", &json!({"position":"6"})).await?;
        let plan = contract.plan("inspect")?;
        let invalid = Inputs::from([("position".into(), json!("8"))]);
        assert_eq!(
            crate::constructor::deployment_state(plan, &invalid)
                .unwrap_err()
                .to_string(),
            "MerkleTree insertion exceeds capacity"
        );
        let envelope = ContractState::<Db> {
            data: contract.state().clone(),
            ..Default::default()
        };
        let mut bytes = Vec::new();
        serialize::tagged_serialize(&envelope, &mut bytes)?;
        let digest = hex::encode(Sha256::digest(bytes));
        assert_eq!(
            digest,
            "b20b144e1e2672657d4c662b3f4f8e7584ee312adf8b17bff3806e0390fd6dd5"
        );
        let call = contract.call("inspect", Inputs::new()).await?;
        assert_eq!(
            json!(call.returns),
            json!({"ordinaryFull":true,"historyFull":true})
        );
        assert!(!call.changed);
        contract.report(json!({"compactStateSha256":digest}))
    })
}

#[test]
#[ignore = "requires ConstructorLoops and a funded development node"]
fn constructor_loops_match_compact() -> anyhow::Result<()> {
    block_on(async {
        let mut contract =
            LiveContract::deploy("NOCTIUM_SETUP", &json!({"amount":"5","enabled":true})).await?;
        let plan = contract.plan("inspect")?;
        let disabled = Inputs::from([
            ("amount".into(), json!("5")),
            ("enabled".into(), json!(false)),
        ]);
        let state = crate::constructor::deployment_state(plan, &disabled)?;
        let slots = crate::root_layout::split_root(state.get_ref(), 4)?;
        assert_eq!(
            slots[0],
            onchain_runtime::state::StateValue::Cell(storage::arena::Sp::new(8u64.into()))
        );
        let call = contract.call("inspect", Inputs::new()).await?;
        assert_eq!(
            json!(call.returns),
            json!({"number":"20","square":"9","entries":"3"})
        );
        assert!(!call.changed);
        contract.report(json!({"enabled":20,"disabled":8,"square":9}))
    })
}

#[test]
#[ignore = "requires NumberedMembers and a funded development node"]
fn numbered_members_match_compact() -> anyhow::Result<()> {
    block_on(async {
        let mut contract = LiveContract::deploy("NOCTIUM_NUMBERED", &json!({})).await?;
        let inputs = |x: &str| Inputs::from([("x".into(), json!(x))]);
        contract.refuses(
            "exercise",
            inputs("256"),
            "unsigned value outside declared type",
        )?;
        let call = contract.call("exercise", inputs("7")).await?;
        assert_eq!(
            json!(call.returns),
            json!({
                "empty":true,"counterValue":"1","original":"0","roundA":"1","roundB":"1",
                "included":true,"sizeResult":"3","less":true,"added":"5","subtracted":"4",
                "maximum":"12","removed":false,"result":"9"
            })
        );
        contract.report(json!({"members":[["8","1"],["9","1"]]}))
    })
}
