#![cfg(feature = "zkir-321")]

use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{PublicAddress, UserAddress},
    contract::ContractAddress,
};
use noctium_runtime::{Plan, check, construct_state, prepare_with_context, zkir::IrSource};
use onchain_runtime::context::QueryContext;
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf};

#[test]
#[ignore = "requires fresh ConstructorCaller.inspect artifacts in NOCTIUM_CONSTRUCTOR_CALLER_DIR"]
fn constructor_caller_is_absent_and_later_calls_read_their_context() -> anyhow::Result<()> {
    let dir = PathBuf::from(std::env::var_os("NOCTIUM_CONSTRUCTOR_CALLER_DIR").unwrap());
    let plan: Plan = serde_json::from_reader(File::open(
        dir.join("ConstructorCaller.inspect.impact.json"),
    )?)?;
    let circuit = IrSource::load(File::open(dir.join("ConstructorCaller.inspect.zkir"))?)?;
    let parameters = &plan.constructor.as_ref().unwrap().parameters;
    assert_eq!(parameters.len(), 1);
    assert_eq!(parameters[0].name, "address");

    let address = |byte: u8| json!({"kind": "bytes", "values": vec![byte; 32]});
    let mut args = BTreeMap::from([("address".into(), address(0x44))]);
    let state = construct_state(&plan, &args)?;
    args.insert("present".into(), json!(true));
    let error = construct_state(&plan, &args)
        .err()
        .expect("caller presence is not a deployment input");
    assert!(
        error
            .to_string()
            .contains("constructor argument schema mismatch")
    );

    let contract = PublicAddress::Contract(ContractAddress(HashOutput([7; 32])));
    let user = PublicAddress::User(UserAddress(HashOutput([8; 32])));
    for caller in [None, Some(contract), Some(user)] {
        let mut context = QueryContext::new(state.clone(), ContractAddress(HashOutput([9; 32])));
        context.call_context.caller = caller;
        let execution = prepare_with_context(
            &plan,
            &BTreeMap::new(),
            context,
            &ledger::structure::INITIAL_PARAMETERS,
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.after.state.get_ref(), state.get_ref());
        let result = execution.returns_json();
        assert_eq!(result["atCreation"], json!(false));
        assert_eq!(result["contractTag"], json!(false));
        assert_eq!(result["contractAddress"], address(0));
        assert_eq!(result["userAddress"], address(0));
        assert_eq!(result["suppliedAddressValue"], address(0x44));
        assert_eq!(result["currentCaller"], json!(caller.is_some()));
        assert_eq!(result["currentContract"], json!(caller == Some(contract)));
        assert_eq!(
            result["currentContractAddress"],
            address(if caller == Some(contract) { 7 } else { 0 })
        );
        assert_eq!(
            result["currentUserAddress"],
            address(if caller == Some(user) { 8 } else { 0 })
        );
    }
    Ok(())
}
