fn check_public_inclusion(row: &Json, seen: &FinalizedReceipt) -> anyhow::Result<()> {
    ensure!(
        row["transactionId"] == seen.transaction_id
            && row["intentId"] == seen.intent_id
            && row["contractAddress"] == seen.contract_address
            && row["event"] == json!(seen.event)
            && row["height"].as_str() == Some(seen.height.to_string().as_str())
            && row["blockHash"] == seen.block_hash
            && row["extrinsicIndex"] == seen.extrinsic_index
            && row["extrinsicHash"] == seen.extrinsic_hash
            && row["finalizedHeight"]
                .as_str()
                .context("head")?
                .parse::<u64>()?
                <= seen.finalized_height,
        "cold observation differs from reported inclusion"
    );
    Ok(())
}

fn observed_state(node: &Node, row: &Json, block: &str) -> anyhow::Result<Vec<u8>> {
    let bytes = hex_bytes(&node.rpc.call(
        "midnight_contractState",
        json!([row["contractAddress"], format!("0x{block}")]),
    )?)?;
    ensure!(
        row["contractStateBytes"] == bytes.len()
            && row["contractStateSha256"] == artifacts::digest(&bytes),
        "cold state differs"
    );
    Ok(bytes)
}

struct PairContract<'a> {
    plan: &'a Plan,
    entrypoint: &'a str,
    verifier: &'a [u8],
}

impl BoundBundle {
    fn contract(&self) -> anyhow::Result<PairContract<'_>> {
        let entrypoint = &self.plan.entrypoint;
        let bundle = self
            .bundles
            .operation(entrypoint)
            .context("missing authenticated entrypoint")?;
        Ok(PairContract {
            plan: &self.plan,
            entrypoint,
            verifier: bundle.file(Role::VerifierKey)?,
        })
    }
}

impl PairContract<'_> {
    fn check_state(
        &self,
        bytes: &[u8],
        cells: &BTreeMap<String, Json>,
    ) -> anyhow::Result<ContractState<Db>> {
        let state: ContractState<Db> = native_decode(bytes)?;
        check_installed_operation(&state, self.entrypoint, self.verifier)?;
        check_cells(&state, self.plan, cells)?;
        Ok(state)
    }

    fn check_call(
        &self,
        deployed: (&[u8], &BTreeMap<String, Json>),
        called: (&[u8], &BTreeMap<String, Json>),
    ) -> anyhow::Result<()> {
        let before = self
            .check_state(deployed.0, deployed.1)
            .with_context(|| format!("{} after its deployment", self.entrypoint))?;
        let mut after = self
            .check_state(called.0, called.1)
            .with_context(|| format!("{} after the call", self.entrypoint))?;
        after.data = before.data;
        ensure!(
            encode(&after)? == deployed.0,
            "the call changed {} outside its cells",
            self.entrypoint
        );
        Ok(())
    }
}

fn check_pair_result(
    caller: &PairContract<'_>,
    callee: &PairContract<'_>,
    [caller_deployed, callee_deployed]: [&[u8]; 2],
    call: &FinalizedReceipt,
    reported: &Json,
) -> anyhow::Result<()> {
    let (Some((address, callee_called)), 1) = (
        call.secondary_states.first_key_value(),
        call.secondary_states.len(),
    ) else {
        anyhow::bail!("expected one called contract");
    };
    let total = |value: &str| BTreeMap::from([("total".to_owned(), json!(value))]);
    let route = caller_state(address)?;
    callee.check_call(
        (callee_deployed, &total("0")),
        (callee_called, &total("14")),
    )?;
    caller.check_call((caller_deployed, &route), (&call.contract_state, &route))?;
    ensure!(
        reported == &json!({"total": "14", "route": address}),
        "reported result differs from the finalized states"
    );
    Ok(())
}

fn audit_pair_inclusion(
    node: &Node,
    row: &Json,
    secondary: Option<&Json>,
) -> anyhow::Result<FinalizedReceipt> {
    use crate::client::PublicTransactionReference;
    let block = row["blockHash"].as_str().context("block")?;
    let height = row["height"].as_str().context("height")?.parse::<u64>()?;
    let before = height.checked_sub(1).context("genesis receipt")?;
    let index = usize::try_from(row["extrinsicIndex"].as_u64().context("extrinsic")?)?;
    let data = node
        .rpc
        .call("chain_getBlock", json!([format!("0x{block}")]))?;
    let raw = &data["block"]["extrinsics"][index];
    let (_, transactions) = node.transactions(std::slice::from_ref(raw), None, false)?;
    let [ReplayTransaction::Native(native)] = transactions.as_slice() else {
        anyhow::bail!("expected one native transaction");
    };
    ensure!(
        node.metadata.extrinsic(native)? == hex_bytes(raw)?,
        "noncanonical envelope"
    );
    let primary = observed_state(node, row, block)?;
    let reference = if let Some(other) = secondary {
        let caller = canonical_address(row["contractAddress"].as_str().context("caller")?)?;
        let callee = canonical_address(other["contractAddress"].as_str().context("callee")?)?;
        let state = observed_state(node, other, block)?;
        PublicTransactionReference::from_composed_calls(
            node.policy.clone(),
            native,
            before,
            [(&caller, b"forward", &primary), (&callee, b"claim", &state)],
        )?
    } else {
        PublicTransactionReference::from_bytes(node.policy.clone(), native, before, &primary)?
    };
    let seen = node
        .observe_public_reference(&reference)?
        .context("missing public receipt")?;
    reference.check_receipt(&seen)?;
    check_public_inclusion(row, &seen)?;
    Ok(seen)
}

fn audited_bundles(report: &Json) -> anyhow::Result<[BoundBundle; 2]> {
    let config: DeploymentConfig =
        serde_json::from_slice(&fs::read(env::var("NOCTIUM_SDK_PAIR_DEPLOY_CONFIG")?)?)?;
    let [_, arguments, caller] = verified_bundles(&config)?;
    let caller = if report["deployments"][1]["operation"] == PRIVATE_CALLER.name {
        BoundBundle::open(&private_caller_pin()?, &PRIVATE_CALLER)?
    } else {
        caller
    };
    Ok([caller, arguments])
}

#[test]
#[ignore = "requires the disposable pair node after funded composition"]
fn sdk_pair_state_audit() -> anyhow::Result<()> {
    let endpoint = env::var("NOCTIUM_SDK_PAIR_DEPLOY_NODE")?;
    require_loopback(&endpoint)?;
    let report: Json =
        serde_json::from_slice(&fs::read(env::var("NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE")?)?)?;
    let node = Node::connect(
        &endpoint,
        NetworkPolicy {
            max_dust: 10u128.pow(22),
            ..fixture_policy()
        },
        std::time::Duration::from_secs(30),
        64 << 20,
        100_000,
    )?;
    node.check_development_runtime()?;
    let [arguments, caller] = report["deployments"]
        .as_array()
        .context("deployments")?
        .as_slice()
    else {
        anyhow::bail!("expected both deployments");
    };
    let arguments = audit_pair_inclusion(&node, &arguments["receipt"], None)?;
    let caller = audit_pair_inclusion(&node, &caller["receipt"], None)?;
    let call = audit_pair_inclusion(&node, &report["call"], Some(&report["callee"]))?;
    let [caller_bundle, arguments_bundle] = audited_bundles(&report)?;
    check_pair_result(
        &caller_bundle.contract()?,
        &arguments_bundle.contract()?,
        [&caller.contract_state, &arguments.contract_state],
        &call,
        &report["result"],
    )
}

fn pair_state(cell: base_crypto::fab::AlignedValue, entrypoint: &str, verifier: &[u8]) -> Vec<u8> {
    use onchain_runtime::state::{ChargedState, ContractOperation, StateValue};
    let mut state = ContractState::<Db> {
        data: ChargedState::new(StateValue::Array(vec![StateValue::from(cell)].into())),
        ..Default::default()
    };
    let operation = ContractOperation::new(Some(native_decode(verifier).unwrap()), None);
    let entrypoint = EntryPointBuf(entrypoint.as_bytes().to_vec());
    state.operations = state.operations.insert(entrypoint, operation);
    encode(&state).unwrap()
}

#[test]
fn a_pair_call_must_leave_total_14_and_the_route_of_the_called_contract() -> anyhow::Result<()> {
    use base_crypto::fab::AlignedValue;
    use transient_crypto::curve::Fr;

    let [claim_key, forward_key, other_key] =
        [1, 2, 3].map(crate::bundles::verifier_with_conditions);
    let claim_plan: Plan = serde_json::from_slice(include_bytes!(
        "../../tests/fixtures/witness/321/TypedWitness.PairWitness.claim.impact.json"
    ))?;
    let mut forward_plan: Plan = serde_json::from_slice(include_bytes!(
        "../../tests/fixtures/witness/321/TypedWitness.PairWitness.claim.impact.json"
    ))?;
    forward_plan.state[0].name = "route".into();
    forward_plan.state[0].kind = json!({"cell": "Bytes<32>"});
    let callee = PairContract {
        plan: &claim_plan,
        entrypoint: "claim",
        verifier: &claim_key,
    };
    let caller = PairContract {
        plan: &forward_plan,
        entrypoint: "forward",
        verifier: &forward_key,
    };

    let address = [7u8; 32];
    let total = |value: u8| pair_state(AlignedValue::from(value), "claim", &claim_key);
    let route = |address| {
        let cell = AlignedValue::from(HashOutput(address));
        pair_state(cell, "forward", &forward_key)
    };
    let mut call = fixture_receipt(1);
    call.contract_state = route(address);
    call.secondary_states = BTreeMap::from([(hex::encode(address), total(14))]);
    let reported = json!({"total": "14", "route": hex::encode(address)});
    let audit = |deployed: [Vec<u8>; 2], call: &FinalizedReceipt, reported: &Json| {
        let deployed = [deployed[0].as_slice(), deployed[1].as_slice()];
        check_pair_result(&caller, &callee, deployed, call, reported)
    };
    let check = |deployed, call: &FinalizedReceipt| audit(deployed, call, &reported);
    let deployed = || [route(address), total(0)];
    check(deployed(), &call)?;
    for (field, value) in [("total", json!("13")), ("route", json!("08".repeat(32)))] {
        let mut changed = reported.clone();
        changed[field] = value;
        refused_in(
            field,
            audit(deployed(), &call, &changed),
            "reported result differs from the finalized states",
        );
    }

    let wrong_cells = "wrong finalized pair state cells";
    let wrong_key = "installed V4 verifier differs from authenticated bundle";
    let field_form = pair_state(crate::field_value(Fr::from(14u64)), "claim", &claim_key);
    let other_contract = pair_state(AlignedValue::from(14u8), "claim", &other_key);
    for (case, state, reason) in [
        ("total 13", total(13), wrong_cells),
        ("total as a field", field_form, wrong_cells),
        ("other contract with total 14", other_contract, wrong_key),
        (
            "state of the caller",
            route(address),
            "expected entrypoint missing from finalized state",
        ),
        ("no state", Vec::new(), "noctium_localnet_State"),
    ] {
        let mut wrong = call.clone();
        wrong.secondary_states = BTreeMap::from([(hex::encode(address), state)]);
        let reason = format!("claim after the call: {reason}");
        refused_in(case, check(deployed(), &wrong), &reason);
    }

    let mut rerouted = call.clone();
    rerouted.contract_state = route([8; 32]);
    refused(
        check(deployed(), &rerouted),
        &format!("forward after the call: {wrong_cells}"),
    );
    refused(
        check([route([8; 32]), total(0)], &call),
        &format!("forward after its deployment: {wrong_cells}"),
    );
    refused(
        check([route(address), total(1)], &call),
        &format!("claim after its deployment: {wrong_cells}"),
    );

    let mut other_authority: ContractState<Db> = native_decode(&total(14))?;
    other_authority.maintenance_authority.counter += 1;
    let mut wrong = call.clone();
    wrong.secondary_states = BTreeMap::from([(hex::encode(address), encode(&other_authority)?)]);
    refused(
        check(deployed(), &wrong),
        "the call changed claim outside its cells",
    );

    for addresses in [vec![], vec![address, [8; 32]]] {
        wrong.secondary_states = addresses
            .iter()
            .map(|address| (hex::encode(address), total(14)))
            .collect();
        refused(check(deployed(), &wrong), "expected one called contract");
    }
    Ok(())
}

#[test]
fn verify_pair_public_inclusion_rejects_crossed_ids() -> anyhow::Result<()> {
    let receipt = fixture_receipt(1);
    let mut report = json!({
        "transactionId": receipt.transaction_id, "intentId": receipt.intent_id,
        "contractAddress": receipt.contract_address, "event": receipt.event,
        "height": receipt.height.to_string(), "blockHash": receipt.block_hash,
        "extrinsicIndex": receipt.extrinsic_index, "extrinsicHash": receipt.extrinsic_hash,
        "finalizedHeight": receipt.finalized_height.to_string()
    });
    check_public_inclusion(&report, &receipt)?;
    for key in [
        "transactionId",
        "intentId",
        "contractAddress",
        "blockHash",
        "extrinsicHash",
    ] {
        let original = report[key].take();
        report[key] = json!("ef".repeat(32));
        refused_in(
            format_args!("{key}"),
            check_public_inclusion(&report, &receipt),
            "cold observation differs from reported inclusion",
        );
        report[key] = original;
    }
    report["finalizedHeight"] = json!((receipt.finalized_height + 1).to_string());
    refused(
        check_public_inclusion(&report, &receipt),
        "cold observation differs from reported inclusion",
    );
    Ok(())
}
