// Rebuild public references from node bytes in a fresh process.
fn check_public_inclusion(row: &Json, seen: &FinalizedReceipt) -> anyhow::Result<()> {
    ensure!(
        row["transactionId"] == seen.transaction_id
            && row["intentId"] == seen.intent_id
            && row["contractAddress"] == seen.contract_address
            && row["event"] == json!(seen.event)
            && row["height"] == seen.height.to_string()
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

fn audit_pair_inclusion(node: &Node, row: &Json, secondary: Option<&Json>) -> anyhow::Result<()> {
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
    check_public_inclusion(row, &seen)
}

#[test]
#[ignore = "requires the disposable pair node after funded composition"]
fn sdk_pair_cold_audit() -> anyhow::Result<()> {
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
    ensure!(
        node.runtime_fingerprint() == (RUNTIME_CODE.into(), RUNTIME_METADATA.into()),
        "runtime"
    );
    let [arguments, caller] = report["deployments"]
        .as_array()
        .context("deployments")?
        .as_slice()
    else {
        anyhow::bail!("expected both deployments");
    };
    audit_pair_inclusion(&node, &arguments["receipt"], None)?;
    audit_pair_inclusion(&node, &caller["receipt"], None)?;
    audit_pair_inclusion(&node, &report["call"], Some(&report["callee"]))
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
        assert!(check_public_inclusion(&report, &receipt).is_err(), "{key}");
        report[key] = original;
    }
    report["finalizedHeight"] = json!((receipt.finalized_height + 1).to_string());
    assert!(check_public_inclusion(&report, &receipt).is_err());
    Ok(())
}
