use super::*;

fn block(node: &Node, hash: &str) -> Result<Json> {
    let body = node
        .rpc
        .call("chain_getBlock", json!([format!("0x{hash}")]))?;
    let header = &body["block"]["header"];
    let extrinsics = body["block"]["extrinsics"]
        .as_array()
        .context("extrinsics")?;
    let (time, _) = node.transactions(extrinsics, None, false)?;
    for raw in extrinsics {
        let Some(call) = node.metadata.call_value(&hex_bytes(raw)?)? else {
            continue;
        };
        let (pallet, values) = variant(&call)?;
        if pallet == "Timestamp" {
            let nested = values.values().next().context("timestamp call")?;
            let millis = crate::localnet::metadata::field(nested, "now")
                .and_then(ScaleValue::as_u128)
                .context("timestamp milliseconds")?;
            return Ok(json!({"hash":hash,"header":header,"time":time.to_secs(),
                "timestamp":raw,"millis":u64::try_from(millis)?}));
        }
    }
    anyhow::bail!("no timestamp")
}

fn best(node: &Node) -> Result<Json> {
    let hash = hash_text(&node.rpc.call("chain_getBlockHash", json!([]))?)?;
    block(node, &hash)
}

fn seconds(block: &Json) -> Result<u64> {
    block["time"].as_u64().context("missing block time")
}

fn wait_until(node: &Node, time: u64) -> Result<Snapshot> {
    let start = Instant::now();
    loop {
        let snapshot = node.sync()?;
        if snapshot.block.tblock.to_secs() >= time && seconds(&best(node)?)? >= time {
            return Ok(snapshot);
        }
        ensure!(
            start.elapsed().as_secs() < 1500,
            "finality did not reach deadline"
        );
        std::thread::sleep(Duration::from_secs(4));
    }
}

async fn bind(
    wallet: &FundedLedgerTest,
    prepared: &Prepared,
    relation: &Relation,
    snapshot: &Snapshot,
) -> Result<BoundTransaction> {
    let proved = prove(prepared, relation, &snapshot.state.parameters).await?;
    if proved.calls().next().is_none() {
        return wallet.bind(&proved, TestFunding::Ordinary).await;
    }
    let node = &wallet.node;
    let policy = &node.policy;
    let funding = DevelopmentFunding::new(
        node,
        &wallet.dust,
        &wallet.dust_parameters,
        FeePolicy {
            max_dust: policy.max_dust,
            margin_blocks: 3,
            max_spends: 8,
        },
        StdRng::from_entropy(),
    );
    let signer = ExplicitSeal::new(
        |_: &UnsealedTransaction, proposed: &NetworkPolicy| proposed == policy,
        StdRng::from_entropy(),
    );
    Ok(BoundTransaction::prepare_proved_call(
        &proved,
        CallOrigin::from_snapshot(&proved, &snapshot.state)?,
        policy.clone(),
        node,
        &funding,
        &signer,
    )
    .await?)
}

fn check_quiet_blocks(node: &Node, first: u64, last: u64) -> Result<()> {
    for height in first..=last {
        let hash = node.rpc.call("chain_getBlockHash", json!([height]))?;
        let body = node.rpc.call("chain_getBlock", json!([hash]))?;
        let extrinsics = body["block"]["extrinsics"]
            .as_array()
            .context("extrinsics")?;
        let (_, txs) = node.transactions(extrinsics, None, false)?;
        ensure!(
            !txs.iter()
                .any(|tx| matches!(tx, ReplayTransaction::Native(_))),
            "unexpected user transaction during refusal at {height}"
        );
    }
    Ok(())
}

fn refuse(
    node: &Node,
    bound: &BoundTransaction,
    deadline: u64,
    delay: bool,
    row: &mut Json,
) -> Result<Vec<u8>> {
    let before = if delay {
        wait_until(node, deadline)?
    } else {
        node.sync()?
    };
    let transaction: SealedTransaction = native_decode(bound.bytes())?;
    let cause = verify::refusal(&transaction, &before, delay, deadline)?;
    let state = node.contract_state_at(bound.contract_address(), &before.finalized_hash)?;
    let tip = best(node)?;
    let response = node_refusals::submit_bytes(node, bound.bytes());
    let error = &response["error"];
    ensure!(response.get("result").is_none(), "node accepted {response}");
    if delay {
        ensure!(
            error["code"] == 1010 && error["data"] == "Custom error: 104",
            "unexpected delay code: {error}"
        );
    } else {
        ensure!(
            error["code"] == 1012
                && error["message"]
                    .as_str()
                    .is_some_and(|m| m.to_lowercase().contains("banned"))
                && error["data"].is_null(),
            "expected the pool to ban the duplicate: {error}"
        );
    }
    let through = seconds(&best(node)?)? + 12;
    let after = wait_until(node, through)?;
    check_quiet_blocks(node, before.height + 1, after.height)?;
    ensure!(
        state == node.contract_state_at(bound.contract_address(), &after.finalized_hash)?,
        "refusal changed state"
    );
    row["submitted"] = tip;
    row["refusal"] = json!({"before":block(node, &before.finalized_hash)?, "through":through,
        "error":error,"cause":cause});
    row["finalized"] = block(node, &after.finalized_hash)?;
    Ok(state)
}

async fn accept(
    wallet: &FundedLedgerTest,
    step: &Step,
    bound: &BoundTransaction,
    row: &mut Json,
) -> Result<Vec<u8>> {
    let node = &wallet.node;
    let receipt = wallet.submit_and_finalize(bound).await?;
    let logs = finalized_contract_logs(node, bound, &receipt)?;
    row["event"] = verify::event(step, bound.contract_address(), &logs)?;
    row["inclusion"] = block(node, &receipt.block_hash)?;
    row["finalized"] = block(node, &receipt.finalized_hash)?;
    row["receipt"] = serde_json::to_value(&receipt)?;
    let raw: FinalizedReceipt = serde_json::from_value(row["receipt"].clone())?;
    let reference = PublicTransactionReference::from_bytes(
        node.policy.clone(),
        &hex_bytes(&row["sealed"]["transaction"])?,
        bound.after_height(),
        &raw.contract_state,
    )?;
    reference.check_receipt(&raw)?;
    let mut observed = node
        .observe_public_reference(&reference)?
        .context("not finalized")?;
    observed.finalized_height = raw.finalized_height;
    observed.finalized_hash.clone_from(&raw.finalized_hash);
    ensure!(observed == raw, "receipt differs from canonical inclusion");
    Ok(raw.contract_state)
}

async fn run(wallet: &FundedLedgerTest, all: &Relations) -> Result<Json> {
    let node = &wallet.node;
    node.check_development_runtime()?;
    node.sync()?;
    let start = best(node)?;
    let deadline = seconds(&start)? + 1200;
    let mut states = BTreeMap::new();
    let mut rows = Vec::new();
    let mut mint = None;
    let mut timed = true;
    for mut step in steps(deadline)? {
        println!("usual network: {}", step.id);
        let snapshot = node.sync()?;
        let lane = states.get(&step.lane);
        let relation = relation(all, &step);
        let client = client::Client::start(&mut step, relation, lane, true)?;
        let (bound, host, expected) = if step.id == "R.replay" {
            mint.take().context("missing sealed mint")?
        } else {
            let prepared = prepare(
                all,
                &step,
                lane,
                &snapshot.state.parameters,
                &snapshot.block,
            )?;
            let bound = bind(wallet, &prepared, relation, &snapshot).await?;
            ensure!(
                encode(&prepared.after)? == bound.expected_state(),
                "wrong predicted state"
            );
            (bound, prepared.host, prepared.after)
        };
        let sealed = verify::sealed(node, &step, &bound, &host, &snapshot)?;
        let tip = best(node)?;
        if timed {
            ensure!(
                seconds(&tip)? + 49 < deadline,
                "deadline too close, restart on a fresh node"
            );
        }
        let mut row = json!({"id":step.id,"proof":block(node,&snapshot.finalized_hash)?,
            "parameters":hex::encode(encode(&*snapshot.state.parameters)?),
            "sealed":sealed,"ready":tip,"submitted":tip,"host":host});
        let delay = step.id == "R.delay";
        let bytes = if delay || step.id == "R.replay" {
            timed = false;
            refuse(node, &bound, deadline, delay, &mut row)?
        } else {
            accept(wallet, &step, &bound, &mut row).await?
        };
        let state: ContractState<Db> = native_decode(&bytes)?;
        ensure!(encode(&state)? == bytes, "noncanonical state");
        verify::state(&relation.plan, &step, &state)?;
        if !delay {
            ensure!(state == expected, "installed state or operations differ");
        }
        let address = ContractAddress(HashOutput(
            hex::decode(bound.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("address"))?,
        ));
        states.insert(step.lane.clone(), (address, state.clone()));
        row["state"] = serde_json::to_value(crate::ledger_fields(&relation.plan, &state.data)?)?;
        row["stateSha256"] = json!(hex::encode(sha2::Sha256::digest(&bytes)));
        if let Some(client) = client {
            row["client"] = client.finish(
                &row["receipt"],
                &step,
                relation,
                &states[&step.lane],
                &snapshot.state.parameters,
            )?;
        }
        if step.id == "M.mint" {
            mint = Some((bound, host, expected));
        }
        rows.push(row);
    }
    Ok(json!({"start":start,"deadline":deadline,"rows":rows,"materials":materials(all)?}))
}

#[test]
#[ignore = "requires the pinned disposable development node and fresh usual contracts"]
fn network() -> Result<()> {
    block_on(async {
        let cache = cache()?;
        let all = relations(&cache).await?;
        let wallet = FundedLedgerTest::connect(&live_endpoint()?, &cache).await?;
        let record = run(&wallet, &all).await?;
        fs::write(root()?.join("capture.json"), serde_json::to_vec(&record)?)?;
        Ok(())
    })
}
