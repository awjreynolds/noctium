//! Read-only qualification against a second node started from the retained archive.
//! No wallet, signing key, proving cache or submission path participates in replay.
use super::*;
use crate::{
    lifecycle::Phase,
    localnet::{PartialReplay, hash_text, journal::DirectoryJournal, native_bytes},
};
use std::os::unix::fs::PermissionsExt;

const STEPS: [&str; 4] = ["deployment", "initialization", "first-call", "second-call"];

fn private_directory(path: &Path) -> Result<()> {
    let metadata = fs::symlink_metadata(path)?;
    ensure!(
        metadata.is_dir() && metadata.permissions().mode() & 0o077 == 0,
        "expected a private regular directory"
    );
    Ok(())
}

fn evidence_root() -> Result<PathBuf> {
    let project = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .context("missing project root")?
        .canonicalize()?;
    let experiments = project.join("build/experiments");
    let root = project
        .join(env::var_os("NOCTIUM_RECEIPT_REPLAY_DIR").context("missing replay directory")?);
    ensure!(
        root.parent() == Some(experiments.as_path()) && root.canonicalize()? == root,
        "expected a direct child of this worktree's build/experiments"
    );
    private_directory(&root)?;
    private_directory(&root.join("journal"))?;
    Ok(root)
}

fn record(directory: &Path, name: &str) -> Result<Value> {
    let bytes = read_private_replay_artifact(directory, name, 1024 * 1024)?;
    Ok(serde_json::from_slice(&bytes)?)
}

fn hash(value: &Value) -> Result<[u8; 32]> {
    let mut bytes = [0; 32];
    hex::decode_to_slice(value.as_str().context("missing digest")?, &mut bytes)?;
    Ok(bytes)
}

fn check_state(snapshot: &Snapshot, address: &ContractAddress, expected: &[u8]) -> Result<()> {
    let mut bytes = Vec::new();
    if let Some(contract) = snapshot.state.contract.get(address) {
        serialize::tagged_serialize(&*contract, &mut bytes)?;
    }
    ensure!(bytes == expected, "charged contract state mismatch");
    Ok(())
}

fn replay_step(
    root: &Path,
    node: &Node,
    store: &DirectoryJournal,
    name: &str,
    row: &Value,
    fresh: &Value,
    previous: &[u8],
    previous_height: u64,
) -> Result<FinalizedReceipt> {
    let directory = root.join(name);
    private_directory(&directory)?;
    ensure!(
        &record(&directory, "receipt.json")? == row && row["step"] == name,
        "receipt differs from manifest"
    );
    let read = |file| read_private_replay_artifact(&directory, file, 4 * 1024 * 1024);
    let tx = read("sealed-transaction.bin")?;
    let pre = read("pre-state.bin")?;
    let predicted = read("bound-predicted-state.bin")?;
    let post = read("receipt-state.bin")?;
    ensure!(
        pre == previous && predicted == post,
        "retained states disagree"
    );
    let id = row["transactionId"]
        .as_str()
        .context("missing transaction ID")?;
    let attempt = futures::executor::block_on(SubmissionAttempt::recover(store, id))?;
    let bound = attempt.transaction();
    ensure!(
        attempt.phase()? == Phase::AwaitingCas
            && bound.policy() == &node.policy
            && bound.bytes() == tx
            && bound.expected_state() == predicted,
        "retained transaction or prediction differs from recovered attempt"
    );
    let receipt = node
        .finalized_receipt(&bound)
        .context("ordinary restored receipt RPC")?
        .context("missing finalized transaction")?;
    let (runtime, metadata) = node.runtime_fingerprint();
    ensure!(
        receipt.height > previous_height
            && row["transactionId"] == receipt.transaction_id
            && row["intentId"] == receipt.intent_id
            && row["contractAddress"] == receipt.contract_address
            && row["event"] == json!(receipt.event)
            && row["chain"] == json!(receipt.chain)
            && row["networkPolicy"] == retained_network_policy(&node.policy)
            && row["runtimeCodeHash"] == runtime
            && row["metadataSha256"] == metadata
            && row["inclusion"]
                == json!({
                    "height": receipt.height, "blockHash": receipt.block_hash,
                    "extrinsicIndex": receipt.extrinsic_index, "extrinsicHash": receipt.extrinsic_hash
                }),
        "restored receipt identity differs"
    );
    ensure!(
        replay_identity::check(node, &bound, &receipt, name)? == row["verifiedObservation"],
        "restored action differs"
    );
    // The restored chain may have advanced. Check the original finalized block
    // independently of the new finalized tip used by the receipt observer.
    let height = row["finalization"]["height"]
        .as_u64()
        .context("missing finalization height")?;
    ensure!(
        (receipt.height..=receipt.finalized_height).contains(&height)
            && row["finalization"]["blockHash"]
                == hash_text(&node.rpc.call("chain_getBlockHash", json!([height]))?)?,
        "recorded finalized block missing from restored chain"
    );
    let address = ContractAddress(HashOutput(hash(&row["contractAddress"])?));
    let parent_hash = hash_text(
        &node
            .rpc
            .call("chain_getBlockHash", json!([receipt.height - 1]))?,
    )?;
    let mut cache = node.cache.borrow_mut();
    let parent = node
        .replay_to(&parent_hash, &mut cache, None)
        .context("replay to inclusion parent")?;
    ensure!(parent.height + 1 == receipt.height, "wrong parent height");
    check_state(&parent, &address, &pre).context("pre-state at inclusion parent")?;

    // PartialReplay in full-success mode only records a hit after native apply
    // returns Success for these exact bytes. Empty event logs still count.
    let mut capture = PartialReplay {
        transaction: &tx,
        address,
        partial: false,
        result: None,
        logs: None,
    };
    let mut changed = tx.clone();
    changed[0] ^= 1;
    let mut negative = PartialReplay {
        transaction: &changed,
        address,
        partial: false,
        result: None,
        logs: None,
    };
    let mut control_cache = cache.clone();
    let included = node
        .replay_to(&receipt.block_hash, &mut cache, Some(&mut capture))
        .context("native inclusion replay")?;
    ensure!(
        included.height == receipt.height && capture.logs.is_some(),
        "sealed transaction missing or unsuccessful during native replay"
    );
    check_state(&included, &address, &post).context("post-state at inclusion")?;
    if matches!(name, "first-call" | "second-call") {
        let which = if name == "first-call" {
            "first"
        } else {
            "second"
        };
        let index = fresh[format!("{which}OutputIndex")]
            .as_u64()
            .context("missing leaf")?;
        let commitment = hash(&fresh[format!("{which}OutputCommitment")])?;
        let offer = offer_from_bound(&bound)?;
        let output = offer.outputs.get(0).context("missing sealed output")?;
        ensure!(
            offer.outputs.len() == 1
                && output.coin_com.0.0 == commitment
                && output.contract_address.as_deref() == Some(&address),
            "leaf differs from sealed call output"
        );
        assert_zswap_leaf(&included, index, &commitment, &address)?;
    }
    node.replay_to(&receipt.block_hash, &mut control_cache, Some(&mut negative))
        .context("changed-transaction replay control")?;
    ensure!(
        negative.logs.is_none(),
        "changed sealed bytes matched the block"
    );
    Ok(receipt)
}

#[test]
#[ignore = "requires private funded receipts and a restored localnet archive"]
fn replay_retained_fork() -> Result<()> {
    let root = evidence_root()?;
    let manifest = record(&root, "run-manifest.json")?;
    let fresh = record(&root, "fresh-replay.json")?;
    let policy = NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: DEVELOPMENT_GENESIS.into(),
        spec_version: 2_001_100,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    };
    ensure!(
        manifest["chainPolicy"] == retained_network_policy(&policy)
            && manifest["freshReplay"] == fresh,
        "replay metadata mismatch"
    );
    let node = Node::connect(
        &env::var("NOCTIUM_RECEIVE_NODE")?,
        policy,
        Duration::from_secs(15),
        64 * 1024 * 1024,
        100_000,
    )?;
    ensure!(
        node.cache.borrow().is_none()
            && node.rpc.call("system_version", json!([]))? == fresh["nodeSoftwareVersion"],
        "expected cold replay on the recorded node version"
    );
    let store = DirectoryJournal::new(&root.join("journal"), Duration::from_secs(2))
        .map_err(|_| anyhow::anyhow!("open retained journal"))?;
    let rows = manifest["receiptSteps"]
        .as_array()
        .context("missing receipt steps")?;
    ensure!(rows.len() == STEPS.len(), "wrong receipt count");
    let mut previous = Vec::new();
    let mut previous_height = 0;
    for (name, row) in STEPS.into_iter().zip(rows) {
        let receipt = replay_step(
            &root,
            &node,
            &store,
            name,
            row,
            &fresh,
            &previous,
            previous_height,
        )
        .with_context(|| format!("restored replay failed at {name}"))?;
        ensure!(
            fresh["contractAddress"] == receipt.contract_address,
            "contract address changed"
        );
        previous = receipt.contract_state;
        previous_height = receipt.height;
    }
    let last = &rows[STEPS.len() - 1]["finalization"];
    ensure!(
        fresh["finalizedBlockHash"] == last["blockHash"]
            && fresh["finalizedHeight"] == last["height"],
        "final replay target differs from original receipt"
    );
    let target = last["blockHash"].as_str().context("missing final block")?;
    let snapshot = node
        .replay_to(target, &mut node.cache.borrow_mut(), None)
        .context("replay to retained finality")?;
    let address = ContractAddress(HashOutput(hash(&fresh["contractAddress"])?));
    check_state(&snapshot, &address, &previous).context("final charged state")?;
    // replay_to checks the native root against the restored runtime at each
    // requested height. Also bind this root to both original recorded digests.
    let stored = storage::storage::default_storage::<Db>()
        .arena
        .alloc(snapshot.state.clone());
    let root_hash = artifacts::digest(&native_bytes(&stored.as_typed_key())?);
    let mut ledger_bytes = Vec::new();
    serialize::tagged_serialize(&snapshot.state, &mut ledger_bytes)?;
    ensure!(
        fresh["nodeLedgerStateRootSha256"] == root_hash
            && fresh["replayedLedgerStateRootSha256"] == root_hash
            && fresh["fullChargedLedgerStateSha256"] == artifacts::digest(&ledger_bytes),
        "restored full state or ledger root differs from capture"
    );
    ensure!(
        fresh["firstOutputIndex"] != fresh["secondOutputIndex"],
        "duplicate leaf index"
    );
    for which in ["first", "second"] {
        let index = fresh[format!("{which}OutputIndex")]
            .as_u64()
            .context("missing output index")?;
        let commitment = hash(&fresh[format!("{which}OutputCommitment")])?;
        assert_zswap_leaf(&snapshot, index, &commitment, &address)
            .with_context(|| format!("{which} output"))?;
    }
    Ok(())
}
