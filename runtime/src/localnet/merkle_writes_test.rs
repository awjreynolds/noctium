use super::{
    live_contract::{Inputs, LiveContract},
    *,
};
use crate::{Value, field_decimal, merkle::merkle_tree_at};
use anyhow::ensure;
use futures::executor::block_on;
use std::collections::BTreeSet;

const OWNER: [u8; 32] = [7; 32];
const LEAF_HASH: [u8; 32] = [1; 32];
const EMPTY_ROOT: &str = "0";
const APPENDED_ROOT: &str =
    "28130625729914575041647056173685745844593451559868206617144826111893468892246";
const INDEXED_ROOT: &str =
    "17043442761246653451561963191561449650744055284151181557094286140959269003621";
const DEFAULTED_ROOT: &str =
    "16246533595274911424894714064505090489952840905827103507406487792312255667120";
const HASHED_ROOT: &str =
    "35332698429144262538532676547346425564893114610218768908027526706552032186164";
const REPLACED_ORDINARY_ROOT: &str =
    "6588325033714325317921725887758324013125512392507897095599954452679640250190";
const REPLACED_HISTORIC_ROOT: &str =
    "682461127062111409837433339488071708757368666252648971193185595362705323922";

fn leaf(leaf: bool, position: u64) -> Inputs {
    Inputs::from([
        ("owner".into(), json!({"kind":"bytes", "values":OWNER})),
        ("leaf".into(), json!(leaf)),
        ("position".into(), json!(position.to_string())),
        ("enabled".into(), json!(true)),
    ])
}

fn hash(position: u64) -> Inputs {
    Inputs::from([
        (
            "leafHash".into(),
            json!({"kind":"bytes", "values":LEAF_HASH}),
        ),
        ("position".into(), json!(position.to_string())),
    ])
}

fn ensure_trees(
    contract: &LiveContract,
    ordinary: (&str, u64),
    history: &[&str],
) -> anyhow::Result<()> {
    let state = &contract.plan("setup")?.state;
    let tree = merkle_tree_at(state, contract.state(), "ordinary", &[])?;
    let view = tree.view()?;
    ensure!(
        (field_decimal(view.root).as_str(), view.first_free) == ordinary,
        "the ordinary tree has another root or cursor"
    );
    let owner = [Value::Bytes(OWNER.to_vec())];
    let archive = merkle_tree_at(state, contract.state(), "archives", &owner)?;
    let roots = archive
        .historic_roots()?
        .map(|root| Ok(field_decimal(root?)))
        .collect::<anyhow::Result<BTreeSet<_>>>()?;
    let latest = history.last().copied();
    ensure!(
        latest == Some(field_decimal(archive.view()?.root).as_str())
            && roots
                == history
                    .iter()
                    .map(|root| (*root).to_owned())
                    .collect::<BTreeSet<_>>(),
        "the historic tree has another root or history"
    );
    Ok(())
}

#[test]
#[ignore = "requires authenticated NativeTypedMerkleLeaves bundles and the funded node"]
fn each_merkle_write_finalizes_the_compact_root() -> anyhow::Result<()> {
    block_on(async {
        let empty = json!({"ordinary":[], "archives":[]});
        let mut contract = LiveContract::deploy("NOCTIUM_MERKLE_WRITES", &empty).await?;
        contract.call("setup", leaf(false, 0)).await?;
        ensure_trees(&contract, (EMPTY_ROOT, 0), &[EMPTY_ROOT])?;

        contract.call("append", leaf(true, 0)).await?;
        let mut history = vec![EMPTY_ROOT, APPENDED_ROOT];
        ensure_trees(&contract, (APPENDED_ROOT, 1), &history)?;

        contract.call("setIndex", leaf(true, 3)).await?;
        history.push(INDEXED_ROOT);
        ensure_trees(&contract, (INDEXED_ROOT, 4), &history)?;

        contract.call("setDefault", leaf(false, 0)).await?;
        history.push(DEFAULTED_ROOT);
        ensure_trees(&contract, (DEFAULTED_ROOT, 4), &history)?;

        contract.call("setHash", hash(1)).await?;
        ensure_trees(&contract, (HASHED_ROOT, 4), &history)?;

        contract.call("setIndex", leaf(false, 3)).await?;
        history.push(REPLACED_HISTORIC_ROOT);
        ensure_trees(&contract, (REPLACED_ORDINARY_ROOT, 4), &history)?;

        let out_of_range = "MerkleTree insertion index exceeds its capacity";
        contract.refuses("append", leaf(true, 0), "MerkleTree is full")?;
        contract.refuses("setIndex", leaf(true, 4), out_of_range)?;
        contract.refuses("setDefault", leaf(false, 4), out_of_range)?;
        contract.refuses("setHash", hash(4), out_of_range)?;
        contract.report(json!({
            "ordinaryRoots": [
                APPENDED_ROOT,
                INDEXED_ROOT,
                DEFAULTED_ROOT,
                HASHED_ROOT,
                REPLACED_ORDINARY_ROOT,
            ],
            "historicRoots": history,
            "refused": {
                "append to a full tree": "MerkleTree is full",
                "an index at the capacity": out_of_range,
            },
        }))
    })
}
