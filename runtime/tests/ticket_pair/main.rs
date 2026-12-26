#![cfg(feature = "localnet")]
//! One booth and one quota contract, certified separately in Lean, on a disposable ledger.
//! `live` deploys them and tries every pairing. `audit` rechecks the retained public record.
//! Run both through `scripts/proofs/replay-ticket-pair.py`.
mod audit;
mod common;
mod live;
#[path = "../common/node_refusal.rs"]
mod node_refusal;
mod owner;

use anyhow::Result;
use futures::executor::block_on;
use std::env;

#[test]
#[ignore = "requires pinned bundles, official parameters and a disposable development node"]
fn live() -> Result<()> {
    block_on(async {
        match env::var(owner::ROLE) {
            Ok(role) => owner::serve(&role).await,
            Err(_) => live::replay().await,
        }
    })
}

#[test]
#[ignore = "requires the public record, the compiled plans and official parameters"]
fn audit() -> Result<()> {
    audit::replay()
}
