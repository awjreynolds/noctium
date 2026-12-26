//! Host-side helper for check-private-claim-deployment.py. The controller owns the
//! mandatory exact-byte source audit and externally supplied trust pins.
#[path = "claim_deployment/mod.rs"]
mod claim_deployment;

use anyhow::{Result, anyhow, ensure};
use futures::executor::block_on;
use serde_json::Value as Json;
use std::path::Path;

fn main() {
    let result = (|| -> Result<Json> {
        let args: Vec<_> = std::env::args_os().skip(1).collect();
        ensure!(
            args.len() == 1,
            "usage: audit_claim_deployment REQUEST.json"
        );
        let bytes = claim_deployment::read(Path::new(&args[0]), 65536)?;
        let request =
            serde_json::from_slice(&bytes).map_err(|_| anyhow!("invalid_host_request"))?;
        block_on(claim_deployment::run(request))
    })();
    match result {
        Ok(value) => println!("{value}"),
        Err(error) => {
            eprintln!("deployment_audit_rejected: {error}");
            std::process::exit(1);
        }
    }
}
