//! Public K9 Rust SDK consumer. This example cannot fund, sign or submit transactions.
use anyhow::{Context, Result, ensure};
use futures::executor::block_on;
use ledger::structure::{ContractAction, ProofVersioned};
use noctium_runtime::{
    artifacts::{self, Role},
    proof::{Error, PreparedProof, TrustedParameters},
};
use rand::rngs::OsRng;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};

const MANIFEST: &str = include_str!("../../scripts/record-pins/private-claim-manifest.sha256");
const SRS: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
const SYNTHETIC: &str = "fbfa0601bb2e7abaf46f0be096407fdbf887ba0ca3c9fdc6d2df58231fe67c80";
const PROFILE: &str = "midnight-ledger-10-zkir-4.0.0-rc.2";
const TTL: u64 = 2_000_000_000;

fn check(root: &Path) -> Result<Value> {
    let bundle_dir = root.join("bundle");
    let bundle = artifacts::verify(&bundle_dir, Some(MANIFEST))?;
    let manifest = fs::read(bundle_dir.join("manifest.json"))?;
    let entries = &bundle.manifest().entries;
    ensure!(bundle.authenticated_manifest_sha256() == Some(MANIFEST));
    ensure!(bundle.manifest().profile == PROFILE);
    let plan: Value = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    ensure!(plan["contractName"] == "PrivateClaim" && plan["entrypoint"] == "claim");
    let parameters = TrustedParameters::from_bytes(&fs::read(root.join("srs"))?, 9, SRS)?;
    let config = fs::read(root.join("synthetic-claim.json"))?;
    ensure!(hex::encode(Sha256::digest(&config)) == SYNTHETIC);

    // Exercise exactly one payload mutation per verification, with the original manifest.
    for role in [Role::VerifierKey, Role::Plan] {
        let mut changed = false;
        let candidate =
            artifacts::verify_memory(&manifest, MANIFEST, entries.len(), |i, expected| {
                let mut data = fs::read(bundle_dir.join(&entries[i].path)).ok()?;
                if data.len() != expected {
                    return None;
                }
                if entries[i].role == role {
                    *data.last_mut()? ^= 1;
                    changed = true;
                }
                Some(data)
            });
        ensure!(changed && matches!(candidate, Err(error) if error.code == "digest_mismatch"));
    }
    bundle.check_keys(&parameters)?;
    let mut invalid: Value = serde_json::from_slice(&config)?;
    ensure!(
        invalid["inputs"]["secret"]
            .as_str()
            .is_some_and(|s| s != "0")
    );
    invalid["inputs"]["secret"] = json!("0");
    ensure!(matches!(
        PreparedProof::from_config(
            &bundle,
            &serde_json::to_vec(&invalid)?,
            &ledger::structure::INITIAL_PARAMETERS,
            TTL,
            &mut OsRng
        ),
        Err(Error::InvalidPrivateInput)
    ));

    let prepared = PreparedProof::from_config(
        &bundle,
        &config,
        &ledger::structure::INITIAL_PARAMETERS,
        TTL,
        &mut OsRng,
    )?;
    ensure!(prepared.k() == 9 && prepared.profile() == PROFILE);
    let deployment = prepared.deployment_intent().context("missing deployment")?;
    ensure!(deployment.actions.iter_deref().count() == 1);
    let Some(ContractAction::Deploy(deployed)) = deployment.actions.iter_deref().next() else {
        anyhow::bail!("unexpected deployment action");
    };
    let mut response = block_on(prepared.local_response(&parameters, 1_048_576, OsRng))?;
    *response.last_mut().context("empty proof")? ^= 1;
    ensure!(matches!(
        block_on(prepared.attach_response(&parameters, &response, 1_048_576)),
        Err(Error::InvalidResponse | Error::InvalidProof)
    ));
    *response.last_mut().context("empty proof")? ^= 1;
    let proved = block_on(prepared.attach_response(&parameters, &response, 1_048_576))?;
    let intent = proved.native();
    ensure!(intent.actions.iter_deref().count() == 1 && intent.ttl.to_secs() == TTL);
    let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
        anyhow::bail!("unexpected proof action");
    };
    ensure!(call.address == deployed.address() && call.entry_point.0 == b"claim");
    ensure!(matches!(&call.proof, ProofVersioned::V4(_)));
    let bytes = proved.public_serialized()?;
    ensure!(!bytes.is_empty());
    Ok(json!({
        "status": "proved", "proofVerified": true, "operation": "PrivateClaim.claim",
        "profile": prepared.profile(), "k": prepared.k(),
        "manifestSha256": MANIFEST, "proofParametersSha256": parameters.sha256(),
        "publicIntentSha256": hex::encode(Sha256::digest(bytes)),
        "wrongSecretRejected": true, "alteredPlanRefused": true, "alteredVerifierRefused": true,
        "funded": false, "submitted": false, "transactionSubmitted": false
    }))
}

fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if let [fixture] = args.as_slice()
        && let Ok(report) = check(Path::new(fixture))
    {
        println!("{report}");
        return;
    }
    eprintln!("PrivateClaim SDK check failed");
    std::process::exit(1);
}
