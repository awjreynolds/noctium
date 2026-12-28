use anyhow::{Result, ensure};
use noctium_runtime::{
    Plan, constructor::deployment_state, create_state, deployment_audit::encode,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{collections::BTreeMap, io};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    plan: Value,
    arguments: BTreeMap<String, Value>,
    root: String,
    campaign: String,
}

fn initialize(request: Request) -> Result<BTreeMap<String, Value>> {
    ensure!(
        request.plan["contractName"] == "PrivateClaim" && request.plan["entrypoint"] == "claim",
        "wrong claim plan"
    );
    let plan: Plan = serde_json::from_value(request.plan)?;
    let args = request.arguments;
    ensure!(
        args.len() == 2
            && args.get("root") == Some(&json!(request.root))
            && args.get("campaign") == Some(&json!(request.campaign)),
        "claim arguments differ from the call"
    );
    let actual = deployment_state(&plan, &args)?;
    let public = BTreeMap::from([
        ("acceptedRoot".to_owned(), args["root"].clone()),
        ("campaignId".to_owned(), args["campaign"].clone()),
        ("spent".to_owned(), json!([])),
    ]);
    ensure!(
        encode(&actual)? == encode(&create_state(&plan, &public)?)?,
        "public state differs from the claim constructor"
    );
    Ok(public)
}

fn main() -> Result<()> {
    let request = serde_json::from_reader(io::stdin().lock())?;
    serde_json::to_writer(io::stdout().lock(), &initialize(request)?)?;
    Ok(())
}
