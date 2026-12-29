use anyhow::{Context, Result, bail, ensure};
use noctium_runtime::{
    Plan, constructor::deployment_state, create_state, deployment_audit::encode, field_decimal,
};
use onchain_runtime::state::StateValue;
use serde::Deserialize;
use serde_json::{Value, json};
use std::{collections::BTreeMap, io};
use transient_crypto::fab::AlignedValueExt;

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
    let StateValue::Array(slots) = actual.get_ref() else {
        bail!("expected a claim state array");
    };
    ensure!(slots.len() == plan.state.len(), "claim state width");
    let mut public = BTreeMap::new();
    let mut scalars = Vec::new();
    for (index, declaration) in plan.state.iter().enumerate() {
        let slot = slots.get(index).context("missing claim state slot")?;
        let value = match slot {
            StateValue::Cell(cell) if declaration.kind == json!({"cell": "Native"}) => {
                let mut fields = Vec::new();
                cell.value_only_field_repr(&mut fields);
                let [field] = fields.as_slice() else {
                    bail!("expected a single native field");
                };
                let decimal = field_decimal(*field);
                scalars.push(decimal.clone());
                Value::String(decimal)
            }
            StateValue::Map(map) if declaration.kind == json!({"map": ["Native", "Bool"]}) => {
                ensure!(map.is_empty(), "nonempty initial claim map");
                Value::Array(Vec::new())
            }
            _ => bail!("unexpected claim state slot"),
        };
        ensure!(
            public.insert(declaration.name.clone(), value).is_none(),
            "duplicate claim state field"
        );
    }
    ensure!(
        scalars == [request.root, request.campaign],
        "public state differs from the claim constructor"
    );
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
