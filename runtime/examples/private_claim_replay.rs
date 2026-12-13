//! Replay one public synthetic claim twice, retaining state only on successful checks.
use anyhow::{Context, Result, ensure};
use noctium_runtime::{
    Plan, canonical_field, check, create_state, field_value, prepare, zkir::IrSource,
};
use onchain_runtime::state::StateValue;
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::PathBuf};

fn main() -> Result<()> {
    let directory = PathBuf::from(
        std::env::args_os()
            .nth(1)
            .context("expected artifact path")?,
    );
    let fixture: Value = serde_json::from_str(include_str!(
        "../../tests/fixtures/private-claim-replay.json"
    ))?;
    let inputs: BTreeMap<String, Value> = serde_json::from_value(fixture["inputs"].clone())?;
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join("PrivateClaim.claim.impact.json"))?)?;
    let ir = IrSource::load(fs::File::open(directory.join("PrivateClaim.claim.zkir"))?)?;
    let nullifier = canonical_field(
        inputs["suppliedNullifier"]
            .as_str()
            .context("missing nullifier")?,
    )?;
    let initial = create_state(
        &plan,
        &BTreeMap::from([
            ("acceptedRoot".into(), inputs["root"].clone()),
            ("campaignId".into(), inputs["campaign"].clone()),
            ("spent".into(), json!([])),
        ]),
    )?;
    let StateValue::Array(frame) = initial.get_ref() else {
        anyhow::bail!("invalid state")
    };
    let mut state = initial.clone();
    let mut rows = Vec::new();
    for _ in 0..2 {
        let before = state.clone();
        let prepared = prepare(
            &plan,
            &inputs,
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        );
        ensure!(state == before, "preparation modified the prior state");
        let accepted = match prepared {
            Ok(execution) => {
                check(&execution, &ir)?;
                // The public echo is in the transcript. There are no call returns.
                ensure!(
                    execution.returns().is_empty()
                        && execution.preimage.public_transcript_outputs.get(2) == Some(&nullifier),
                    "unexpected public result"
                );
                state = execution.after.state.clone();
                true
            }
            Err(error)
                if error.to_string()
                    == "native state transcript rejected (spent nullifier or state mismatch)"
                    && state != initial =>
            {
                false
            }
            Err(error) => return Err(error),
        };
        let StateValue::Array(slots) = state.get_ref() else {
            anyhow::bail!("invalid state shape")
        };
        ensure!(
            slots.get(0) == frame.get(0) && slots.get(1) == frame.get(1) && slots.get(3).is_none(),
            "changed configuration"
        );
        let Some(StateValue::Map(map)) = slots.get(2) else {
            anyhow::bail!("missing spent map")
        };
        let spent = map.get(&field_value(nullifier)).is_some_and(
            |value| matches!(&*value, StateValue::Cell(cell) if **cell == field_value(1u64.into())),
        );
        ensure!(map.size() == usize::from(spent), "unexpected spent entries");
        rows.push(json!({"accepted": accepted, "spent": spent}));
    }
    println!("{}", Value::Array(rows));
    Ok(())
}
