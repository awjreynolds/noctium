use anyhow::{Context, Result};
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Plan, PreparationCursor, PreparationStep, check, create_state, prepare, zkir::IrSource,
};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

fn open(entry: &str, suffix: &str) -> Result<File> {
    let path = PathBuf::from(env::var("NOCTIUM_MAP_KEYS_DIR")?)
        .join(format!("KeyCollections.{entry}.{suffix}"));
    File::open(&path).with_context(|| path.display().to_string())
}

fn inputs(text: &str, bytes: &[u8]) -> BTreeMap<String, Json> {
    serde_json::from_value(json!({"text":{"kind":"opaqueString","value":text},"binary":{"kind":"opaqueBytes","values":bytes},"point":{"kind":"jubjubPoint","x":"0","y":"1"},"scalar":{"kind":"jubjubScalar","value":"7"},"amount":"13"})).unwrap()
}

#[test]
#[ignore = "requires fresh OpaqueMapKeys artifacts in NOCTIUM_MAP_KEYS_DIR"]
fn typed_map_keys_match_the_emitted_circuit() -> Result<()> {
    for entry in ["flat", "paths", "sets", "mixed"] {
        let plan: Plan = serde_json::from_reader(open(entry, "impact.json")?)?;
        let config = plan
            .state
            .iter()
            .map(|decl| (decl.name.clone(), json!([])))
            .collect();
        let empty = create_state(&plan, &config).context(entry)?;
        let circuit = IrSource::load(open(entry, "zkir")?)?;
        let mut before = empty.clone();
        for (index, (text, bytes)) in [
            ("", vec![]),
            ("é", vec![195, 169]),
            ("a", vec![97]),
            ("a", vec![97, 1]),
        ]
        .into_iter()
        .enumerate()
        {
            let call = prepare(
                &plan,
                &inputs(text, &bytes),
                &before,
                &INITIAL_PARAMETERS,
                Default::default(),
            )
            .context(entry)?;
            check(&call, &circuit).context(entry)?;
            let returned = call.returns_json();
            assert_eq!(returned["present"], true, "{entry}");
            if entry != "sets" {
                assert_eq!(returned["stored"], "13", "{entry}");
            }
            if entry == "paths" {
                assert_eq!(returned["second"], "13");
            }
            if entry == "sets" {
                use onchain_runtime::state::StateValue;
                let mut staged = PreparationCursor::new(
                    &plan,
                    &BTreeMap::new(),
                    &before,
                    &INITIAL_PARAMETERS,
                    Default::default(),
                )?;
                staged.supply_inputs(&inputs(text, &bytes))?;
                while let PreparationStep::Operation { .. } = staged.step()? {}
                let staged = staged.finish()?;
                check(&staged, &circuit)?;
                assert_eq!(staged.after.state.get_ref(), call.after.state.get_ref());
                let StateValue::Array(root) = call.after.state.get_ref() else {
                    anyhow::bail!("expected state array")
                };
                let slot = plan
                    .state
                    .iter()
                    .position(|decl| decl.name == "groups")
                    .context("missing groups")?;
                let StateValue::Map(groups) = root.get(slot).context("missing group map")? else {
                    anyhow::bail!("expected group map")
                };
                assert_eq!(
                    groups.size() as usize,
                    index + 1,
                    "binary parent keys collided"
                );
            }
            if entry == "flat" || entry == "mixed" {
                assert_eq!(call.after.state.get_ref(), empty.get_ref());
            }
            before = call.after.state;
        }
    }
    Ok(())
}

#[path = "common/refusal.rs"]
mod refusal;

#[test]
#[ignore = "requires fresh OpaqueMapKeys artifacts in NOCTIUM_MAP_KEYS_DIR"]
fn key_projections_require_canonical_bytes_and_ordered_coordinates() -> Result<()> {
    let source: Json = serde_json::from_reader(open("flat", "impact.json")?)?;
    let plan: Plan = serde_json::from_value(source.clone())?;
    let config = plan
        .state
        .iter()
        .map(|decl| (decl.name.clone(), json!([])))
        .collect();
    let state = create_state(&plan, &config)?;
    let call = |text, bytes: &[u8]| {
        prepare(
            &plan,
            &inputs(text, bytes),
            &state,
            &INITIAL_PARAMETERS,
            Default::default(),
        )
    };
    refusal::refused(call("a\0", &[97]), "opaque string has trailing zero bytes");
    refusal::refused(call("a", &[97, 0]), "binary key has trailing zero bytes");
    let mut staged = PreparationCursor::new(
        &plan,
        &BTreeMap::new(),
        &state,
        &INITIAL_PARAMETERS,
        Default::default(),
    )?;
    refusal::refused(
        staged.supply_inputs(&inputs("a", &[97, 0])),
        "binary key has trailing zero bytes",
    );
    staged.supply_inputs(&inputs("a", &[97]))?;
    let mut wrong = plan.clone();
    wrong.opaque_bytes_codec = Some("suffix-01-v1".into());
    refusal::refused(
        create_state(&wrong, &config),
        "binary key requires compact-key-v1",
    );
    for wrong in [json!({"name":"other","tag":"reference"}), json!(null)] {
        let mut altered = source.clone();
        let push = altered["operations"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|op| op["alignment"] == "nativeFields")
            .context("missing point push")?;
        if wrong.is_null() {
            push["expressions"].as_array_mut().unwrap().reverse();
        } else {
            push["expressions"][1]["point"] = wrong;
        }
        refusal::refused(
            serde_json::from_value::<Plan>(altered),
            "expected ordered coordinates of one Jubjub point",
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh OpaqueMapKeys artifacts in NOCTIUM_MAP_KEYS_DIR"]
fn typed_coin_keys_require_an_existing_parent_and_an_unused_leaf() -> Result<()> {
    use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
    use onchain_runtime::state::{ChargedState, StateValue};
    let dir = PathBuf::from(env::var("NOCTIUM_MAP_KEYS_DIR")?);
    let plan: Plan =
        serde_json::from_reader(File::open(dir.join("KeyCoins.deposit.impact.json"))?)?;
    let circuit = IrSource::load(File::open(dir.join("KeyCoins.deposit.zkir"))?)?;
    let empty = create_state(
        &plan,
        &plan
            .state
            .iter()
            .map(|decl| (decl.name.clone(), json!([])))
            .collect(),
    )?;
    let mut args = inputs("é", &[97, 1]);
    args.remove("amount");
    for (name, byte) in [("offered_nonce", 2), ("offered_color", 0)] {
        args.insert(name.into(), json!({"kind":"bytes","values":vec![byte;32]}));
    }
    args.insert("offered_value".into(), json!("5"));
    let call = |state| prepare(&plan, &args, state, &INITIAL_PARAMETERS, Default::default());
    refusal::refused(call(&empty), "native map membership query rejected");
    let StateValue::Array(root) = empty.get_ref() else {
        anyhow::bail!("missing root")
    };
    let text = AlignedValue::new(
        FabValue(vec![ValueAtom("é".as_bytes().to_vec())]),
        Alignment::singleton(AlignmentAtom::Compress),
    )
    .context("text atom")?;
    let parent = StateValue::Map(
        [(text, StateValue::Map(Default::default()))]
            .into_iter()
            .collect(),
    );
    let funded = ChargedState::new(StateValue::Array(
        root.insert(3, parent).context("parent slot")?,
    ));
    let saved = call(&funded)?;
    check(&saved, &circuit)?;
    let duplicate = call(&saved.after.state)?;
    refusal::refused(
        check(&duplicate, &circuit),
        "native circuit assertion or preimage check failed",
    );
    Ok(())
}
