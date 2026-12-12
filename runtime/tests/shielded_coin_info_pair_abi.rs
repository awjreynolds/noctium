#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    prepare,
    zkir::IrSource,
};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};

const UNQUALIFIED: &str = "UnqualifiedShieldedCoinInfoEcho.UnqualifiedShieldedCoinInfoEcho.echo";
const QUALIFIED: &str = "QualifiedShieldedCoinInfoWireFixture.echo";
const AMOUNT_MAX: &str = "340282366920938463463374607431768211455";
const INDEX_MAX: &str = "18446744073709551615";

fn coin(nonce: &[u8], color: &[u8], value: &str, index: Option<&str>) -> Json {
    let mut fields = vec![
        json!({"name":"nonce", "value":{"kind":"bytes", "values":nonce}}),
        json!({"name":"color", "value":{"kind":"bytes", "values":color}}),
        json!({"name":"value", "value":{"kind":"uint", "maximum":AMOUNT_MAX, "value":value}}),
    ];
    let id = if let Some(index) = index {
        fields.push(json!({"name":"mt_index", "value":{
            "kind":"uint", "maximum":INDEX_MAX, "value":index
        }}));
        "Noctium.Midnight.QualifiedShieldedCoinInfo"
    } else {
        "Noctium.Midnight.ShieldedCoinInfo"
    };
    json!({"kind":"struct", "id":id, "fields":fields})
}

fn session(control: &Json, value: Json) -> Result<Session> {
    let binding = control["binding"].as_str().unwrap();
    let pin = hex::encode(Sha256::digest(binding.as_bytes()));
    Ok(Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([("coin".into(), value)]),
        Context {
            protocol_version: 1,
            namespace: "noctium".into(),
            base_revision: "r0".into(),
            attempt_id: "b".repeat(64),
            capabilities: vec![Capability {
                id: "commit".into(),
                namespace: "noctium".into(),
                key_prefix: "noctium/".into(),
                operations: vec![host::CAS.into()],
            }],
            operations: vec![],
            providers: vec![],
            commit_capability: "commit".into(),
            limits: Limits::default(),
        },
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "echo".into(),
        }),
    )?)
}

struct Fixture {
    control: Json,
    binding: Json,
    plan: Plan,
    relation: IrSource,
}

fn fixture(directory: &PathBuf, stem: &str) -> Result<Fixture> {
    let read = |suffix: &str| directory.join(format!("{stem}.{suffix}"));
    let control: Json = serde_json::from_reader(fs::File::open(read("witness.control.json"))?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    let plan: Plan = serde_json::from_reader(fs::File::open(read("impact.json"))?)?;
    let relation = IrSource::load(fs::File::open(read("zkir"))?)?;
    assert_eq!(binding["target"]["entrypoint"], "echo");
    assert_eq!(control["inputs"][0]["name"], "coin");
    assert_eq!(control["inputs"][0]["visibility"], "public");
    Ok(Fixture {
        control,
        binding,
        plan,
        relation,
    })
}

fn check_case(fixture: &Fixture, value: Json) -> Result<()> {
    let mut source = session(&fixture.control, value.clone())?;
    assert_eq!(source.advance()?["status"], "completed");
    let completion = source.private_completion(&fixture.binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
    let initial = create_state(&fixture.plan, &BTreeMap::new())?;
    let execution = prepare(
        &fixture.plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    check(&execution, &fixture.relation)?;
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([("echoed".into(), value)])
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh unqualified and qualified outputs plus pinned Compact data in NOCTIUM_COIN_PAIR_ABI_DIR"]
fn shielded_coin_codecs_keep_distinct_shapes_and_bounds() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_COIN_PAIR_ABI_DIR")?);
    let reference: Json = serde_json::from_reader(fs::File::open(directory.join("compact.json"))?)?;
    assert!(
        reference["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.36.1 (7fa3a117c")
    );
    assert_eq!(reference["values"], json!(["0", AMOUNT_MAX]));
    assert_eq!(reference["qualifiedIndexValues"], json!(["0", INDEX_MAX]));

    let unqualified = fixture(&directory.join("unqualified"), UNQUALIFIED)?;
    let qualified = fixture(&directory.join("qualified"), QUALIFIED)?;
    for (item, names, count, final_name) in [
        (
            &unqualified,
            vec!["nonce", "color", "value"],
            65,
            "coin.value",
        ),
        (
            &qualified,
            vec!["nonce", "color", "value", "mt_index"],
            66,
            "coin.mt_index",
        ),
    ] {
        assert_eq!(item.plan.return_views.len(), 1);
        assert_eq!(item.plan.return_views[0].name, "echoed");
        assert_eq!(
            item.plan.return_views[0].schema["layout"]["fields"]
                .as_array()
                .unwrap()
                .iter()
                .map(|field| field["name"].as_str().unwrap())
                .collect::<Vec<_>>(),
            names
        );
        assert_eq!(item.plan.circuit.inputs.len(), count);
        assert_eq!(item.plan.circuit.inputs.last().unwrap().name, final_name);
    }

    let nonce: Vec<u8> = (1..=32).collect();
    let color: Vec<u8> = (224..=255).rev().collect();
    for (value, index) in [("0", "0"), (AMOUNT_MAX, INDEX_MAX)] {
        let plain = coin(&nonce, &color, value, None);
        let indexed = coin(&nonce, &color, value, Some(index));
        check_case(&unqualified, plain)?;
        check_case(&qualified, indexed.clone())?;
        assert!(session(&unqualified.control, indexed).is_err());
    }
    let mut wrong_id = coin(&nonce, &color, "0", None);
    wrong_id["id"] = json!("Noctium.Midnight.QualifiedShieldedCoinInfo");
    let mut reordered = coin(&nonce, &color, "0", None);
    reordered["fields"].as_array_mut().unwrap().swap(0, 1);
    let mut extra_index = coin(&nonce, &color, "0", Some("0"));
    extra_index["id"] = json!("Noctium.Midnight.ShieldedCoinInfo");
    for malformed in [
        wrong_id,
        reordered,
        extra_index,
        coin(&nonce, &color[..31], "0", None),
    ] {
        assert!(session(&unqualified.control, malformed).is_err());
    }
    let mut wrong_qualified_id = coin(&nonce, &color, "0", Some("0"));
    wrong_qualified_id["id"] = json!("Noctium.Midnight.ShieldedCoinInfo");
    let mut reordered_qualified = coin(&nonce, &color, "0", Some("0"));
    reordered_qualified["fields"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    let mut missing_index = coin(&nonce, &color, "0", None);
    missing_index["id"] = json!("Noctium.Midnight.QualifiedShieldedCoinInfo");
    for malformed in [
        wrong_qualified_id,
        reordered_qualified,
        missing_index,
        coin(&nonce[..31], &color, "0", Some("0")),
    ] {
        assert!(session(&qualified.control, malformed).is_err());
    }
    assert!(session(&unqualified.control, coin(&nonce[..31], &color, "0", None)).is_err());
    assert!(
        session(
            &qualified.control,
            coin(&nonce, &color[..31], "0", Some("0"))
        )
        .is_err()
    );
    assert!(
        session(
            &unqualified.control,
            coin(
                &nonce,
                &color,
                "340282366920938463463374607431768211456",
                None
            )
        )
        .is_err()
    );
    assert!(
        session(
            &qualified.control,
            coin(
                &nonce,
                &color,
                "340282366920938463463374607431768211456",
                Some("0")
            )
        )
        .is_err()
    );
    assert!(
        session(
            &qualified.control,
            coin(&nonce, &color, "0", Some("18446744073709551616"))
        )
        .is_err()
    );
    Ok(())
}
