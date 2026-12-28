#[path = "common/refusal.rs"]
mod refusal;
use anyhow::{Context, Result, bail};
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Execution, Plan, check, create_state, load_circuit, prepare,
};
use num_bigint::BigUint;
use refusal::refused_in;
use serde_json::{Map, Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

const CASES: &str = include_str!("../../tests/compact/serialization-v0.json");
const STRICT: &str = include_str!("../../tests/strict-deserialize.json");

fn text<'a>(value: &'a Json, key: &str) -> &'a str {
    value[key].as_str().expect("text field")
}

fn items<'a>(value: &'a Json, key: &str) -> &'a [Json] {
    value[key].as_array().expect("list field")
}

fn capitalized(name: &str) -> String {
    name[..1].to_uppercase() + &name[1..]
}

fn entry(ty: &Json) -> String {
    let name = ty["name"].as_str().unwrap_or_default();
    match text(ty, "kind") {
        "uint" => {
            let maximum: BigUint = text(ty, "max").parse().expect("maximum");
            if maximum.bits() > 0 && maximum.count_ones() == maximum.bits() {
                format!("uint{}", maximum.bits())
            } else {
                format!("uintMax{maximum}")
            }
        }
        kind @ ("bytes" | "vector") => format!("{kind}{}", ty["length"]),
        "tuple" => format!("tuple{}", items(ty, "elements").len()),
        "enum" => format!("enum{name}"),
        "struct" if name == "Maybe" && ty["fields"][1][1]["kind"] == "boolean" => {
            "structMaybeBoolean".into()
        }
        "struct" => format!("struct{name}"),
        kind => {
            let mut parts = kind.split('_');
            let first = parts.next().expect("kind").to_owned();
            first + &parts.map(capitalized).collect::<String>()
        }
    }
}

/// A returned value in the notation of the published cases.
fn notation(ty: &Json, value: &Json) -> Result<Json> {
    let inner = value.get("value").unwrap_or(value);
    let elements = |types: &[Json]| -> Result<Json> {
        let values = items(value, "items");
        assert_eq!(values.len(), types.len());
        let converted: Result<Vec<_>> = types
            .iter()
            .zip(values)
            .map(|(ty, value)| notation(ty, value))
            .collect();
        Ok(converted?.into())
    };
    Ok(match text(ty, "kind") {
        "boolean" => inner.as_bool().context("Boolean")?.into(),
        "uint" | "field" | "jubjub_scalar" => inner.as_str().context("number")?.into(),
        "bytes" => hex::encode(serde_json::from_value::<Vec<u8>>(value["values"].clone())?).into(),
        "enum" => text(value, "variant").into(),
        "vector" => {
            let length = ty["length"].as_u64().context("length")?;
            elements(&vec![ty["element"].clone(); usize::try_from(length)?])?
        }
        "tuple" => elements(items(ty, "elements"))?,
        "struct" => {
            let fields = items(value, "fields");
            assert_eq!(fields.len(), items(ty, "fields").len());
            let mut object = Map::new();
            for (declared, field) in items(ty, "fields").iter().zip(fields) {
                assert_eq!(field["name"], declared[0]);
                let converted = notation(&declared[1], &field["value"])?;
                object.insert(text(field, "name").into(), converted);
            }
            object.into()
        }
        kind if kind.ends_with("_base") || kind.ends_with("_scalar") => {
            let name: String = kind.split('_').map(capitalized).collect();
            assert_eq!(text(value, "type"), name);
            let bytes: Vec<u8> = serde_json::from_value(value["bytes"].clone())?;
            BigUint::from_bytes_le(&bytes).to_str_radix(10).into()
        }
        kind => bail!("unknown type {kind}"),
    })
}

struct Codec {
    plan: Plan,
    circuit: CheckedCircuit,
}

impl Codec {
    fn load(root: &std::path::Path, entry: &str) -> Result<Self> {
        let name = format!("SerializationConformance.Codec.{entry}");
        let plan = fs::read(root.join(format!("{name}.impact.json"))).context(name.clone())?;
        Ok(Self {
            plan: serde_json::from_slice(&plan)?,
            circuit: load_circuit(fs::File::open(root.join(format!("{name}.zkir")))?)?,
        })
    }

    fn run(&self, frame: &[u8]) -> Result<Execution> {
        prepare(
            &self.plan,
            &BTreeMap::from([("frame".into(), json!({"kind":"bytes","values":frame}))]),
            &create_state(&self.plan, &BTreeMap::new())?,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    }

    /// The circuit must refuse the frame by itself, without the host's check in front of it.
    fn circuit_refuses(&self, id: &str, frame: &[u8]) -> Result<()> {
        let mut execution = self.run(&vec![0; frame.len()])?;
        check(&execution, &self.circuit)?;
        let transcript = &mut execution.preimage.private_transcript;
        assert_eq!(transcript.len(), frame.len(), "{id}");
        for (slot, byte) in transcript.iter_mut().zip(frame) {
            *slot = Fr::from(u64::from(*byte));
        }
        let Err(error) = execution.preimage.check(self.circuit.as_ir()) else {
            panic!("{id}: the circuit accepted the frame");
        };
        let error = format!("{error:#}");
        assert!(!error.contains("commitment"), "{id}: refused by: {error}");
        Ok(())
    }
}

#[test]
#[ignore = "requires fresh SerializationConformance Lean artifacts"]
fn published_compact_serialization_cases_hold_on_the_host_and_in_the_circuit() -> Result<()> {
    let root = PathBuf::from(std::env::var("NOCTIUM_SERIALIZATION_CONFORMANCE_DIR")?);
    let document: Json = serde_json::from_str(CASES)?;
    assert_eq!(document["major"], 0);
    let cases = items(&document, "cases");
    assert_eq!(cases.len(), 88);
    let strict: Vec<Json> = serde_json::from_str(STRICT)?;
    let mut refused = std::collections::BTreeSet::new();
    let mut round_trips = 0;
    for case in cases {
        let id = text(case, "id");
        let frame = hex::decode(text(case, "bytes"))?;
        let codec = Codec::load(&root, &entry(&case["type"]))?;
        if let Some(error) = case["error"].as_str() {
            let native = case["type"].to_string().contains(r#""kind":"field""#);
            let reason = match error {
                "invalid_value" if !native => "outside declared type",
                "invalid_value" | "version_mismatch" => "helper assertion failed",
                other => bail!("{id}: unknown error {other}"),
            };
            refused_in(id, codec.run(&frame), reason);
            codec.circuit_refuses(id, &frame)?;
            continue;
        }
        if text(case, "operation") == "deserialize" {
            let row = strict
                .iter()
                .find(|row| row["id"] == id)
                .context(id.to_owned())?;
            assert_eq!(text(row, "entry"), entry(&case["type"]), "{id}");
            assert!(refused.insert(id), "{id}");
            refused_in(id, codec.run(&frame), "helper assertion failed");
            codec.circuit_refuses(id, &frame)?;
            println!("refused {id}");
            continue;
        }
        let execution = codec.run(&frame).context(id.to_owned())?;
        check(&execution, &codec.circuit).context(id.to_owned())?;
        let returns = execution.returns_json();
        let value = returns.get("result").or_else(|| returns.get("value"));
        let value = notation(&case["type"], value.context("returned value")?)?;
        assert_eq!(value, case["value"], "{id}");
        let encoding = json!({"kind":"bytes","values":frame});
        assert_eq!(text(case, "operation"), "round_trip", "{id}");
        assert_eq!(returns["encoding"], encoding, "{id}");
        round_trips += 1;
    }
    assert_eq!(round_trips, 52);
    assert_eq!(refused.len(), 17);
    for row in &strict {
        let id = text(row, "id");
        if let Some(bytes) = row["bytes"].as_str() {
            let codec = Codec::load(&root, text(row, "entry"))?;
            let frame = hex::decode(bytes)?;
            let reason = match id {
                "struct/padding" | "tuple/empty-padding" => "unsigned value outside declared type",
                _ => "helper assertion failed",
            };
            refused_in(id, codec.run(&frame), reason);
            codec.circuit_refuses(id, &frame)?;
            assert!(refused.insert(id), "{id}");
        } else {
            assert!(refused.contains(id), "{id}");
        }
    }
    assert_eq!(refused.len(), 21);
    Ok(())
}
