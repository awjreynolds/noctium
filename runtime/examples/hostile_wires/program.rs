use anyhow::{Context, Result, bail, ensure};
use noctium_runtime::zkir::{
    Identifier, Instruction, Preprocessed, ir::Operand, ir_types::IrValue,
};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use transient_crypto::curve::{Fr, outer::Scalar};

pub type Wires = BTreeMap<String, Vec<Scalar>>;

pub const NATIVE: &str = "Scalar<BLS12-381>";

#[derive(Clone)]
pub struct Row {
    pub json: Json,
    pub op: String,
    pub reads: Vec<String>,
    pub writes: Vec<(String, Kind)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Native,
    Bool,
    Bytes32,
}

impl Kind {
    pub fn ir_type(self) -> Json {
        match self {
            Self::Native => json!(NATIVE),
            Self::Bool => json!("Bool"),
            Self::Bytes32 => json!("Bytes<32>"),
        }
    }

    pub fn witness(self, value: &[Scalar]) -> IrValue {
        match self {
            Self::Native => IrValue::Native(Fr(value[0])),
            Self::Bool => IrValue::Bool(value[0] != Scalar::from(0)),
            Self::Bytes32 => IrValue::Bytes(value.iter().map(|byte| low_byte(*byte)).collect()),
        }
    }
}

pub fn low_byte(value: Scalar) -> u8 {
    Fr(value).as_le_bytes()[0]
}

fn names(value: &Json) -> Vec<String> {
    let items = value
        .as_array()
        .map_or(std::slice::from_ref(value), Vec::as_slice);
    let found = items.iter().filter_map(Json::as_str);
    found
        .filter(|name| name.starts_with('%'))
        .map(str::to_owned)
        .collect()
}

impl Row {
    pub fn new(json: Json) -> Result<Self> {
        let op = json["op"].as_str().context("a row without op")?.to_owned();
        let kind = match op.as_str() {
            "or" => Kind::Bool,
            "persistent_hash" => Kind::Bytes32,
            "load_constant" if json["type"] == "Bool" => Kind::Bool,
            "load_constant" => bail!("a constant of type {}", json["type"]),
            "cond_select"
            | "mul"
            | "add"
            | "test_eq"
            | "not"
            | "encode"
            | "bytes_into_natives"
            | "private_input"
            | "public_input"
            | "constrain_bits"
            | "constrain_to_boolean"
            | "assert"
            | "impact"
            | "output" => Kind::Native,
            other => bail!("no rule for {other}"),
        };
        let (mut reads, mut writes) = (vec![], vec![]);
        for (field, value) in json.as_object().context("a row is an object")? {
            match field.as_str() {
                "output" | "outputs" => writes.extend(names(value).into_iter().map(|n| (n, kind))),
                _ => reads.extend(names(value)),
            }
        }
        Ok(Self {
            json,
            op,
            reads,
            writes,
        })
    }

    pub fn is_input(&self) -> bool {
        self.op.ends_with("_input")
    }

    pub fn operands(&self, field: &str, wires: &Wires) -> Result<Vec<Vec<Scalar>>> {
        let value = &self.json[field];
        let items = value
            .as_array()
            .map_or(std::slice::from_ref(value), Vec::as_slice);
        items.iter().map(|item| read(item, wires)).collect()
    }

    fn native(&self, field: &str, wires: &Wires) -> Result<Scalar> {
        Ok(self.operands(field, wires)?[0][0])
    }

    pub fn results(&self, wires: &Wires) -> Result<Vec<Vec<Scalar>>> {
        let native = |field| self.native(field, wires);
        let one = |value| Ok(vec![vec![value]]);
        match self.op.as_str() {
            "mul" => one(native("a")? * native("b")?),
            "add" => one(native("a")? + native("b")?),
            "not" => one(flag(native("a")? == flag(false))),
            "test_eq" => one(flag(native("a")? == native("b")?)),
            "cond_select" if native("bit")? == flag(false) => self.operands("b", wires),
            "cond_select" => self.operands("a", wires),
            "or" => {
                let bits = self.operands("inputs", wires)?;
                one(flag(bits.iter().any(|bit| bit[0] != flag(false))))
            }
            "encode" => self.operands("input", wires),
            "load_constant" => self.operands("encoding", wires),
            "persistent_hash" => {
                let limbs = self.operands("inputs", wires)?;
                ensure!(limbs.len() == 2, "a hash of {} limbs", limbs.len());
                let mut bytes = Fr(limbs[1][0]).as_le_bytes()[..31].to_vec();
                bytes.push(low_byte(limbs[0][0]));
                let digest = Sha256::digest(&bytes);
                Ok(vec![
                    digest.iter().map(|b| Scalar::from(u64::from(*b))).collect(),
                ])
            }
            "bytes_into_natives" => {
                let bytes = &self.operands("bytes", wires)?[0];
                let base = Scalar::from(256);
                let low = bytes[..31].iter().rev();
                let low = low.fold(Scalar::from(0), |sum, byte| sum * base + byte);
                Ok(vec![vec![low], vec![bytes[31]]])
            }
            _ => Ok(vec![]),
        }
    }
}

pub fn flag(value: bool) -> Scalar {
    Scalar::from(u64::from(value))
}

fn read(item: &Json, wires: &Wires) -> Result<Vec<Scalar>> {
    match serde_json::from_value(item.clone())? {
        Operand::Variable(Identifier(name)) => wires.get(&name).cloned().context(name),
        Operand::Immediate(value) => Ok(vec![value.0]),
    }
}

pub fn rows(circuit: &[u8]) -> Result<Vec<Row>> {
    let mut source: Json = serde_json::from_slice(circuit)?;
    let steps: Vec<Json> = serde_json::from_value(source["instructions"].take())?;
    let mut rows = vec![];
    let mut kinds: BTreeMap<String, Kind> = BTreeMap::new();
    for step in steps {
        let mut row = Row::new(step)?;
        if row.op == "cond_select" {
            let chosen = row.json["a"].as_str().and_then(|name| kinds.get(name));
            row.writes[0].1 = chosen.copied().unwrap_or(Kind::Native);
        }
        kinds.extend(row.writes.iter().cloned());
        rows.push(row);
    }
    Ok(rows)
}

pub fn evaluate(rows: &[Row], chosen: &Wires) -> Result<Wires> {
    let mut wires = Wires::new();
    for row in rows {
        let results = row.results(&wires)?;
        for (index, (name, _)) in row.writes.iter().enumerate() {
            let value = match chosen.get(name) {
                Some(value) => value.clone(),
                None => results
                    .get(index)
                    .context(format!("no value for {name}"))?
                    .clone(),
            };
            wires.insert(name.clone(), value);
        }
    }
    Ok(wires)
}

pub fn public_fields(rows: &[Row], wires: &Wires) -> Result<Vec<Scalar>> {
    let mut fields = vec![];
    for row in rows.iter().filter(|row| row.op == "impact") {
        let active = row.native("guard", wires)? == flag(true);
        for operand in row.operands("inputs", wires)? {
            fields.push(if active { operand[0] } else { flag(false) });
        }
    }
    Ok(fields)
}

pub fn instruction(json: Json) -> Result<Instruction> {
    Ok(serde_json::from_value(json)?)
}

pub fn input(name: &str, kind: Kind) -> Result<Instruction> {
    let json = json!({"op": "private_input", "type": kind.ir_type(), "output": name,
        "guard": null});
    instruction(json)
}

pub fn materialize(name: &str) -> Result<Instruction> {
    let output = format!("{name}_used");
    instruction(json!({"op": "mul", "a": name, "b": name, "output": output}))
}

pub fn witness_with(honest: &Preprocessed, added: Vec<(String, IrValue)>) -> Preprocessed {
    let mut witness = honest.clone();
    let named = added
        .into_iter()
        .map(|(name, value)| (Identifier(name), value));
    witness.memory.extend(named);
    witness
}
