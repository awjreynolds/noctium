use anyhow::{Context, Result};
use std::collections::BTreeMap;
use transient_crypto::{
    curve::{Fr, outer::Scalar},
    hash::transient_commit,
};

use crate::program::{Kind, Row, Wires, evaluate, flag, public_fields};

pub struct Case {
    pub name: String,
    pub way: &'static str,
    pub changed: Vec<String>,
    pub false_row: Option<usize>,
    pub wires: Wires,
    pub statement: Vec<Scalar>,
}

pub struct Call<'a> {
    pub rows: &'a [Row],
    pub wires: &'a Wires,
    pub binding: Scalar,
    pub opening: Scalar,
}

impl Call<'_> {
    pub fn commitment(&self, returned: Scalar) -> Scalar {
        transient_commit(&vec![Fr(returned)], Fr(self.opening)).0
    }

    pub fn statement(&self, wires: &Wires) -> Result<Vec<Scalar>> {
        let mut statement = vec![self.binding, self.commitment(flag(true))];
        statement.extend(public_fields(self.rows, wires)?);
        Ok(statement)
    }

    fn case(&self, name: String, way: &'static str, wires: Wires) -> Result<Case> {
        let changed = wires.iter().filter(|(name, v)| self.wires[*name] != **v);
        Ok(Case {
            name,
            way,
            false_row: None,
            changed: changed.map(|(name, _)| name.clone()).collect(),
            statement: self.statement(&wires)?,
            wires,
        })
    }

    pub fn honest(&self) -> Result<Case> {
        self.case("honest".into(), "honest", self.wires.clone())
    }

    fn inputs(&self) -> Wires {
        let inputs = self.rows.iter().filter(|row| row.is_input());
        let names = inputs.map(|row| row.writes[0].0.clone());
        names
            .map(|name| (name.clone(), self.wires[&name].clone()))
            .collect()
    }

    pub fn alone(&self, name: &str, planted: &Wires) -> Result<Case> {
        let mut wires = self.wires.clone();
        wires.extend(planted.clone());
        self.case(name.into(), "alone", wires)
    }

    pub fn followed(&self, name: &str, planted: &Wires) -> Result<Case> {
        let mut chosen = self.inputs();
        chosen.extend(planted.clone());
        self.case(name.into(), "followed", evaluate(self.rows, &chosen)?)
    }

    pub fn each_wire(&self) -> Result<Vec<Case>> {
        let mut cases = vec![];
        for (index, row) in self.rows.iter().enumerate() {
            for (wire, kind) in &row.writes {
                for (label, value) in false_values(*kind, &self.wires[wire]) {
                    let name = format!("row {index} {} {wire} {label}", row.op);
                    let planted = Wires::from([(wire.clone(), value)]);
                    let false_row = (!row.is_input()).then_some(index);
                    let mut alone = self.alone(&name, &planted)?;
                    let mut followed = self.followed(&name, &planted)?;
                    alone.false_row = false_row;
                    followed.false_row = false_row;
                    if followed.wires != alone.wires {
                        cases.push(followed);
                    }
                    cases.push(alone);
                }
            }
        }
        Ok(cases)
    }

    pub fn each_range_row(&self) -> Result<Vec<Case>> {
        let mut cases = vec![];
        for (index, row) in self.rows.iter().enumerate() {
            if row.op != "constrain_bits" {
                continue;
            }
            let wire = &row.reads[0];
            let bits = row.json["bits"].as_u64().context("a width")?;
            let wide = (0..bits).fold(Scalar::from(1), |value, _| value + value);
            let mut add = |label: String, planted: Wires| -> Result<()> {
                let name = format!("row {index} {} {wire} {label}", row.op);
                let mut case = self.followed(&name, &planted)?;
                case.false_row = Some(index);
                cases.push(case);
                Ok(())
            };
            let wide = Wires::from([(wire.clone(), vec![wide])]);
            add(format!("two to the {bits}"), wide)?;
            let byte = wire.strip_prefix("%input_code_byte_");
            let Some(byte) = byte.and_then(|byte| byte.parse::<usize>().ok()) else {
                continue;
            };
            let next = format!("%input_code_byte_{}", byte + 1);
            if byte < 30 && self.wires[&next][0] != flag(false) {
                let moved = Wires::from([
                    (wire.clone(), vec![self.wires[wire][0] + Scalar::from(256)]),
                    (next.clone(), vec![self.wires[&next][0] - Scalar::from(1)]),
                ]);
                add("plus 256 with the same packed code".into(), moved)?;
            }
        }
        Ok(cases)
    }

    pub fn each_public_field(&self) -> Result<Vec<Case>> {
        let count = self.statement(self.wires)?.len();
        let mut cases = vec![];
        for index in 0..count {
            let mut case = self.case(
                format!("public field {index} plus one"),
                "statement",
                self.wires.clone(),
            )?;
            case.statement[index] += Scalar::from(1);
            cases.push(case);
        }
        let mut returned = self.case(
            "the commitment to the return value 0".into(),
            "statement",
            self.wires.clone(),
        )?;
        returned.statement[1] = self.commitment(flag(false));
        cases.push(returned);
        Ok(cases)
    }
}

fn false_values(kind: Kind, value: &[Scalar]) -> Vec<(String, Vec<Scalar>)> {
    let one = Scalar::from(1);
    if kind == Kind::Bytes32 {
        return (0..value.len())
            .map(|index| {
                let mut value = value.to_vec();
                value[index] += one;
                (format!("byte {index} plus one"), value)
            })
            .collect();
    }
    let mut values = BTreeMap::new();
    values.insert("plus one", value[0] + one);
    values.insert("zero", Scalar::from(0));
    values.insert("one", one);
    values.insert("two", Scalar::from(2));
    values.insert("minus one", value[0] - one);
    let mut seen = vec![value[0]];
    values
        .into_iter()
        .filter(|(_, value)| {
            let fresh = !seen.contains(value);
            seen.push(*value);
            fresh
        })
        .map(|(label, value)| (label.to_owned(), vec![value]))
        .collect()
}
