use anyhow::{Context, Result, ensure};
use noctium_runtime::{Execution, prepare, replay_state};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use transient_crypto::curve::{Fr, outer::Scalar};

use crate::{
    cases::{Call, Case},
    program::{Row, Wires, flag},
};

pub const FALSE_HASH: &str = "the hash output is the fingerprint A";

const FIRST_CODE: [u8; 32] = [3; 32];
const LAST_BYTE: &str = "%input_code_byte_31";

pub struct Scenario {
    pub name: &'static str,
    code: [u8; 32],
    a: [u8; 32],
    b: [u8; 32],
    stopped: bool,
    pub runs: bool,
}

fn hash(code: [u8; 32]) -> [u8; 32] {
    Sha256::digest(code).into()
}

fn published() -> [u8; 32] {
    let mut code = [0; 32];
    let text = b"a published recovery code";
    code[..text.len()].copy_from_slice(text);
    code
}

pub fn scenarios(contract: &str) -> Vec<Scenario> {
    let (first, second, wrong) = (FIRST_CODE, [2; 32], [9; 32]);
    let state = |name, code, a, b, stopped, runs| Scenario {
        name,
        code,
        a: hash(a),
        b: hash(b),
        stopped,
        runs,
    };
    let mut all = vec![
        state("code A", first, first, second, false, true),
        state("code B", second, first, second, false, true),
        state("wrong code", wrong, first, second, false, false),
        state("stopped, code B", second, first, second, true, false),
        state("equal fingerprints", second, second, second, false, true),
    ];
    if contract == "EitherKeyControl" {
        let a = published();
        all.push(state("extra read, code A", a, a, second, false, true));
        all.push(state("extra read, code B", second, a, second, false, true));
    }
    all
}

fn limbs(name: &str, bytes: [u8; 32]) -> Result<[(String, Vec<Scalar>); 2]> {
    let low = Fr::from_le_bytes(&bytes[..31]).context("31 bytes fit in the field")?;
    let high = Scalar::from(u64::from(bytes[31]));
    let wire = |limb| format!("%input__noctium_bytes_{name}_{limb}");
    Ok([(wire(0), vec![high]), (wire(1), vec![low.0])])
}

impl Scenario {
    pub fn inputs(&self, rows: &[Row]) -> Result<Wires> {
        let mut wires = Wires::new();
        for (index, byte) in self.code.iter().enumerate() {
            let name = format!("%input_code_byte_{index}");
            wires.insert(name, vec![Scalar::from(u64::from(*byte))]);
        }
        wires.extend(limbs("a", self.a)?);
        wires.extend(limbs("b", self.b)?);
        wires.insert("%input_already".into(), vec![flag(self.stopped)]);
        wires.insert("%input_again".into(), vec![flag(self.stopped)]);
        let expected = rows.iter().filter(|row| row.is_input());
        let expected: Vec<&String> = expected.map(|row| &row.writes[0].0).collect();
        wires.retain(|name, _| expected.contains(&name));
        ensure!(wires.len() == expected.len(), "another list of inputs");
        Ok(wires)
    }

    pub fn execution(&self, plan: &noctium_runtime::Plan) -> Result<Execution> {
        let bytes = |values: [u8; 32]| json!({"kind": "bytes", "values": values.to_vec()});
        let state = BTreeMap::from([
            ("A".to_owned(), bytes(self.a)),
            ("B".to_owned(), bytes(self.b)),
            ("stopped".to_owned(), Json::Bool(self.stopped)),
        ]);
        prepare(
            plan,
            &BTreeMap::from([("code".to_owned(), bytes(self.code))]),
            &replay_state(plan, &state)?,
            &ledger::structure::INITIAL_PARAMETERS,
            Default::default(),
        )
        .with_context(|| self.name)
    }

    pub fn named(&self, call: &Call) -> Result<Vec<Case>> {
        let wires = Named::new(call.rows)?;
        let one = |name: &String, value: u64| (name.clone(), vec![Scalar::from(value)]);
        let mut cases = vec![];
        let mut add = |name: &str, planted: Vec<(String, Vec<Scalar>)>| -> Result<()> {
            cases.push(call.followed(name, &Wires::from_iter(planted))?);
            Ok(())
        };
        match self.name {
            "wrong code" => {
                add(
                    "OR is 1 while both comparisons are 0",
                    vec![one(&wires.or, 1)],
                )?;
                let [high, low, both] = &wires.a;
                add(
                    "A is marked equal in both limbs",
                    vec![one(high, 1), one(low, 1)],
                )?;
                add("A is marked equal in the joined bit", vec![one(both, 1)])?;
                let digest = self.a.iter().map(|b| Scalar::from(u64::from(*b)));
                let digest = (wires.hash.clone(), digest.collect());
                add(FALSE_HASH, vec![digest])?;
                let first = FIRST_CODE;
                let low = limbs("a", first)?[1].1.clone();
                add(
                    "the hash reads the packed code A",
                    vec![
                        one(&LAST_BYTE.into(), u64::from(first[31])),
                        (wires.packed.clone(), low),
                    ],
                )?;
                add("the final assertion reads 1", vec![one(&wires.asserted, 1)])?;
            }
            "code A" | "equal fingerprints" => {
                let [high, low, both] = &wires.a;
                add("A is marked unequal in the high limb", vec![one(high, 0)])?;
                add("A is marked unequal in the low limb", vec![one(low, 0)])?;
                add("A is marked unequal in the joined bit", vec![one(both, 0)])?;
            }
            "stopped, code B" => {
                add(
                    "a stopped contract reads as running",
                    vec![one(&wires.running, 1)],
                )?;
                add(
                    "stopped is 2 and reads as running",
                    vec![one(&"%input_already".into(), 2), one(&wires.running, 1)],
                )?;
            }
            "code B" => {
                add("stopped is 2", vec![one(&"%input_already".into(), 2)])?;
                let moved = u64::from(self.code[1]) - 1;
                let high = u64::from(self.code[0]) + 256;
                let bytes = ["%input_code_byte_0", "%input_code_byte_1"].map(String::from);
                add(
                    "a code byte above 255 with the same packed code",
                    vec![one(&bytes[0], high), one(&bytes[1], moved)],
                )?;
                add("a code byte of 256", vec![one(&bytes[0], 256)])?;
            }
            _ => {}
        }
        Ok(cases)
    }
}

struct Named {
    or: String,
    hash: String,
    packed: String,
    running: String,
    asserted: String,
    a: [String; 3],
}

impl Named {
    fn new(rows: &[Row]) -> Result<Self> {
        let find = |op: &str, reads: &[&str]| {
            let fits =
                |row: &&Row| row.op == op && reads.iter().all(|r| row.reads.contains(&(*r).into()));
            let row = rows.iter().rev().find(fits);
            row.map(|row| row.writes[0].0.clone())
                .with_context(|| format!("no {op} of {reads:?}"))
        };
        let high = find("test_eq", &["%input__noctium_bytes_a_0"])?;
        let low = find("test_eq", &["%input__noctium_bytes_a_1"])?;
        let asserted = rows.iter().rev().find(|row| row.op == "assert");
        let hashes = rows.iter().filter(|row| row.op == "persistent_hash");
        let mut read = hashes.filter(|row| row.reads.iter().any(|r| r == LAST_BYTE));
        let packed = read
            .next()
            .and_then(|row| row.reads.iter().find(|r| *r != LAST_BYTE));
        Ok(Self {
            or: find("or", &[])?,
            hash: find("persistent_hash", &[LAST_BYTE])?,
            packed: packed.context("no packed code")?.clone(),
            running: find("not", &["%input_already"])?,
            asserted: asserted.context("no assertion")?.reads[0].clone(),
            a: [
                high.clone(),
                low.clone(),
                find("cond_select", &[&high, &low])?,
            ],
        })
    }
}
