//! One-operation ZKIR relations with known answers, shared by the overload tests.

use base_crypto::hash::{HashOutput, persistent_hash};
use noctium_runtime::{
    CheckedCircuit,
    foreign::{ForeignRole, ForeignType, ForeignUnaryOp, ForeignValue},
    load_circuit,
};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha512};
use sha3::Keccak256;
use std::borrow::Cow;
use transient_crypto::{
    curve::{EmbeddedFr, EmbeddedGroupAffine, Fr},
    hash::{hash_to_curve, transient_commit, transient_hash},
    proofs::{KeyLocation, ProofPreimage},
};

pub const NATIVE: &str = "Scalar<BLS12-381>";
const BYTES: &str = "Bytes<32>";
pub const TYPES: [&str; 15] = [
    NATIVE,
    "Bool",
    "Byte",
    BYTES,
    "Point<Jubjub>",
    "Scalar<Jubjub>",
    "Point<Secp256k1>",
    "Base<Secp256k1>",
    "Scalar<Secp256k1>",
    "Point<Secp256r1>",
    "Base<Secp256r1>",
    "Scalar<Secp256r1>",
    "Point<Curve25519>",
    "Base<Curve25519>",
    "Scalar<Curve25519>",
];

/// Tells whether a matrix entry has an overload that Noctium offers.
pub fn offered(entry: &Json) -> bool {
    let rows = entry["overloads"].as_array().unwrap();
    rows.iter().any(|row| row["status"] != "later")
}

/// A one-operation relation with typed inputs and the encoding its results must have.
#[derive(Clone, Default)]
pub struct Case {
    pub inputs: Vec<(String, Vec<Fr>)>,
    pub outputs: Vec<String>,
    pub body: Vec<Json>,
    pub results: Vec<(String, Vec<Fr>)>,
    pub public_inputs: Vec<Fr>,
    pub public_outputs: Vec<Fr>,
    pub private: Vec<Fr>,
    pub returned: Option<Vec<Fr>>,
}

impl Case {
    pub fn new(inputs: &[(&str, u64)], body: Vec<Json>) -> Self {
        Self {
            inputs: inputs
                .iter()
                .map(|(ty, number)| ((*ty).into(), sample(ty, *number)))
                .collect(),
            body,
            ..Self::default()
        }
    }

    pub fn expect(mut self, id: &str, encoding: Vec<Fr>) -> Self {
        self.results.push((id.into(), encoding));
        self
    }

    pub fn relation(&self) -> Json {
        let mut instructions = self.body.clone();
        for (index, (id, encoding)) in self.results.iter().enumerate() {
            let limbs: Vec<_> = (0..encoding.len())
                .map(|limb| format!("%limb_{index}_{limb}"))
                .collect();
            instructions.push(json!({"op":"encode","input":id,"outputs":limbs}));
            instructions.extend(
                limbs.iter().zip(encoding).map(
                    |(limb, value)| json!({"op":"constrain_eq","a":limb,"b":hex_field(*value)}),
                ),
            );
        }
        if self.returned.is_none() {
            instructions.push(json!({"op":"output","vals":[]}));
        }
        let inputs: Vec<_> = self
            .inputs
            .iter()
            .enumerate()
            .map(|(index, (ty, _))| json!({"name":format!("%i{index}"),"type":ty}))
            .collect();
        json!({
            "version":{"major":4,"minor":0},
            "inputs":inputs,
            "outputs":self.outputs,
            "do_communications_commitment":self.returned.is_some(),
            "instructions":instructions,
        })
    }

    pub fn preimage(&self) -> ProofPreimage {
        let inputs: Vec<Fr> = self
            .inputs
            .iter()
            .flat_map(|(_, raw)| raw.clone())
            .collect();
        let commitment = self.returned.as_ref().map(|returned| {
            let opening = Fr::from(9u64);
            let committed = [inputs.as_slice(), returned.as_slice()].concat();
            (transient_commit(&committed[..], opening), opening)
        });
        ProofPreimage {
            inputs,
            private_transcript: self.private.clone(),
            public_transcript_inputs: self.public_inputs.clone(),
            public_transcript_outputs: self.public_outputs.clone(),
            binding_input: Fr::from(42u64),
            communications_commitment: commitment,
            key_location: KeyLocation(Cow::Borrowed("zkir-overload")),
            inner_proofs: vec![],
        }
    }

    pub fn executes(&self) -> bool {
        let relation = load(&self.relation());
        self.preimage().check(relation.as_ir()).is_ok()
    }
}

pub fn load(relation: &Json) -> CheckedCircuit {
    load_circuit(serde_json::to_vec(relation).unwrap().as_slice()).unwrap()
}

pub fn hex_field(value: Fr) -> String {
    let mut bytes = value.as_le_bytes();
    bytes.resize(32, 0);
    format!("0x{}", hex::encode(bytes))
}

fn foreign(ty: &str) -> Option<ForeignType> {
    let (role, family) = ty.strip_suffix('>')?.split_once('<')?;
    ForeignType::parse_source_name(&format!("{family}{role}")).ok()
}

fn foreign_sample(ty: ForeignType, number: u64) -> ForeignValue {
    let mut bytes = [0; 32];
    bytes[..8].copy_from_slice(&number.to_le_bytes());
    match ty.role() {
        ForeignRole::Point => {
            ForeignValue::from_bytes(ForeignType::new(ty.family(), ForeignRole::Scalar), &bytes)
                .unwrap()
                .unary(ForeignUnaryOp::MulGenerator)
                .unwrap()
        }
        ForeignRole::Base | ForeignRole::Scalar => ForeignValue::from_bytes(ty, &bytes).unwrap(),
    }
}

fn byte_string(number: u64) -> [u8; 32] {
    match u8::try_from(number).unwrap() {
        0 => [0; 32],
        first => std::array::from_fn(|index| first + u8::try_from(index).unwrap()),
    }
}

pub fn pack(bytes: &[u8]) -> Vec<Fr> {
    bytes
        .chunks(31)
        .map(|chunk| Fr::from_le_bytes(chunk).unwrap())
        .collect()
}

fn jubjub_point(number: u64) -> [Fr; 2] {
    let point = EmbeddedGroupAffine::generator() * EmbeddedFr::from(number);
    match (point.x(), point.y()) {
        (Some(x), Some(y)) => [x, y],
        _ => [Fr::from(0u64), Fr::from(1u64)],
    }
}

/// Native encoding of the value `number`, or of that multiple of a group's generator.
pub fn sample(ty: &str, number: u64) -> Vec<Fr> {
    match ty {
        "Bool" => vec![Fr::from(number & 1)],
        BYTES => pack(&byte_string(number)),
        "Point<Jubjub>" => jubjub_point(number).to_vec(),
        _ => foreign(ty).map_or_else(
            || vec![Fr::from(number)],
            |ty| foreign_sample(ty, number).encode().unwrap(),
        ),
    }
}

pub fn sample_bytes(ty: &str, number: u64) -> Vec<u8> {
    if ty == "Point<Jubjub>" {
        let [x, y] = jubjub_point(number);
        let mut bytes = y.as_le_bytes();
        bytes.resize(32, 0);
        bytes[31] |= (x.as_le_bytes()[0] & 1) << 7;
        return bytes;
    }
    foreign(ty).map_or_else(
        || {
            let mut bytes = number.to_le_bytes().to_vec();
            bytes.resize(32, 0);
            bytes
        },
        |ty| foreign_sample(ty, number).to_bytes().unwrap(),
    )
}

fn arithmetic(op: &str, ty: &str) -> Option<Case> {
    let pair = [(ty, 3), (ty, 4)];
    let binary = json!({"op":op,"a":"%i0","b":"%i1","output":"%r"});
    let unary = json!({"op":op,"a":"%i0","output":"%r"});
    Some(match op {
        "add" => Case::new(&pair, vec![binary]).expect("%r", sample(ty, 7)),
        "mul" => Case::new(&pair, vec![binary]).expect("%r", sample(ty, 12)),
        "neg" if ty == "Bool" => Case::new(&pair, vec![unary]).expect("%r", sample(ty, 0)),
        "neg" => {
            let sum = json!({"op":"add","a":"%r","b":"%i1","output":"%sum"});
            Case::new(&pair, vec![unary, sum]).expect("%sum", sample(ty, 1))
        }
        "inv" => {
            let product = json!({"op":"mul","a":"%r","b":"%i1","output":"%product"});
            Case::new(&[(ty, 3), (ty, 12)], vec![unary, product]).expect("%product", sample(ty, 4))
        }
        "not" => Case::new(&[(ty, 1)], vec![unary]).expect("%r", sample(NATIVE, 0)),
        "and" | "or" | "xor" => {
            let gate = |first: &str, second: &str, output: &str| json!({"op":op,"inputs":[first, second],"output":output});
            Case::new(
                &pair,
                vec![gate("%i0", "%i1", "%mixed"), gate("%i0", "%i0", "%same")],
            )
            .expect("%mixed", sample("Bool", u64::from(op != "and")))
            .expect("%same", sample("Bool", u64::from(op != "xor")))
        }
        _ => return None,
    })
}

fn comparison(op: &str, ty: &str) -> Option<Case> {
    let pair = [(ty, 3), (ty, 4)];
    let two = |first: Json, second: Json| {
        let mut body = [first, second];
        body[0]["output"] = json!("%r");
        body[1]["output"] = json!("%s");
        Case::new(&pair, body.to_vec())
    };
    Some(match op {
        "copy" => Case::new(&pair, vec![json!({"op":op,"val":"%i0","output":"%r"})])
            .expect("%r", sample(ty, 3)),
        "encode" => {
            let limbs = sample(ty, 3);
            let names: Vec<_> = (0..limbs.len()).map(|limb| format!("%l{limb}")).collect();
            let body = vec![json!({"op":op,"input":"%i0","outputs":names})];
            names
                .iter()
                .zip(limbs)
                .fold(Case::new(&pair, body), |case, (name, limb)| {
                    case.expect(name, vec![limb])
                })
        }
        "cond_select" => two(
            json!({"op":op,"bit":"0x01","a":"%i0","b":"%i1"}),
            json!({"op":op,"bit":"0x00","a":"%i0","b":"%i1"}),
        )
        .expect("%r", sample(ty, 3))
        .expect("%s", sample(ty, 4)),
        "test_eq" => two(
            json!({"op":op,"a":"%i0","b":"%i0"}),
            json!({"op":op,"a":"%i0","b":"%i1"}),
        )
        .expect("%r", sample(NATIVE, 1))
        .expect("%s", sample(NATIVE, 0)),
        "less_than" => two(
            json!({"op":op,"a":"%i0","b":"%i1","bits":8}),
            json!({"op":op,"a":"%i1","b":"%i0","bits":8}),
        )
        .expect("%r", sample(NATIVE, 1))
        .expect("%s", sample(NATIVE, 0)),
        _ => return None,
    })
}

fn curve(op: &str, ty: &str) -> Option<Case> {
    let scalar = ty.replace("Point", "Scalar");
    let point = ty.replace("Scalar", "Point");
    let split = json!({"op":"into_coordinates","point":"%i0","outputs":["%x","%y"]});
    let join = json!({"op":"from_coordinates","inputs":["%x","%y"],"output":"%r"});
    Some(match op {
        "ec_mul" => {
            let body = vec![json!({"op":op,"a":"%i0","scalar":"%i1","output":"%r"})];
            Case::new(&[(ty, 4), (&scalar, 3)], body).expect("%r", sample(ty, 12))
        }
        "ec_mul_generator" => {
            let body = vec![json!({"op":op,"scalar":"%i0","output":"%r"})];
            Case::new(&[(ty, 3)], body).expect("%r", sample(&point, 3))
        }
        "into_coordinates" => Case::new(&[(ty, 3)], vec![split, join]).expect("%r", sample(ty, 3)),
        "from_coordinates" => {
            let source = match ty {
                NATIVE => "Point<Jubjub>".to_owned(),
                _ => ty.replace("Base", "Point"),
            };
            if source == ty {
                let body = vec![json!({"op":op,"inputs":["%i0","%i1"],"output":"%r"})];
                return Some(Case::new(&[(ty, 3), (ty, 4)], body));
            }
            Case::new(&[(&source, 3)], vec![split, join]).expect("%r", sample(&source, 3))
        }
        "hash_to_curve" => {
            let body = vec![json!({"op":op,"inputs":["%i0","%i1"],"output":"%r"})];
            let point = hash_to_curve(&[Fr::from(3u64), Fr::from(4u64)][..]);
            Case::new(&[(ty, 3), (ty, 4)], body)
                .expect("%r", vec![point.x().unwrap(), point.y().unwrap()])
        }
        "jubjub_scalar_from_native" => {
            let body = vec![json!({"op":op,"native":"%i0","output":"%r"})];
            Case::new(&[(ty, 3)], body).expect("%r", sample("Scalar<Jubjub>", 3))
        }
        _ => return None,
    })
}

fn bytes(op: &str, ty: &str) -> Option<Case> {
    let one = [(ty, 3)];
    let contents = byte_string(3);
    let limbs = pack(&contents);
    Some(match op {
        "to_bytes" | "into_bytes32" => {
            Case::new(&one, vec![json!({"op":op,"input":"%i0","output":"%r"})])
                .expect("%r", pack(&sample_bytes(ty, 3)))
        }
        "from_bytes" | "from_bytes32" => {
            let encoded = sample_bytes(ty, 3);
            let body = vec![json!({"op":op,"bytes":"%i0","type":ty,"output":"%r"})];
            let mut case = Case::new(&[], body).expect("%r", sample(ty, 3));
            case.inputs = vec![(format!("Bytes<{}>", encoded.len()), pack(&encoded))];
            case
        }
        "reverse" | "reverse_bytes" => {
            let mut reversed = contents;
            reversed.reverse();
            Case::new(&one, vec![json!({"op":op,"bytes":"%i0","output":"%r"})])
                .expect("%r", pack(&reversed))
        }
        "slice" => {
            let body = vec![json!({"op":op,"bytes":"%i0","start":1,"len":2,"output":"%r"})];
            Case::new(&one, body).expect("%r", pack(&contents[1..3]))
        }
        "nth" => Case::new(
            &one,
            vec![json!({"op":op,"bytes":"%i0","index":31,"output":"%r"})],
        )
        .expect("%r", sample("Byte", contents[31].into())),
        "bytes_into_natives" | "bytes32_into_low_high" => Case::new(
            &one,
            vec![json!({"op":op,"bytes":"%i0","outputs":["%low","%high"]})],
        )
        .expect("%low", vec![limbs[0]])
        .expect("%high", vec![limbs[1]]),
        "bytes_from_natives" | "bytes32_from_low_high" => {
            let mut from = json!({"op":op,"inputs":["%i0","%i1"],"output":"%r"});
            if op == "bytes_from_natives" {
                from["len"] = json!(32);
            }
            let mut expected = [0; 32];
            (expected[0], expected[31]) = (3, 4);
            Case::new(&[(ty, 3), (ty, 4)], vec![from]).expect("%r", pack(&expected))
        }
        "concat" => {
            let body = vec![json!({"op":op,"inputs":["%i0","%i1"],"output":"%r"})];
            let joined = match ty {
                "Byte" => vec![3, 4],
                _ => [byte_string(3), byte_string(4)].concat(),
            };
            Case::new(&[(ty, 3), (ty, 4)], body).expect("%r", pack(&joined))
        }
        _ => return None,
    })
}

fn native_only(op: &str, ty: &str) -> Option<Case> {
    let pair = [(ty, 3), (ty, 4)];
    Some(match op {
        "transient_hash" => {
            let body = vec![json!({"op":op,"inputs":["%i0","%i1"],"output":"%r"})];
            let digest = transient_hash(&[Fr::from(3u64), Fr::from(4u64)]);
            Case::new(&pair, body).expect("%r", vec![digest])
        }
        "div_mod_power_of_two" => {
            let body = vec![json!({"op":op,"val":"%i0","bits":1,"outputs":["%high","%low"]})];
            Case::new(&[(ty, 6)], body)
                .expect("%high", sample(NATIVE, 3))
                .expect("%low", sample(NATIVE, 0))
        }
        "reconstitute_field" => {
            let body =
                vec![json!({"op":op,"divisor":"%i0","modulus":"%i1","bits":3,"output":"%r"})];
            Case::new(&pair, body).expect("%r", sample(NATIVE, 28))
        }
        _ => return None,
    })
}

/// Operations without a result: `last` is the witness that decides acceptance.
fn condition(op: &str, ty: &str, last: u64) -> Option<Case> {
    let body = match op {
        "assert" => json!({"op":op,"cond":"%i0"}),
        "constrain_bits" => json!({"op":op,"val":"%i0","bits":2}),
        "constrain_to_boolean" => json!({"op":op,"val":"%i0"}),
        "constrain_eq" => {
            let body = vec![json!({"op":op,"a":"%i0","b":"%i1"})];
            return Some(Case::new(&[(ty, 3), (ty, last)], body));
        }
        _ => return None,
    };
    Some(Case::new(&[(ty, last)], vec![body]))
}

fn condition_witnesses(op: &str) -> Option<(u64, u64)> {
    match op {
        "assert" => Some((1, 0)),
        "constrain_to_boolean" => Some((1, 2)),
        "constrain_bits" | "constrain_eq" => Some((3, 4)),
        _ => None,
    }
}

pub fn replaced(mut case: Case, change: impl FnOnce(&mut Case)) -> Case {
    change(&mut case);
    case
}

fn known_answer(op: &str, ty: &str) -> Option<(Case, Vec<Case>)> {
    if let Some((accepted, rejected)) = condition_witnesses(op) {
        return Some((
            condition(op, ty, accepted)?,
            vec![condition(op, ty, rejected)?],
        ));
    }
    let case = [arithmetic, comparison, curve, bytes, native_only]
        .into_iter()
        .find_map(|build| build(op, ty))?;
    let altered = (0..case.results.len())
        .map(|index| {
            replaced(case.clone(), |case| {
                let limb = &mut case.results[index].1[0];
                *limb = *limb + Fr::from(1u64);
            })
        })
        .collect();
    Some((case, altered))
}

fn malformed(encoding: &[Fr]) -> Vec<Fr> {
    let mut encoding = encoding.to_vec();
    encoding[0] = Fr::from(0u64) - Fr::from(1u64);
    encoding
}

/// Circuit inputs, constants, transcript reads and results of one type.
fn boundary(op: &str, ty: &str) -> Vec<(String, Case, Vec<Case>)> {
    let encoding = sample(ty, 3);
    let bad = if ty == NATIVE {
        sample(ty, 4)
    } else {
        malformed(&encoding)
    };
    let read = |guard: Json| json!({"op":op,"guard":guard,"type":ty,"output":"%r"});
    let supplied = |case: &Case, raw: Vec<Fr>| {
        replaced(case.clone(), |case| match op {
            "public_input" => case.public_outputs = raw,
            _ => case.private = raw,
        })
    };
    match op {
        "input" => {
            let case = Case::new(&[(ty, 3)], vec![]).expect("%i0", encoding);
            let rejected = replaced(case.clone(), |case| case.inputs[0].1 = bad);
            vec![(ty.into(), case, vec![rejected])]
        }
        "load_constant" => {
            let constant = |raw: &[Fr]| {
                let raw: Vec<_> = raw.iter().copied().map(hex_field).collect();
                Case::new(
                    &[],
                    vec![json!({"op":op,"type":ty,"encoding":raw,"output":"%r"})],
                )
                .expect("%r", encoding.clone())
            };
            vec![(ty.into(), constant(&encoding), vec![constant(&bad)])]
        }
        "output" => {
            let returning = |encoding: Vec<Fr>| Case {
                outputs: vec![ty.into()],
                returned: Some(encoding),
                ..Case::new(&[(ty, 3)], vec![json!({"op":op,"vals":["%i0"]})])
            };
            vec![(
                ty.into(),
                returning(encoding),
                vec![returning(sample(ty, 4))],
            )]
        }
        "public_input" | "private_input" => {
            let open = Case::new(&[], vec![read(Json::Null)]).expect("%r", encoding.clone());
            let on =
                Case::new(&[(NATIVE, 1)], vec![read(json!("%i0"))]).expect("%r", encoding.clone());
            let off =
                Case::new(&[(NATIVE, 0)], vec![read(json!("%i0"))]).expect("%r", sample(ty, 0));
            assert!(
                off.executes(),
                "{op} {ty} did not default behind a false guard"
            );
            assert!(
                !supplied(&off, encoding.clone()).executes(),
                "{op} {ty} left a value unread"
            );
            [(ty.to_owned(), open), (format!("{ty} if guard"), on)]
                .into_iter()
                .map(|(signature, case)| {
                    let accepted = supplied(&case, encoding.clone());
                    (signature, accepted, vec![supplied(&case, bad.clone())])
                })
                .collect()
        }
        _ => vec![],
    }
}

fn impact(ty: &str) -> Vec<(String, Case, Vec<Case>)> {
    let publish = |guard: &str, number: u64| {
        let body = vec![json!({"op":"impact","guard":guard,"inputs":["%i0"]})];
        let mut case = Case::new(&[(ty, 3), (NATIVE, 1), (NATIVE, 0)], body);
        case.public_inputs = vec![Fr::from(number)];
        case
    };
    if ty == NATIVE {
        assert!(
            !publish("%i2", 3).executes(),
            "skipped impact left a public input"
        );
        assert!(replaced(publish("%i2", 3), |case| case.public_inputs.clear()).executes());
    }
    vec![
        (ty.into(), publish("0x01", 3), vec![publish("0x01", 4)]),
        (
            format!("{ty} if guard"),
            publish("%i1", 3),
            vec![publish("%i1", 4)],
        ),
    ]
}

fn byte_hash(op: &str, ty: &str) -> Vec<(String, Case, Vec<Case>)> {
    let digest = |contents: &[u8]| match op {
        "persistent_hash" => {
            let HashOutput(digest) = persistent_hash(contents);
            digest.to_vec()
        }
        "keccak256" => Keccak256::digest(contents).to_vec(),
        _ => Sha512::digest(contents).to_vec(),
    };
    let mut field = [0u8; 32];
    field[0] = 3;
    [
        ("field", json!({"tag":"field"}), field.as_slice()),
        ("bytes", json!({"tag":"bytes","length":1}), &[3]),
    ]
    .into_iter()
    .map(|(name, value, contents)| {
        let case = |contents: &[u8]| {
            let atom = json!([{"tag":"atom","value":value}]);
            let hash = json!({"op":op,"alignment":atom,"inputs":["%i0"],"output":"%r"});
            Case::new(&[(ty, 3)], vec![hash]).expect("%r", pack(&digest(contents)))
        };
        let signature = if ty == NATIVE {
            format!("{name} atom")
        } else {
            ty.into()
        };
        (signature, case(contents), vec![case(&[4])])
    })
    .collect()
}

pub fn overloads(op: &str, ty: &str) -> Vec<(String, Case, Vec<Case>)> {
    match op {
        "impact" => impact(ty),
        "persistent_hash" | "keccak256" | "sha512" => byte_hash(op, ty),
        "input" | "output" | "load_constant" | "public_input" | "private_input" => boundary(op, ty),
        _ => {
            let (case, rejected) =
                known_answer(op, ty).unwrap_or_else(|| panic!("no known answer for {op}"));
            vec![(ty.replace(BYTES, "Bytes<n>"), case, rejected)]
        }
    }
    .into_iter()
    .map(|(signature, case, rejected)| (signature.replace(BYTES, "Bytes<n>"), case, rejected))
    .collect()
}
