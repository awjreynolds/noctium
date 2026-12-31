use noctium_runtime::{MODULUS, profile::zkir_version};
use num_bigint::BigUint;
use serde_json::{Value as Json, json};
use std::collections::{BTreeMap, BTreeSet};
use transient_crypto::curve::{EmbeddedGroupAffine, Fr, outer::Scalar};

pub const NATIVE: &str = "Scalar<BLS12-381>";
pub const BOOL: &str = "Bool";
pub const POINT: &str = "Point<Jubjub>";
pub const EXPONENT: &str = "Scalar<Jubjub>";
pub const BYTES: &str = "Bytes<32>";
pub const BINDING: u64 = 42;
const ORDER: &[u8] = b"0e7db4ea6533afa906673b0101343b00a6682093ccc81082d0970e5ed6f72cb7";

pub struct Wire {
    pub ty: &'static str,
    pub cells: Vec<Scalar>,
}

pub type Wires = BTreeMap<String, Wire>;
type Input = (&'static str, &'static str, Vec<Scalar>);
type Output = (&'static str, &'static str);

fn number(value: Scalar) -> BigUint {
    BigUint::from_bytes_le(&Fr(value).as_le_bytes())
}

fn scalar(value: &BigUint) -> Scalar {
    Fr::from_le_bytes(&value.to_bytes_le())
        .expect("a value below the modulus")
        .0
}

fn order() -> BigUint {
    BigUint::parse_bytes(ORDER, 16).expect("an order")
}

/// Returns zero, one, the largest value and two values between them, each once.
fn up_to(largest: &BigUint) -> Vec<Scalar> {
    let one = BigUint::from(1u8);
    let all = [
        BigUint::ZERO,
        one,
        largest / 3u8,
        largest / 2u8,
        largest.clone(),
    ];
    BTreeSet::from(all).iter().map(scalar).collect()
}

fn fields() -> Vec<Scalar> {
    let modulus = BigUint::parse_bytes(MODULUS.as_bytes(), 10).expect("a modulus");
    up_to(&(modulus - 1u8))
}

fn width(bits: u32) -> Vec<Scalar> {
    up_to(&((BigUint::from(1u8) << bits) - 1u8))
}

fn exponents() -> Vec<Scalar> {
    up_to(&(order() - 1u8))
}

fn bits() -> Vec<Scalar> {
    width(1)
}

/// Returns the multiples of the generator by each of the exponents.
fn points() -> Vec<Vec<Scalar>> {
    let point = |factor: Scalar| {
        let point = EmbeddedGroupAffine::generator() * Fr(factor);
        match (point.x(), point.y()) {
            (Some(x), Some(y)) => vec![x.0, y.0],
            _ => vec![Scalar::from(0), Scalar::from(1)],
        }
    };
    exponents().into_iter().map(point).collect()
}

fn pairs<T: Clone>(values: &[T]) -> Vec<(T, T)> {
    let with = |a: &T| {
        values
            .iter()
            .map(|b| (a.clone(), b.clone()))
            .collect::<Vec<_>>()
    };
    values.iter().flat_map(with).collect()
}

impl Wire {
    pub fn size(ty: &str) -> usize {
        match ty {
            POINT => 2,
            BYTES => 32,
            _ => 1,
        }
    }

    pub fn decimals(&self) -> Vec<String> {
        if self.ty == EXPONENT {
            let bits = self.cells.iter().rev();
            let whole = bits.fold(BigUint::ZERO, |sum, cell| (sum << 1u8) + number(*cell));
            return vec![whole.to_string()];
        }
        self.cells
            .iter()
            .map(|cell| number(*cell).to_string())
            .collect()
    }
}

pub struct Row {
    pub json: Json,
    outputs: Vec<Output>,
}

pub struct Group {
    pub kind: &'static str,
    pub inputs: Vec<Input>,
    pub rows: Vec<Row>,
    pub hashed: Vec<&'static str>,
    pub allowed: bool,
}

/// Returns a step that reads a wire, because a wire that no step reads has no cell.
fn used(name: &str, ty: &str) -> Json {
    let output = format!("{name}_used");
    match ty {
        NATIVE => json!({"op": "mul", "a": name, "b": name, "output": output}),
        BOOL => json!({"op": "or", "inputs": [name, name], "output": output}),
        EXPONENT => json!({"op": "ec_mul_generator", "scalar": name, "output": output}),
        _ => json!({"op": "test_eq", "a": name, "b": name, "output": output}),
    }
}

impl Group {
    pub fn types(&self) -> BTreeMap<String, &'static str> {
        let inputs = self.inputs.iter().map(|(name, ty, _)| (*name, *ty));
        let outputs = self.rows.iter().flat_map(|row| row.outputs.iter().copied());
        inputs
            .chain(outputs)
            .map(|(name, ty)| (name.to_owned(), ty))
            .collect()
    }

    fn given(&self) -> impl Iterator<Item = Output> {
        let written = |name: &str| self.rows.iter().any(|row| row.json["output"] == *name);
        let inputs = self.inputs.iter().map(|(name, ty, _)| (*name, *ty));
        inputs.filter(move |(name, _)| !written(name))
    }

    pub fn kinds(&self) -> Json {
        self.given().map(|(name, ty)| json!([name, ty])).collect()
    }

    pub fn case(&self) -> String {
        let value = |cells: &[Scalar]| {
            cells
                .iter()
                .map(|cell| number(*cell).to_string())
                .collect::<Vec<_>>()
                .join(",")
        };
        let inputs = self
            .inputs
            .iter()
            .map(|(name, _, cells)| format!("{name}={}", value(cells)));
        let rows = self.rows.iter().map(|row| row.json.to_string());
        rows.chain(inputs).collect::<Vec<_>>().join(" ")
    }

    pub fn circuit(&self) -> Json {
        let input =
            |(name, ty)| json!({"op": "private_input", "type": ty, "guard": null, "output": name});
        let mut steps: Vec<Json> = self.given().map(input).collect();
        steps.extend(self.rows.iter().map(|row| row.json.clone()));
        steps.extend(self.types().iter().map(|(name, ty)| used(name, ty)));
        let returned = steps.iter().any(|step| step["op"] == "output");
        if !returned {
            steps.push(json!({"op": "output", "vals": []}));
        }
        let outputs = if returned { vec![NATIVE] } else { vec![] };
        json!({"version": zkir_version(), "inputs": [], "outputs": outputs,
            "do_communications_commitment": false, "instructions": steps})
    }

    pub fn statement(&self, wires: &Wires) -> Vec<Scalar> {
        let mut statement = vec![Scalar::from(BINDING)];
        if self.kind == "impact" {
            statement.push(wires["%g"].cells[0] * wires["%x"].cells[0]);
        }
        statement
    }
}

fn row(json: Json, outputs: &[Output]) -> Row {
    Row {
        json,
        outputs: outputs.to_vec(),
    }
}

fn group(kind: &'static str, inputs: Vec<Input>, rows: Vec<Row>) -> Group {
    Group {
        kind,
        inputs,
        rows,
        hashed: vec![],
        allowed: true,
    }
}

fn native(name: &'static str, value: Scalar) -> Input {
    (name, NATIVE, vec![value])
}

const R: [Output; 1] = [("%r", NATIVE)];

fn binary(op: &str) -> Row {
    row(json!({"op": op, "a": "%a", "b": "%b", "output": "%r"}), &R)
}

fn arithmetic() -> Vec<Group> {
    let mut all = vec![];
    for (a, b) in pairs(&fields()) {
        for op in ["add", "mul", "test_eq"] {
            all.push(group(
                op,
                vec![native("%a", a), native("%b", b)],
                vec![binary(op)],
            ));
        }
    }
    for a in fields() {
        let neg = json!({"op": "neg", "a": "%a", "output": "%r"});
        all.push(group("neg", vec![native("%a", a)], vec![row(neg, &R)]));
        let equal = json!({"op": "constrain_eq", "a": "%a", "b": "%b"});
        let inputs = vec![native("%a", a), native("%b", a)];
        all.push(group("constrain_eq", inputs, vec![row(equal, &[])]));
        let output = json!({"op": "output", "vals": ["%a"]});
        all.push(group(
            "output",
            vec![native("%a", a)],
            vec![row(output, &[])],
        ));
        for op in ["private_input", "public_input"] {
            let json = json!({"op": op, "type": NATIVE, "guard": null, "output": "%r"});
            all.push(group(op, vec![native("%r", a)], vec![row(json, &[])]));
        }
    }
    all
}

fn guarded() -> Vec<Group> {
    let mut all = vec![];
    for bit in bits() {
        for x in fields() {
            let impact = json!({"op": "impact", "guard": "%g", "inputs": ["%x"]});
            let inputs = vec![native("%g", bit), native("%x", x)];
            all.push(group("impact", inputs, vec![row(impact, &[])]));
            let read = json!({"op": "public_input", "type": NATIVE, "guard": "%g", "output": "%r"});
            let inputs = vec![native("%g", bit), native("%r", bit * x)];
            all.push(group("public_input", inputs, vec![row(read, &[])]));
            for b in fields() {
                let json =
                    json!({"op": "cond_select", "bit": "%c", "a": "%a", "b": "%b", "output": "%r"});
                let inputs = vec![native("%c", bit), native("%a", x), native("%b", b)];
                all.push(group("cond_select", inputs, vec![row(json, &R)]));
            }
        }
    }
    all
}

fn bools() -> Vec<Group> {
    let mut all = vec![];
    let bit = |name, value| (name, BOOL, vec![value]);
    for a in bits() {
        let not = json!({"op": "not", "a": "%a", "output": "%r"});
        all.push(group("not", vec![native("%a", a)], vec![row(not, &R)]));
        let boolean = json!({"op": "constrain_to_boolean", "val": "%a"});
        all.push(group(
            "constrain_to_boolean",
            vec![native("%a", a)],
            vec![row(boolean, &[])],
        ));
        let encode = json!({"op": "encode", "input": "%a", "outputs": ["%r"]});
        all.push(group(
            "encode of a Bool",
            vec![bit("%a", a)],
            vec![row(encode, &R)],
        ));
        let text = if a == Scalar::from(0) { "0x00" } else { "0x01" };
        let load = json!({"op": "load_constant", "type": BOOL, "encoding": [text], "output": "%z"});
        all.push(group(
            "load_constant",
            vec![],
            vec![row(load, &[("%z", BOOL)])],
        ));
    }
    for (a, b) in pairs(&bits()) {
        for op in ["and", "or", "xor"] {
            let json = json!({"op": op, "inputs": ["%a", "%b"], "output": "%z"});
            let inputs = vec![bit("%a", a), bit("%b", b)];
            all.push(group(op, inputs, vec![row(json, &[("%z", BOOL)])]));
        }
    }
    all
}

fn ranges() -> Vec<Group> {
    let mut all = vec![];
    for bits in [1, 5, 8, 64, 247, 248] {
        for value in width(bits) {
            let json = json!({"op": "constrain_bits", "val": "%a", "bits": bits});
            all.push(group(
                "constrain_bits",
                vec![native("%a", value)],
                vec![row(json, &[])],
            ));
        }
        for (a, b) in pairs(&width(bits)) {
            let json =
                json!({"op": "less_than", "a": "%a", "b": "%b", "bits": bits, "output": "%r"});
            let inputs = vec![native("%a", a), native("%b", b)];
            all.push(group("less_than", inputs, vec![row(json, &R)]));
        }
    }
    all
}

fn assertion(a: Scalar, b: Scalar) -> Group {
    let assert = row(json!({"op": "assert", "cond": "%r"}), &[]);
    let inputs = vec![native("%a", a), native("%b", b)];
    let rows = vec![binary("test_eq"), assert];
    Group {
        allowed: a == b,
        ..group("assert", inputs, rows)
    }
}

fn curve() -> Vec<Group> {
    let mut all = vec![];
    let result = [("%r", POINT)];
    for (p, q) in pairs(&points()) {
        let inputs = || vec![("%a", POINT, p.clone()), ("%b", POINT, q.clone())];
        let add = json!({"op": "add", "a": "%a", "b": "%b", "output": "%r"});
        all.push(group("add of points", inputs(), vec![row(add, &result)]));
        all.push(group(
            "test_eq of points",
            inputs(),
            vec![binary("test_eq")],
        ));
    }
    for p in points() {
        let inputs = || vec![("%p", POINT, p.clone())];
        let neg = json!({"op": "neg", "a": "%p", "output": "%r"});
        all.push(group("neg of a point", inputs(), vec![row(neg, &result)]));
        let split = json!({"op": "into_coordinates", "point": "%p", "outputs": ["%x", "%y"]});
        let coordinates = [("%x", NATIVE), ("%y", NATIVE)];
        all.push(group(
            "into_coordinates",
            inputs(),
            vec![row(split, &coordinates)],
        ));
        let join = json!({"op": "from_coordinates", "inputs": ["%x", "%y"], "output": "%p"});
        let inputs = vec![native("%x", p[0]), native("%y", p[1])];
        all.push(group(
            "from_coordinates",
            inputs,
            vec![row(join, &[("%p", POINT)])],
        ));
        for s in exponents() {
            let mul = json!({"op": "ec_mul", "a": "%p", "scalar": "%s", "output": "%r"});
            let inputs = vec![("%p", POINT, p.clone()), ("%s", EXPONENT, vec![s])];
            all.push(group("ec_mul", inputs, vec![row(mul, &result)]));
        }
    }
    for s in exponents() {
        let inputs = || vec![("%s", EXPONENT, vec![s])];
        let mul = json!({"op": "ec_mul_generator", "scalar": "%s", "output": "%r"});
        all.push(group("ec_mul_generator", inputs(), vec![row(mul, &result)]));
        let encode = json!({"op": "encode", "input": "%s", "outputs": ["%r"]});
        all.push(group("encode of a scalar", inputs(), vec![row(encode, &R)]));
    }
    let around = [order() - 1u8, order(), order() + 1u8];
    for a in fields().into_iter().chain(around.iter().map(scalar)) {
        let json = json!({"op": "jubjub_scalar_from_native", "native": "%a", "output": "%s"});
        let rows = vec![row(json, &[("%s", EXPONENT)])];
        all.push(group(
            "jubjub_scalar_from_native",
            vec![native("%a", a)],
            rows,
        ));
    }
    all
}

fn hashes() -> Vec<Group> {
    let mut all = vec![];
    let atom = |value: Json| json!({"tag": "atom", "value": value});
    let digest = [("%d", BYTES)];
    let hash = |atom: Json, inputs: &[&str]| {
        let json = json!({"op": "persistent_hash", "alignment": [atom], "inputs": inputs,
            "output": "%d"});
        vec![row(json, &digest)]
    };
    let transient = |hashed: Vec<&'static str>| {
        let json = json!({"op": "transient_hash", "inputs": hashed, "output": "%r"});
        (vec![row(json, &R)], hashed)
    };
    for a in fields() {
        let bytes = json!({"op": "to_bytes", "input": "%a", "output": "%d"});
        all.push(group(
            "to_bytes",
            vec![native("%a", a)],
            vec![row(bytes, &digest)],
        ));
        let rows = hash(atom(json!({"tag": "field"})), &["%a"]);
        all.push(group(
            "persistent_hash of Field",
            vec![native("%a", a)],
            rows,
        ));
        for b in fields() {
            let inputs = vec![native("%a", a), native("%b", b)];
            let (rows, hashed) = transient(vec!["%a", "%b"]);
            all.push(Group {
                hashed,
                ..group("transient_hash", inputs, rows)
            });
        }
        let inputs = vec![
            native("%t", a),
            native("%a", a),
            native("%b", Scalar::from(5)),
        ];
        let (rows, hashed) = transient(vec!["%t", "%a", "%b"]);
        all.push(Group {
            hashed,
            ..group("transient_hash of three", inputs, rows)
        });
    }
    for low in width(248) {
        for high in width(8) {
            let limbs = json!({"op": "bytes_into_natives", "bytes": "%d", "outputs": ["%l", "%h"]});
            let outputs = [("%l", NATIVE), ("%h", NATIVE)];
            let inputs = vec![("%d", BYTES, vec![low, high])];
            all.push(group(
                "bytes_into_natives",
                inputs,
                vec![row(limbs, &outputs)],
            ));
            let rows = hash(atom(json!({"tag": "bytes", "length": 32})), &["%h", "%l"]);
            let inputs = vec![native("%h", high), native("%l", low)];
            all.push(group("persistent_hash of Bytes 32", inputs, rows));
        }
    }
    all
}

/// Returns every circuit with its inputs, of which only a false assertion is not allowed.
pub fn groups() -> Vec<Group> {
    let assertions = pairs(&fields())
        .into_iter()
        .map(|(a, b)| assertion(a, b))
        .collect();
    let all = [
        arithmetic(),
        guarded(),
        bools(),
        ranges(),
        assertions,
        curve(),
        hashes(),
    ];
    all.into_iter().flatten().collect()
}
