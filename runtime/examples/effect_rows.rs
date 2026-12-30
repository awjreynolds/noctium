use noctium_runtime::load_circuit;
use rand::{Rng, SeedableRng, rngs::StdRng};
use serde_json::json;
use std::borrow::Cow;
use transient_crypto::{
    curve::Fr,
    hash::transient_hash,
    proofs::{KeyLocation, ProofPreimage},
};

fn main() {
    let mut rng = StdRng::seed_from_u64(197);
    for i in 0..2048 {
        let bits = match i % 8 {
            0 => 248,
            1 => 255,
            2 => 256,
            _ => rng.gen_range(1..=64),
        };
        let value = rng.r#gen::<u64>();
        let mut rows = vec![
            json!({"op":"private_input","type":"Scalar<BLS12-381>","guard":null,"output":"%x"}),
        ];
        let wire = match i % 11 {
            0 => "%undefined",
            1 => {
                rows.push(json!({"op":"jubjub_scalar_from_native","native":"%x","output":"%s"}));
                "%s"
            }
            _ => "%x",
        };
        rows.push(json!({"op":"constrain_bits","val":wire,"bits":bits}));
        let x = Fr::from(value);
        emit("bits", vec![("%x", x)], rows, vec![x], vec![], vec![]);
    }
    families();
    isolated();
    special();
}

fn emit(
    family: &str,
    wires: Vec<(&str, Fr)>,
    mut rows: Vec<serde_json::Value>,
    private: Vec<Fr>,
    public: Vec<Fr>,
    impacts: Vec<Fr>,
) {
    rows.push(json!({"op":"output","vals":[]}));
    let relation = json!({
        "version":noctium_runtime::profile::zkir_version(),
        "inputs":[],"outputs":[],"do_communications_commitment":false,
        "instructions":rows
    });
    let circuit = load_circuit(relation.to_string().as_bytes()).unwrap();
    let result = ProofPreimage {
        inputs: vec![],
        private_transcript: private,
        public_transcript_inputs: impacts,
        public_transcript_outputs: public,
        binding_input: Fr::from(42),
        communications_commitment: None,
        key_location: KeyLocation(Cow::Borrowed("effect-rows")),
        inner_proofs: vec![],
    }
    .check(circuit.as_ir());
    let values = wires
        .into_iter()
        .map(|(k, v)| format!("{k}={}", noctium_runtime::field_decimal(v)))
        .collect::<Vec<_>>()
        .join(",");
    println!("{family}\t{values}\t{}\t{}", json!(rows), result.is_ok());
}

fn input(name: &str) -> serde_json::Value {
    json!({"op":"private_input","type":"Scalar<BLS12-381>","guard":null,"output":name})
}

fn families() {
    let one = Fr::from(1);
    let zero = Fr::from(0);
    let high = (0..248).fold(one, |x, _| x + x);
    for x in [high - one, high] {
        emit(
            "wide",
            vec![("%x", x)],
            vec![
                input("%x"),
                json!({"op":"constrain_bits","val":"%x","bits":248}),
            ],
            vec![x],
            vec![],
            vec![],
        );
    }
    for x in [zero, one] {
        for y in [zero, one] {
            for (op, r) in [
                ("add", x + y),
                ("mul", x * y),
                ("neg", -x),
                ("test_eq", Fr::from(u64::from(x == y))),
                ("not", one - x),
                ("cond_select", if x == one { y } else { x }),
                ("less_than", (one - x) * y),
                ("and", x * y),
                ("or", x + y - x * y),
                ("xor", x + y - x * y - x * y),
                ("encode", x),
                ("scalar", x),
                ("bytes", x),
                ("impact", x),
                ("public_input", x),
                ("guarded", x),
                ("boolean", x),
                ("assert", x),
            ] {
                for delta in [zero, one] {
                    let claim = r + delta;
                    let mut wires = vec![("%x", x), ("%y", y), ("%r", r), ("%claim", claim)];
                    let mut rows = vec![input("%x"), input("%y"), input("%claim")];
                    let mut public = vec![];
                    let mut impacts = vec![];
                    match op {
                        "and" | "or" | "xor" | "encode" => {
                            rows.extend([json!({"op":"load_constant","type":"Bool","encoding":["0x00"],"output":"%f"}),json!({"op":"load_constant","type":"Bool","encoding":["0x01"],"output":"%t"})]);
                            for (bit, out) in [("%x", "%a"), ("%y", "%b")] {
                                rows.push(json!({"op":"cond_select","bit":bit,"a":"%t","b":"%f","output":out}));
                            }
                            wires.extend([("%a", x), ("%b", y), ("%t", one), ("%f", zero)]);
                            if op != "encode" {
                                rows.push(json!({"op":op,"inputs":["%a","%b"],"output":"%z"}));
                                wires.extend([("%z", r), ("xor:%z", Fr::from(u64::from(x == y)))]);
                            }
                            rows.push(json!({"op":"encode","input":if op=="encode" {"%a"} else {"%z"},"outputs":["%r"]}));
                        }
                        "scalar" => rows.extend([
                            json!({"op":"jubjub_scalar_from_native","native":"%x","output":"%s"}),
                            json!({"op":"encode","input":"%s","outputs":["%r"]}),
                        ]),
                        "bytes" => {
                            rows.extend([json!({"op":"to_bytes","input":"%x","output":"%d"}),json!({"op":"bytes_into_natives","bytes":"%d","outputs":["%r","%hi"]})]);
                            wires.push(("%hi", zero));
                        }
                        "not" | "neg" => rows.push(json!({"op":op,"a":"%x","output":"%r"})),
                        "cond_select" => {
                            rows.push(json!({"op":op,"bit":"%x","a":"%y","b":"%x","output":"%r"}))
                        }
                        "less_than" => {
                            rows.push(json!({"op":op,"a":"%x","b":"%y","bits":1,"output":"%r"}))
                        }
                        "impact" | "guarded" | "public_input" | "assert" | "boolean" => {
                            match op {
                                "impact" | "guarded" => {
                                    let guard = if op == "impact" { "0x01" } else { "%y" };
                                    rows.push(json!({"op":"impact","guard":guard,"inputs":["%x"]}));
                                    if op == "impact" || y == one {
                                        impacts.push(x);
                                    }
                                }
                                "public_input" => {
                                    rows.push(json!({"op":op,"type":"Scalar<BLS12-381>","guard":null,"output":"%p"}));
                                    wires.push(("%p", x));
                                    public.push(x);
                                }
                                "assert" => rows.push(json!({"op":"assert","cond":"%x"})),
                                _ => rows.push(json!({"op":"constrain_to_boolean","val":"%x"})),
                            }
                            rows.push(json!({"op":"add","a":if op=="public_input" {"%p"} else {"%x"},"b":"0x00","output":"%r"}));
                        }
                        _ => rows.push(json!({"op":op,"a":"%x","b":"%y","output":"%r"})),
                    }
                    rows.push(json!({"op":"constrain_eq","a":"%r","b":"%claim"}));
                    emit(op, wires, rows, vec![x, y, claim], public, impacts);
                }
            }
        }
    }
}
fn isolated() {
    let two = Fr::from(2);
    for (family, row) in [
        ("assert", json!({"op":"assert","cond":"%x"})),
        ("boolean", json!({"op":"constrain_to_boolean","val":"%x"})),
    ] {
        emit(
            family,
            vec![("%x", two), ("%r", two), ("%claim", two)],
            vec![
                input("%x"),
                input("%claim"),
                row,
                json!({"op":"add","a":"%x","b":"0x00","output":"%r"}),
                json!({"op":"constrain_eq","a":"%r","b":"%claim"}),
            ],
            vec![two, two],
            vec![],
            vec![],
        );
    }
}

fn special() {
    use sha2::{Digest, Sha256};
    let zero = Fr::from(0);
    let one = Fr::from(1);
    for (bit, value) in [("0x00", zero), ("0x01", one)] {
        for claim in [zero, one] {
            emit(
                "literal_bool",
                vec![("%d", value), ("%claim", claim)],
                vec![
                    input("%claim"),
                    json!({"op":"cond_select","bit":bit,"a":"0x01","b":"0x00","output":"%d"}),
                    json!({"op":"constrain_eq","a":"%d","b":"%claim"}),
                ],
                vec![claim],
                vec![],
                vec![],
            );
        }
    }
    let two = Fr::from(2);
    let three = Fr::from(3);
    let wide = Fr::from(u64::MAX) + two;
    let digest = transient_hash(&[one, two, three]);
    for claim in [
        digest,
        digest + one,
        transient_hash(&[one, three, two]),
        transient_hash(&[two, one, three]),
    ] {
        emit(
            "transient_hash",
            vec![("%x", two), ("%d", digest), ("%claim", claim)],
            vec![
                input("%x"),
                input("%claim"),
                json!({"op":"transient_hash","inputs":["0x01","%x","0x03"],"output":"%d"}),
                json!({"op":"constrain_eq","a":"%d","b":"%claim"}),
            ],
            vec![two, claim],
            vec![],
            vec![],
        );
    }
    for [domain, x, y] in [[one, -one, three], [wide, two, three]] {
        let digest = transient_hash(&[domain, x, y]);
        for claim in [digest, digest + one] {
            emit(
                "transient_hash",
                vec![
                    ("%domain", domain),
                    ("%x", x),
                    ("%y", y),
                    ("%d", digest),
                    ("%claim", claim),
                ],
                vec![
                    input("%domain"),
                    input("%x"),
                    input("%y"),
                    input("%claim"),
                    json!({"op":"transient_hash","inputs":["%domain","%x","%y"],"output":"%d"}),
                    json!({"op":"constrain_eq","a":"%d","b":"%claim"}),
                ],
                vec![domain, x, y, claim],
                vec![],
                vec![],
            );
        }
    }
    let hash = Sha256::digest([0u8; 32]);
    let lo = hash[..31]
        .iter()
        .rev()
        .fold(zero, |v, b| v * Fr::from(256) + Fr::from(*b as u64));
    let hi = Fr::from(hash[31] as u64);
    for delta in [zero, one] {
        emit(
            "hash",
            vec![
                ("%x", zero),
                ("%lo", lo),
                ("%hi", hi),
                ("%claim", lo + delta),
            ],
            vec![
                input("%x"),
                input("%claim"),
                json!({"op":"persistent_hash","alignment":[{"tag":"atom","value":{"tag":"field"}}],"inputs":["%x"],"output":"%d"}),
                json!({"op":"bytes_into_natives","bytes":"%d","outputs":["%lo","%hi"]}),
                json!({"op":"constrain_eq","a":"%lo","b":"%claim"}),
            ],
            vec![zero, lo + delta],
            vec![],
            vec![],
        );
        emit(
            "curve",
            vec![
                ("%x", zero),
                ("%y", one),
                ("%claim", one + delta),
                ("%u", zero),
                ("%v", one),
                ("%same", one),
            ],
            vec![
                input("%x"),
                input("%y"),
                input("%claim"),
                json!({"op":"from_coordinates","inputs":["%x","%y"],"output":"%p"}),
                json!({"op":"jubjub_scalar_from_native","native":"%x","output":"%s"}),
                json!({"op":"ec_mul_generator","scalar":"%s","output":"%g"}),
                json!({"op":"ec_mul","scalar":"%s","a":"%p","output":"%a"}),
                json!({"op":"neg","a":"%a","output":"%n"}),
                json!({"op":"add","a":"%g","b":"%n","output":"%b"}),
                json!({"op":"test_eq","a":"%b","b":"%p","output":"%same"}),
                json!({"op":"into_coordinates","point":"%b","outputs":["%u","%v"]}),
                json!({"op":"constrain_eq","a":"%u","b":"%x"}),
                json!({"op":"constrain_eq","a":"%v","b":"%claim"}),
                json!({"op":"constrain_eq","a":"%same","b":"%claim"}),
            ],
            vec![zero, one, one + delta],
            vec![],
            vec![],
        );
        emit(
            "conditional",
            vec![("%x", one), ("%p", one), ("%claim", one + delta)],
            vec![
                input("%x"),
                input("%claim"),
                json!({"op":"public_input","type":"Scalar<BLS12-381>","guard":"%x","output":"%p"}),
                json!({"op":"constrain_eq","a":"%p","b":"%claim"}),
            ],
            vec![one, one + delta],
            vec![one],
            vec![],
        );
    }
}
