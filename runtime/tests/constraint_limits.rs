//! Moves inputs, ledger reads and results across the limits of their types.
//!
//! An ordinary host refuses these values before it makes a proof. A modified host does not, so
//! only the circuit can. Each test finds the constraint from the refusal, not from its place in
//! the circuit, and shows that the circuit accepts the value without this constraint.

#[path = "common/constraints.rs"]
mod constraints;
#[path = "common/refusal.rs"]
mod refusal;

use coin_structure::contract::ContractAddress;
use constraints::Relation;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{Execution, MODULUS, Plan, create_state, prepare};
use num_bigint::BigUint;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::{curve::Fr, proofs::ProofPreimage};

/// The number of scalars in the Jubjub subgroup.
const JUBJUB_ORDER: &str =
    "6554484396890773809930967563523245729705921265872317281365359162392183254199";

type Inputs = BTreeMap<String, Json>;

fn field(value: &BigUint) -> Fr {
    Fr::from_le_bytes(&value.to_bytes_le()).expect("a canonical field element")
}

fn decimal(value: &str) -> BigUint {
    value.parse().unwrap()
}

/// The largest field element, which stands for minus one.
fn minus_one() -> BigUint {
    decimal(MODULUS) - 1u8
}

fn bytes(value: &BigUint, width: usize) -> Json {
    let mut bytes = value.to_bytes_le();
    bytes.resize(width, 0);
    json!({"kind": "bytes", "values": bytes})
}

/// The largest value of each `UInt` type in the program. The first two are not one less than a
/// power of two, so the circuit needs a comparison as well as a width.
fn maxima() -> [(&'static str, BigUint); 5] {
    [
        ("254", 254u32.into()),
        ("1000", 1000u32.into()),
        ("8", 255u32.into()),
        ("248", (BigUint::from(1u8) << 248) - 1u8),
        ("0", 0u32.into()),
    ]
}

/// An honest call with zero in every value.
struct Call {
    relation: Relation,
    claim: Execution,
}

impl Call {
    fn new(entry: &str, inputs: &Inputs) -> Self {
        Self::with_scalar(entry, inputs, &0u8.into())
    }

    /// The same call after a contract stored this scalar.
    fn with_scalar(entry: &str, inputs: &Inputs, stored: &BigUint) -> Self {
        let directory = std::env::var_os("NOCTIUM_CONSTRAINT_LIMITS_DIR");
        let directory = PathBuf::from(directory.expect("NOCTIUM_CONSTRAINT_LIMITS_DIR"));
        let read = |kind| fs::read(directory.join(format!("ConstraintLimits.{entry}.{kind}")));
        let plan: Plan = serde_json::from_slice(&read("impact.json").unwrap()).unwrap();
        let relation = Relation::new(&read("zkir").unwrap());
        let zero = || json!("0");
        let state = Inputs::from([
            ("stored254".into(), zero()),
            ("stored1000".into(), zero()),
            ("stored8".into(), zero()),
            ("stored248".into(), zero()),
            ("stored0".into(), zero()),
            ("storedBool".into(), json!(false)),
            ("storedBytes".into(), bytes(&0u8.into(), 2)),
            ("storedScalar".into(), scalar(stored)),
        ]);
        let initial = create_state(&plan, &state).unwrap();
        let address = ContractAddress::default();
        let claim = prepare(&plan, inputs, &initial, &INITIAL_PARAMETERS, address).unwrap();
        let call = Self { relation, claim };
        call.accepts(&call.claim.preimage, "honest");
        call
    }

    /// The claim with another private value.
    fn private(&self, name: &str, value: &BigUint) -> ProofPreimage {
        let value = [field(value)];
        self.relation
            .with_input(&self.claim.preimage, "private_input", name, &value)
    }

    /// The claim with another public value, in each place that publishes it.
    fn public(&self, name: &str, value: &BigUint) -> ProofPreimage {
        self.publics(&[(name, value.clone())])
    }

    /// The claim with another public value, but with the same published values.
    fn read(&self, name: &str, value: &BigUint) -> ProofPreimage {
        let value = [field(value)];
        self.relation
            .with_input(&self.claim.preimage, "public_input", name, &value)
    }

    fn publics(&self, values: &[(&str, BigUint)]) -> ProofPreimage {
        let mut altered = self.claim.preimage.clone();
        for (name, value) in values {
            let value = field(value);
            let place = self.relation.offset("public_input", name);
            altered.public_transcript_outputs[place] = value;
            for place in self.relation.published(&self.claim, name) {
                altered.public_transcript_inputs[place] = value;
            }
        }
        altered
    }

    fn accepts(&self, altered: &ProofPreimage, name: &str) {
        altered
            .check(self.relation.without(&[]).as_ir())
            .expect(name);
        let satisfied = self.relation.satisfied(&[], &self.claim, altered, &[]);
        assert!(satisfied, "the constraint system refuses {name}");
    }

    fn refuses(&self, altered: &ProofPreimage, name: &str) {
        self.relation.constraints_refuse(&self.claim, altered, name);
    }

    /// Moves a value from zero to its maximum, and then one further.
    fn holds_at(&self, name: &str, maximum: &BigUint, alter: impl Fn(&BigUint) -> ProofPreimage) {
        self.accepts(&alter(maximum), &format!("{name} at its maximum"));
        self.refuses(
            &alter(&(maximum + 1u8)),
            &format!("{name} above its maximum"),
        );
        let wide = BigUint::from(1u8) << maximum.bits();
        if wide != maximum + 1u8 {
            refusal::refused_in(
                name,
                alter(&wide).check(self.relation.without(&[]).as_ir()),
                &format!("is not {}-bit", maximum.bits()),
            );
        }
    }

    /// The type has two values. Zero is the claim.
    fn holds_a_boolean(&self, name: &str, alter: impl Fn(&BigUint) -> ProofPreimage) {
        self.accepts(&alter(&1u8.into()), &format!("{name} is true"));
        for value in [2u8.into(), minus_one()] {
            self.refuses(&alter(&value), &format!("{name} is {value}"));
        }
    }
}

fn scalar(value: &BigUint) -> Json {
    json!({"kind": "jubjubScalar", "value": value.to_string()})
}

/// Without these constraints, a prover could use a value that the source type does not have. A
/// contract that trusts the type would then hash, store or return it.
#[test]
#[ignore = "requires fresh ConstraintLimits artifacts in NOCTIUM_CONSTRAINT_LIMITS_DIR"]
fn an_input_stays_within_its_type() {
    let mut inputs = Inputs::new();
    for side in ["private", "public"] {
        for (name, _) in maxima() {
            inputs.insert(format!("{side}{name}"), json!("0"));
        }
        inputs.insert(format!("{side}Bool"), json!(false));
    }
    let call = Call::new("inputs", &inputs);
    for (name, maximum) in maxima() {
        let input = format!("%input_private{name}");
        call.holds_at(&input, &maximum, |value| call.private(&input, value));
        let input = format!("%input_public{name}");
        call.holds_at(&input, &maximum, |value| call.public(&input, value));
    }
    let input = "%input_privateBool";
    call.holds_a_boolean(input, |value| call.private(input, value));
    let input = "%input_publicBool";
    call.holds_a_boolean(input, |value| call.public(input, value));
}

/// Without these constraints, a prover could use a value that the cell cannot hold.
#[test]
#[ignore = "requires fresh ConstraintLimits artifacts in NOCTIUM_CONSTRAINT_LIMITS_DIR"]
fn a_ledger_read_stays_within_its_type() {
    let call = Call::new("reads", &Inputs::new());
    for (name, maximum) in maxima() {
        let read = format!("%input_read{name}");
        call.holds_at(&read, &maximum, |value| call.public(&read, value));
    }
    let read = "%input_readBool";
    call.holds_a_boolean(read, |value| call.public(read, value));
    let read = "%input__noctium_bytes_readBytes_0";
    call.holds_at(read, &65535u32.into(), |value| call.public(read, value));
}

/// Without these constraints, at least eight field elements would stand for each scalar, and a
/// contract that hashes or stores the field element would see a different value for each.
#[test]
#[ignore = "requires fresh ConstraintLimits artifacts in NOCTIUM_CONSTRAINT_LIMITS_DIR"]
fn a_jubjub_scalar_stays_below_the_group_order() {
    let order = decimal(JUBJUB_ORDER);
    // The honest call takes the largest scalar.
    let largest = &order - 1u8;
    // Each multiple of the order below the modulus stands for zero, which the other call uses.
    let others = [order.clone(), &order * 8u8];
    let scalars = |value: &BigUint| {
        let names = ["privateScalar", "publicScalar"];
        Call::new(
            "scalars",
            &names.map(|name| (name.to_owned(), scalar(value))).into(),
        )
    };
    scalars(&largest);
    let call = scalars(&0u8.into());
    for other in &others {
        let input = "%input_privateScalar";
        call.refuses(&call.private(input, other), &format!("{input} is {other}"));
        // The call publishes the scalar, and zero is the only scalar that these elements give.
        let input = "%input_publicScalar";
        call.refuses(&call.read(input, other), &format!("{input} is {other}"));
    }

    Call::with_scalar("reads", &Inputs::new(), &largest);
    let call = Call::new("reads", &Inputs::new());
    for other in &others {
        let read = "%input_readScalar";
        call.refuses(&call.read(read, other), &format!("{read} is {other}"));
    }

    // The call returns the generator times this scalar, which is the same for all these elements.
    let input = "record.scalar.$curve0";
    let record = |value: &BigUint| {
        let inputs = [(input.to_owned(), json!(value.to_string()))];
        Call::new("record", &inputs.into())
    };
    record(&largest);
    let call = record(&0u8.into());
    for other in &others {
        let altered = call.private(&format!("%input_{input}"), other);
        call.refuses(&altered, &format!("{input} is {other}"));
    }
}

/// A call with zero in every byte string.
fn decoded() -> Call {
    let widths = [
        ("254", 2),
        ("1000", 2),
        ("8", 2),
        ("248", 32),
        ("Native", 33),
    ];
    let zero = |(name, width)| (format!("decoded{name}"), bytes(&0u8.into(), width));
    Call::new("decoded", &widths.map(zero).into())
}

/// Without these constraints, a number read from bytes could be larger than its type allows.
#[test]
#[ignore = "requires fresh ConstraintLimits artifacts in NOCTIUM_CONSTRAINT_LIMITS_DIR"]
fn a_number_from_bytes_stays_within_its_type() {
    let call = decoded();
    for (name, maximum) in maxima().into_iter().take(3) {
        let input = format!("%input__noctium_bytes_decoded{name}_0");
        call.holds_at(&input, &maximum, |value| call.public(&input, value));
    }
    // The first 31 bytes hold every number of this type. The last byte must be zero.
    let [high, low] =
        ["high", "low31"].map(|part| format!("%input__noctium_bytes32_decoded248_{part}"));
    let [_, _, _, (_, maximum), _] = maxima();
    call.accepts(&call.public(&low, &maximum), "31 full bytes");
    call.refuses(&call.public(&high, &1u8.into()), "byte 32");
}

/// Without these constraints, several byte strings would give the same field element, and a
/// contract that compares or stores the bytes would see different values.
#[test]
#[ignore = "requires fresh ConstraintLimits artifacts in NOCTIUM_CONSTRAINT_LIMITS_DIR"]
fn a_field_element_has_one_byte_string() {
    let call = decoded();
    let spelled = |value: &BigUint| {
        let low = value % (BigUint::from(1u8) << 248);
        let [high, rest] = [0, 1].map(|part| format!("%input__noctium_bytes_decodedNative_{part}"));
        call.publics(&[(&high, value >> 248), (&rest, low)])
    };
    call.accepts(&spelled(&minus_one()), "the largest field element");
    // The modulus stands for zero, which is the claim.
    call.refuses(&spelled(&decimal(MODULUS)), "the modulus");
    call.refuses(&spelled(&(BigUint::from(1u8) << 256)), "byte 33");
}

/// Without this constraint, a subtraction below zero would give a very large number.
#[test]
#[ignore = "requires fresh ConstraintLimits artifacts in NOCTIUM_CONSTRAINT_LIMITS_DIR"]
fn a_difference_and_a_narrow_sum_stay_within_their_type() {
    let one = || json!("1");
    let inputs = [("left".into(), one()), ("right".into(), one())];
    let call = Call::new("difference", &inputs.into());
    let [left, right] = ["%input_left", "%input_right"];
    call.accepts(&call.public(right, &0u8.into()), "one minus zero");
    call.refuses(&call.public(right, &2u8.into()), "one minus two");
    call.accepts(&call.public(left, &254u8.into()), "254 plus one");
    call.refuses(&call.public(left, &255u8.into()), "255 plus one");
}

/// Without this constraint, zero minus one would be the largest field element.
#[test]
#[ignore = "requires fresh ConstraintLimits artifacts in NOCTIUM_CONSTRAINT_LIMITS_DIR"]
fn a_bare_number_keeps_a_difference_within_its_type() {
    let call = Call::new("bareNumber", &[("value".into(), json!("1"))].into());
    let value = "%input_value";
    call.accepts(&call.public(value, &255u8.into()), "255 minus one");
    call.refuses(&call.public(value, &0u8.into()), "zero minus one");
}
