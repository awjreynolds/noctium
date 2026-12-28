#![allow(dead_code)]
//! Shows which constraint instruction of a circuit refuses an altered execution.
//!
//! Each altered preimage keeps the results of an honest execution. The full circuit must refuse
//! it at the named instruction, and the circuit without this instruction must accept it. A circuit
//! that lost this instruction then fails the test. Each test finds a constraint by all its
//! operands, with the exact width of a range check. It also names the constraints that no
//! execution can break. A circuit with more, fewer or other constraints therefore fails too.
//!
//! `check` runs the executor, which gives each skipped read its default value. It cannot see that
//! the assertion on a skipped read is missing, although a prover could then choose the value. Test
//! such a constraint with `bound_in_the_system`.

use midnight_proofs::{circuit::Value, dev::MockProver};
use midnight_zk_stdlib::MidnightCircuit;
use noctium_runtime::{
    CheckedCircuit, Execution, MODULUS, check, load_circuit,
    zkir::{
        Identifier, Preprocessed,
        ir_instructions::encode::decode_offcircuit,
        ir_types::{IrType, IrValue},
    },
};
use num_bigint::BigUint;
use serde_json::Value as Json;
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::Arc,
};
use transient_crypto::{
    curve::{Fr, outer},
    proofs::ProofPreimage,
};

const CONSTRAINTS: [&str; 4] = [
    "assert",
    "constrain_bits",
    "constrain_eq",
    "constrain_to_boolean",
];

/// A later instruction that refuses the same value as a constraint, and its error.
pub type Later = (&'static str, &'static str);
pub const INVERSE: Later = ("inv", "cannot invert zero");
pub const COORDINATES: Later = ("into_coordinates", "Cannot extract coordinates");
pub const BYTES: Later = ("bytes_from_natives", "must fit in the number of bytes");
pub const HASH: Later = ("persistent_hash", "did not match alignment");
pub const SELECTION: Later = ("cond_select", "Expected boolean");
pub const GUARD: Later = ("impact", "Expected boolean");
pub const ASSERTION: Later = ("assert", "Failed direct assertion");

/// What a test shows about one constraint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    Noticed,
    SystemOnly,
    Repeated,
    Constant,
}

/// The constraints in each class. Those that no execution can break have their identities here.
#[derive(Debug, Default)]
pub struct Classes<'a> {
    /// Only this instruction makes `check` refuse some execution.
    pub noticed: usize,
    /// Only the constraint system shows that a false witness needs this instruction.
    pub system_only: usize,
    /// This instruction refuses some execution. Without it, a later instruction does.
    pub repeated: usize,
    /// No input reaches the operands, or both operands are the same value.
    pub constant: &'a [&'a str],
    /// No test covers it. The test that lists it gives the reason.
    pub by_reading: &'a [&'a str],
}

pub struct Relation {
    source: Json,
    instructions: Vec<Json>,
    circuit: CheckedCircuit,
    classes: RefCell<BTreeMap<usize, Class>>,
}

impl Relation {
    pub fn new(circuit: &[u8]) -> Self {
        let mut source: Json = serde_json::from_slice(circuit).unwrap();
        Self {
            instructions: serde_json::from_value(source["instructions"].take()).unwrap(),
            source,
            circuit: load_circuit(circuit).unwrap(),
            classes: RefCell::default(),
        }
    }

    /// Compares the classes of all constraints, as shown by the calls on this relation.
    pub fn assert_classes(&self, expected: &Classes) {
        let classes = self.classes.borrow();
        let of = |class: Option<Class>| {
            let mut found = self.constraints().into_iter().collect::<Vec<_>>();
            found.retain(|constraint| classes.get(constraint).copied() == class);
            let mut found = found.iter().map(|c| self.identity(*c)).collect::<Vec<_>>();
            found.sort();
            found
        };
        let sorted = |names: &[&str]| {
            let mut names = names.iter().map(ToString::to_string).collect::<Vec<_>>();
            names.sort();
            names
        };
        assert_eq!(of(None), sorted(expected.by_reading), "by reading");
        assert_eq!(of(Some(Class::Constant)), sorted(expected.constant));
        assert_eq!(of(Some(Class::Noticed)).len(), expected.noticed);
        assert_eq!(of(Some(Class::SystemOnly)).len(), expected.system_only);
        assert_eq!(of(Some(Class::Repeated)).len(), expected.repeated);
    }

    /// A constraint and its operands. An assertion also shows the comparison that it reads.
    fn identity(&self, constraint: usize) -> String {
        let step = &self.instructions[constraint];
        let operands = ["val", "bits", "a", "b"].iter().map(|field| &step[field]);
        let mut parts = vec![step["op"].as_str().unwrap().to_owned()];
        parts.extend(operands.filter(|value| !value.is_null()).map(plain));
        if step["op"] == "assert" {
            parts.push(self.condition(&step["cond"]));
        }
        parts.join(" ")
    }

    /// The comparison behind a value. `a == b == 0x00` means that a and b differ.
    fn condition(&self, value: &Json) -> String {
        let mut steps = self.instructions.iter();
        let Some(step) = steps.find(|step| !value.is_null() && step["output"] == *value) else {
            return plain(value);
        };
        match step["op"].as_str().unwrap() {
            "not" => format!("not({})", self.condition(&step["a"])),
            "test_eq" => {
                let [a, b] = ["a", "b"].map(|side| self.condition(&step[side]));
                format!("{a} == {b}")
            }
            _ => plain(value),
        }
    }

    /// The only constraint with this identity.
    pub fn find(&self, identity: &str) -> usize {
        let mut found = self.constraints().into_iter().collect::<Vec<_>>();
        found.retain(|constraint| self.identity(*constraint) == identity);
        assert_eq!(found.len(), 1, "{identity}");
        found[0]
    }

    fn classify(&self, constraint: usize, class: Class) {
        assert!(self.constraints().contains(&constraint), "{constraint}");
        let earlier = self.classes.borrow_mut().insert(constraint, class);
        assert!(
            earlier.is_none_or(|earlier| earlier == class),
            "{constraint} is both {earlier:?} and {class:?}"
        );
    }

    /// Classifies the constraints that hold for every input once they hold for one: no input
    /// reaches their operands, or they compare a value with itself.
    pub fn classify_constants(&self, claim: &Execution) {
        check(claim, &self.circuit).unwrap();
        let constraints = self.constraints();
        let mut constant = BTreeSet::new();
        let mut same = BTreeSet::new();
        for (index, step) in self.instructions.iter().enumerate() {
            let mut operands = vec![];
            let mut outputs = vec![];
            for (field, value) in step.as_object().unwrap() {
                let values = value
                    .as_array()
                    .map_or(std::slice::from_ref(value), Vec::as_slice);
                let names = values.iter().filter_map(Json::as_str);
                let names = names.filter(|name| name.starts_with('%'));
                match field.as_str() {
                    "output" | "outputs" => outputs.extend(names),
                    _ => operands.extend(names),
                }
            }
            let input = step["op"].as_str().unwrap().ends_with("_input");
            let fixed = !input && operands.iter().all(|name| constant.contains(name));
            if fixed {
                constant.extend(outputs);
            } else if step["op"] == "test_eq" && step["a"] == step["b"] {
                same.extend(outputs);
            }
            let holds = fixed || operands.iter().all(|name| same.contains(name));
            if holds && constraints.contains(&index) {
                self.classify(index, Class::Constant);
            }
        }
    }

    /// The positions of every instruction that only constrains a value.
    pub fn constraints(&self) -> BTreeSet<usize> {
        CONSTRAINTS
            .iter()
            .flat_map(|op| self.positions(op))
            .collect()
    }

    pub fn positions(&self, op: &str) -> Vec<usize> {
        let found = self.instructions.iter().enumerate();
        found
            .filter(|(_, step)| step["op"] == op)
            .map(|(index, _)| index)
            .collect()
    }

    /// The place of an input in the private or public transcript.
    pub fn offset(&self, op: &str, name: &str) -> usize {
        let mut offset = 0;
        for step in self.instructions.iter().filter(|step| step["op"] == op) {
            if step["output"] == name {
                return offset;
            }
            assert!(step["guard"].is_null(), "{name} follows a guarded input");
            let ty: IrType = serde_json::from_value(step["type"].clone()).unwrap();
            offset += ty.encoded_len();
        }
        panic!("no {op} named {name}");
    }

    /// The places of one operand among the values that active impact instructions publish.
    pub fn published(&self, claim: &Execution, operand: &str) -> Vec<usize> {
        let mut found = vec![];
        let mut offset = 0;
        let impacts = self.positions("impact");
        for (index, skipped) in impacts.iter().zip(&claim.activity_schedule) {
            if skipped.is_none() {
                let inputs = self.instructions[*index]["inputs"].as_array().unwrap();
                let named = inputs
                    .iter()
                    .enumerate()
                    .filter(|(_, input)| *input == operand);
                found.extend(named.map(|(place, _)| offset + place));
                offset += inputs.len();
            }
        }
        assert!(!found.is_empty(), "{operand} is not published");
        found
    }

    /// Replaces one value read from the private or public transcript.
    pub fn with_input(
        &self,
        preimage: &ProofPreimage,
        op: &str,
        name: &str,
        value: &[Fr],
    ) -> ProofPreimage {
        let mut altered = preimage.clone();
        let transcript = match op {
            "private_input" => &mut altered.private_transcript,
            _ => &mut altered.public_transcript_outputs,
        };
        let start = self.offset(op, name);
        transcript[start..start + value.len()].copy_from_slice(value);
        altered
    }

    /// Replaces a value read from the ledger and each place that publishes it.
    pub fn with_public(&self, claim: &Execution, name: &str, value: Fr) -> ProofPreimage {
        let mut altered = self.with_input(&claim.preimage, "public_input", name, &[value]);
        for place in self.published(claim, name) {
            altered.public_transcript_inputs[place] = value;
        }
        altered
    }

    pub fn without(&self, removed: &[usize]) -> CheckedCircuit {
        if removed.is_empty() {
            return self.circuit.clone();
        }
        let mut source = self.source.clone();
        source["instructions"] = self
            .instructions
            .iter()
            .enumerate()
            .filter(|(index, _)| !removed.contains(index))
            .map(|(_, step)| step.clone())
            .collect();
        load_circuit(source.to_string().as_bytes()).unwrap()
    }

    /// The instruction at which the executor refuses this preimage, and the error. None means that
    /// every instruction holds, although the results can still differ from the claim.
    fn refused_at(&self, removed: &[usize], preimage: &ProofPreimage) -> Option<(usize, String)> {
        const END: &str = "%after_the_last_instruction";
        let mut circuit = self.circuit.as_ir().clone();
        let end = serde_json::json!({"op": "assert", "cond": END});
        let end = serde_json::from_value(end).unwrap();
        let kept = (0..self.instructions.len()).filter(|index| !removed.contains(index));
        let kept = kept.collect::<Vec<_>>();
        let mut refused = |count: usize| {
            let steps = kept[..count].iter();
            let steps = steps.map(|index| self.circuit.instructions[*index].clone());
            circuit.instructions = Arc::new(steps.chain([Clone::clone(&end)]).collect());
            let error = format!("{:#}", preimage.check(&circuit).unwrap_err());
            (!error.contains(END)).then_some(error)
        };
        let error = refused(kept.len())?;
        let (mut holds, mut stops) = (0, kept.len());
        while stops - holds > 1 {
            let middle = holds.midpoint(stops);
            if refused(middle).is_some() {
                stops = middle;
            } else {
                holds = middle;
            }
        }
        Some((kept[holds], error))
    }

    /// Only the named constraint refuses this preimage of the claim.
    pub fn refused_only_by(
        &self,
        constraint: usize,
        claim: &mut Execution,
        altered: &ProofPreimage,
        name: &str,
    ) {
        assert!(!accepts(&self.circuit, claim, altered), "accepted: {name}");
        let refused = self.refused_at(&[], altered).map(|(index, _)| index);
        assert_eq!(refused, Some(constraint), "{name}");
        let accepted = accepts(&self.without(&[constraint]), claim, altered);
        assert!(accepted, "refused for another reason: {name}");
        self.classify(constraint, Class::Noticed);
    }

    /// Each named constraint refuses this preimage itself when the other named ones are missing.
    /// When all are missing, the named kind of instruction refuses it with the named error.
    pub fn refused_again(
        &self,
        constraints: &[usize],
        (later, cause): Later,
        altered: &ProofPreimage,
        name: &str,
    ) {
        for constraint in constraints {
            let mut others = constraints.to_vec();
            others.retain(|other| other != constraint);
            let refused = self.refused_at(&others, altered).map(|(index, _)| index);
            assert_eq!(refused, Some(*constraint), "{name}");
            self.classify(*constraint, Class::Repeated);
        }
        let refused = self.refused_at(constraints, altered);
        let (refused, error) = refused.unwrap_or_else(|| panic!("not repeated: {name}"));
        assert_eq!(self.instructions[refused]["op"], later, "{name}");
        assert!(error.contains(cause), "{name}: {error}");
    }

    pub fn refused_by_execution(&self, op: &str, cause: &str, altered: &ProofPreimage) {
        let (refused, error) = self.refused_at(&[], altered).expect("accepted");
        assert_eq!(self.instructions[refused]["op"], op, "{error}");
        assert!(error.contains(cause), "{error}");
    }

    /// Exactly one constraint refuses this preimage. Both the executor and the constraint system
    /// accept it without this constraint. The test needs no value names, so it can read a fresh
    /// emission. The claim gives only the operations that the call skips.
    pub fn one_constraint_refuses(&self, claim: &Execution, altered: &ProofPreimage, name: &str) {
        let refusing = self.constraints_refuse(claim, altered, name);
        assert_eq!(refusing, 1, "refused for another reason: {name}");
    }

    /// Only constraints refuse this preimage. Returns how many of them do. Both the executor and
    /// the constraint system accept it without these constraints.
    pub fn constraints_refuse(
        &self,
        claim: &Execution,
        altered: &ProofPreimage,
        name: &str,
    ) -> usize {
        let mut refusing = vec![];
        while let Some((index, error)) = self.refused_at(&refusing, altered) {
            assert!(self.constraints().contains(&index), "{name}: {error}");
            refusing.push(index);
        }
        assert!(!refusing.is_empty(), "accepted: {name}");
        let satisfied = |removed: &[usize]| self.satisfied(removed, claim, altered, &[]);
        assert!(!satisfied(&[]), "satisfied: {name}");
        assert!(satisfied(&refusing), "refused without them: {name}");
        refusing.len()
    }

    /// The constraint system refuses this false witness only because of the named constraint.
    /// Use this for a skipped read, whose missing assertion `check` cannot see.
    pub fn bound_in_the_system(
        &self,
        constraint: usize,
        claim: &Execution,
        preimage: &ProofPreimage,
        skipped: &[(&str, Vec<Fr>)],
    ) {
        assert!(!self.satisfied(&[], claim, preimage, skipped));
        assert!(self.satisfied(&[constraint], claim, preimage, skipped));
        self.classify(constraint, Class::SystemOnly);
    }

    /// Whether the constraint system accepts a preimage of the claim. The executor gives each
    /// input with a false guard its default value. A prover may choose the values in `skipped`.
    pub fn satisfied(
        &self,
        removed: &[usize],
        claim: &Execution,
        preimage: &ProofPreimage,
        skipped: &[(&str, Vec<Fr>)],
    ) -> bool {
        let circuit = self.without(removed);
        let statement = self.statement(claim, preimage);
        let witness = self.witness(preimage, statement.clone(), skipped);
        let instance = Value::known(statement.clone());
        let circuit = MidnightCircuit::new(circuit.as_ir(), instance, Value::known(witness), None);
        match MockProver::run(&circuit, vec![vec![], statement]) {
            Ok(prover) => prover.verify().is_ok(),
            // Two values share one cell, so no prover can give them different contents.
            Err(error) if format!("{error:?}").contains("error_if_known_and") => false,
            Err(error) => panic!("{error:?}"),
        }
    }

    /// The public values of an execution, with zeros for each skipped operation.
    fn statement(&self, claim: &Execution, preimage: &ProofPreimage) -> Vec<outer::Scalar> {
        let (commitment, _) = preimage.communications_commitment.unwrap();
        let mut statement = vec![preimage.binding_input, commitment];
        let mut supplied = preimage.public_transcript_inputs.iter().copied();
        let impacts = self.positions("impact");
        assert_eq!(impacts.len(), claim.activity_schedule.len());
        for (index, skipped) in impacts.iter().zip(&claim.activity_schedule) {
            let count = self.instructions[*index]["inputs"]
                .as_array()
                .unwrap()
                .len();
            match skipped {
                Some(_) => statement.extend(vec![Fr::from(0u64); count]),
                None => statement.extend(supplied.by_ref().take(count)),
            }
        }
        assert!(supplied.next().is_none());
        statement.into_iter().map(|value| value.0).collect()
    }

    fn witness(
        &self,
        preimage: &ProofPreimage,
        pis: Vec<outer::Scalar>,
        skipped: &[(&str, Vec<Fr>)],
    ) -> Preprocessed {
        let mut private = preimage.private_transcript.as_slice();
        let mut public = preimage.public_transcript_outputs.as_slice();
        let mut memory: HashMap<Identifier, IrValue> = HashMap::new();
        for step in &self.instructions {
            let transcript = match step["op"].as_str().unwrap() {
                "private_input" => &mut private,
                "public_input" => &mut public,
                _ => continue,
            };
            let ty: IrType = serde_json::from_value(step["type"].clone()).unwrap();
            let name = step["output"].as_str().unwrap();
            let raw = match skipped.iter().find(|(skipped, _)| *skipped == name) {
                Some((_, raw)) => raw.as_slice(),
                None => {
                    let (raw, rest) = transcript.split_at(ty.encoded_len());
                    *transcript = rest;
                    raw
                }
            };
            let name = serde_json::from_value(step["output"].clone()).unwrap();
            memory.insert(name, decode_offcircuit(raw, &ty).unwrap());
        }
        assert!(private.is_empty() && public.is_empty());
        let (commitment, opening) = preimage.communications_commitment.unwrap();
        Preprocessed {
            memory,
            pis,
            pi_skips: vec![],
            binding_input: preimage.binding_input.0,
            inner_proofs: vec![],
            comm_comm: Some((commitment.0, opening.0)),
        }
    }
}

fn plain(value: &Json) -> String {
    value
        .as_str()
        .map_or_else(|| value.to_string(), str::to_owned)
}

/// Checks another preimage of the claim, and then restores the claim.
pub fn accepts(circuit: &CheckedCircuit, claim: &mut Execution, preimage: &ProofPreimage) -> bool {
    let honest = std::mem::replace(&mut claim.preimage, preimage.clone());
    let accepted = check(claim, circuit).is_ok();
    claim.preimage = honest;
    accepted
}

/// Moves one byte outside its width and one other byte within its width, so that the packed
/// field element of at most 31 little-endian bytes stays the same. The byte gets the smallest
/// excess when the next byte is not zero. The last byte has no next one and gets a large value.
pub fn alias_byte(packed: &mut [Fr], byte: usize) {
    let zero = Fr::from(0u64);
    let other = (byte + 1..packed.len())
        .chain(0..byte)
        .find(|other| packed[*other] != zero)
        .expect("a second nonzero byte");
    packed[other] = packed[other] - Fr::from(1u64);
    let modulus = BigUint::parse_bytes(MODULUS.as_bytes(), 10).unwrap();
    let base = BigUint::from(256u64);
    let moved = if other > byte {
        base.pow((other - byte) as u32)
    } else {
        let inverse = base.modpow(&(&modulus - 2u8), &modulus);
        inverse.modpow(&BigUint::from(byte - other), &modulus)
    };
    packed[byte] = packed[byte] + Fr::from_le_bytes(&moved.to_bytes_le()).unwrap();
}
