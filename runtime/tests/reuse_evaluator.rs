//! Runs the programs of `tests/ReuseEvaluator.lean` in the pinned ZKIR executor
//! and compares each verdict and each exposed value with the Lean evaluator.
//! `scripts/proofs/replay-reuse-evaluator.sh` runs both halves.

use std::{borrow::Cow, collections::BTreeMap, env, fs};

use noctium_runtime::load_circuit;
use serde_json::{Value, json};
use transient_crypto::{
    curve::Fr,
    proofs::{KeyLocation, ProofPreimage},
};

struct Case {
    seed: u64,
    rows: Vec<Value>,
    public: Vec<Fr>,
    private: Vec<Fr>,
    shown: Vec<Fr>,
    /// The last row fails, and the rows before it leave this much unread.
    unread: Option<(usize, usize)>,
}

fn field(text: &Value) -> Fr {
    let digits = text.as_str().and_then(|text| text.strip_prefix("0x"));
    let bytes = hex::decode(digits.expect("an immediate")).expect("hexadecimal digits");
    Fr::from_le_bytes(&bytes).expect("a canonical field element")
}

fn fields(case: &Value, name: &str) -> Vec<Fr> {
    let items = case[name].as_array().expect("a list of field elements");
    items.iter().map(field).collect()
}

fn read(line: &str) -> Case {
    let case: Value = serde_json::from_str(line).expect("one case for each line");
    let count = |index: usize| {
        let count = case["unread"][index].as_u64().expect("an unread count");
        usize::try_from(count).expect("a small count")
    };
    Case {
        seed: case["seed"].as_u64().expect("a seed"),
        rows: case["instructions"].as_array().expect("rows").clone(),
        public: fields(&case, "public"),
        private: fields(&case, "private"),
        shown: fields(&case, "shown"),
        unread: case["stopped"]
            .as_bool()
            .expect("a verdict")
            .then(|| (count(0), count(1))),
    }
}

/// Runs rows without proving. The error is the executor's own message.
fn run(rows: &[Value], public: &[Fr], private: &[Fr], shown: &[Fr]) -> Result<(), String> {
    let source = json!({"version": {"major":4,"minor":0}, "inputs": [], "outputs": [],
        "do_communications_commitment": false, "instructions": rows});
    let program = load_circuit(source.to_string().as_bytes()).expect("the program loads");
    let preimage = ProofPreimage {
        inputs: vec![],
        private_transcript: private.to_vec(),
        public_transcript_inputs: shown.to_vec(),
        public_transcript_outputs: public.to_vec(),
        binding_input: Fr::from(0u64),
        communications_commitment: None,
        key_location: KeyLocation(Cow::Borrowed("noctium/reuse-evaluator")),
        inner_proofs: vec![],
    };
    match preimage.check(program.as_ir()) {
        Ok(_) => Ok(()),
        Err(error) => Err(error.to_string()),
    }
}

/// Errors about the transcript, as opposed to an error of the row that ran.
fn is_transcript(message: &str) -> bool {
    message.contains("Transcripts not fully consumed")
        || message.contains("Public transcript input mismatch")
}

#[test]
#[ignore = "requires the programs of tests/ReuseEvaluator.lean in NOCTIUM_REUSE_EVALUATOR_CASES"]
fn the_lean_evaluator_agrees_with_the_pinned_executor() {
    let path = env::var_os("NOCTIUM_REUSE_EVALUATOR_CASES").expect("NOCTIUM_REUSE_EVALUATOR_CASES");
    let mut accepted = 0;
    let mut changed = 0;
    let mut rejected: BTreeMap<String, usize> = BTreeMap::new();
    for line in fs::read_to_string(path).expect("the cases").lines() {
        let case = read(line);
        let Some((public, private)) = case.unread else {
            run(&case.rows, &case.public, &case.private, &case.shown)
                .unwrap_or_else(|error| panic!("seed {} was rejected: {error}", case.seed));
            accepted += 1;
            for index in 0..case.shown.len() {
                let mut shown = case.shown.clone();
                shown[index] = shown[index] + Fr::from(1u64);
                let error = run(&case.rows, &case.public, &case.private, &shown)
                    .expect_err("a changed value is accepted");
                assert!(is_transcript(&error), "seed {}: {error}", case.seed);
                changed += 1;
            }
            continue;
        };
        let (last, before) = case.rows.split_last().expect("a row that fails");
        run(
            before,
            &case.public[..case.public.len() - public],
            &case.private[..case.private.len() - private],
            &case.shown,
        )
        .unwrap_or_else(|error| panic!("seed {} stopped early: {error}", case.seed));
        let error = run(&case.rows, &case.public, &case.private, &case.shown)
            .expect_err(&format!("seed {} was accepted: {last}", case.seed));
        assert!(!is_transcript(&error), "seed {}: {error}", case.seed);
        *rejected
            .entry(last["op"].as_str().expect("an operation").to_owned())
            .or_default() += 1;
    }
    assert!(
        accepted > 0 && !rejected.is_empty(),
        "the batch has one verdict"
    );
    println!("{accepted} accepted, {changed} changed values rejected, rejecting rows {rejected:?}");
}
