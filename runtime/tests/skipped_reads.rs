#[path = "common/constraints.rs"]
mod constraints;
#[path = "common/refusal.rs"]
mod refusal;

use constraints::Relation;
use futures::executor::block_on;
use noctium_runtime::{
    CheckedCircuit, Execution, Plan, check,
    constructor::construct_state,
    foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignUnaryOp, ForeignValue},
    load_circuit, prepare,
    proof::TrustedParameters,
};
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::{Value as Json, json};
use std::collections::{BTreeMap, BTreeSet};
use transient_crypto::{
    curve::{EmbeddedGroupAffine, Fr},
    hash::transient_commit,
    proofs::{ParamsVerifier, Zkir},
};

const K9_SRS_SHA256: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";

struct Emitted {
    plan: String,
    circuit: &'static [u8],
}

#[derive(Clone, Copy)]
enum Chosen {
    Number(u64),
    Foreign(ForeignFamily, ForeignRole),
}

impl Chosen {
    fn encoded(self) -> Vec<Fr> {
        match self {
            Self::Number(number) => vec![Fr::from(number)],
            Self::Foreign(family, role) => {
                let one_of = |role| {
                    let ty = ForeignType::new(family, role);
                    let mut bytes = vec![0; ty.byte_len()];
                    bytes[0] = 1;
                    ForeignValue::from_bytes(ty, &bytes).unwrap()
                };
                let value = match role {
                    ForeignRole::Base | ForeignRole::Scalar => one_of(role),
                    ForeignRole::Point => one_of(ForeignRole::Scalar)
                        .unary(ForeignUnaryOp::MulGenerator)
                        .unwrap(),
                };
                value.encode().unwrap()
            }
        }
    }

    fn default(self) -> Vec<Fr> {
        match self {
            Self::Number(_) => vec![Fr::from(0u64)],
            Self::Foreign(family, role) => ForeignValue::zero(ForeignType::new(family, role))
                .unwrap()
                .encode()
                .unwrap(),
        }
    }
}

enum Defence {
    Pin,
    Mask,
}

struct Input {
    name: String,
    default: Vec<Fr>,
    chosen: Vec<Fr>,
}

struct Case {
    defence: Defence,
    inputs: Vec<Input>,
}

fn pinned(name: &str, chosen: Chosen) -> Case {
    let input = Input {
        name: format!("%input_{name}"),
        default: chosen.default(),
        chosen: chosen.encoded(),
    };
    Case {
        defence: Defence::Pin,
        inputs: vec![input],
    }
}

fn masked_chunk(name: &str, chunk: usize) -> Case {
    let input = Input {
        name: format!("%input__noctium_bytes_{name}_{chunk}"),
        default: vec![Fr::from(0u64)],
        chosen: vec![Fr::from(7u64)],
    };
    Case {
        defence: Defence::Mask,
        inputs: vec![input],
    }
}

fn masked_point(name: &str) -> Case {
    let generator = EmbeddedGroupAffine::generator();
    let coordinates = [generator.x().unwrap(), generator.y().unwrap()];
    let inputs = coordinates.into_iter().enumerate().map(|(index, chosen)| {
        let identity = [0u64, 1][index];
        Input {
            name: format!("%input__noctium_jubjub_read_{name}_{index}"),
            default: vec![Fr::from(identity)],
            chosen: vec![chosen],
        }
    });
    Case {
        defence: Defence::Mask,
        inputs: inputs.collect(),
    }
}

fn skipped_call(plan: &Plan) -> anyhow::Result<Execution> {
    prepare(
        plan,
        &BTreeMap::from([("enabled".into(), json!(false))]),
        &construct_state(plan, &BTreeMap::new())?,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
}

struct SkippedCall {
    circuit: CheckedCircuit,
    relation: Relation,
    honest: Execution,
    cases: Vec<Case>,
}

impl SkippedCall {
    fn new(emitted: &Emitted, cases: Vec<Case>) -> Self {
        let plan: Plan = serde_json::from_str(&emitted.plan).unwrap();
        let honest = skipped_call(&plan).unwrap();
        let circuit = load_circuit(emitted.circuit).unwrap();
        let skipped = instructions(emitted.circuit)
            .iter()
            .filter(|step| step["op"] == "public_input" && !step["guard"].is_null())
            .map(|step| step["output"].as_str().unwrap().to_owned())
            .collect::<Vec<_>>();
        let covered = cases.iter().flat_map(|case| &case.inputs);
        let covered = covered.map(|input| input.name.clone());
        assert_eq!(skipped, covered.collect::<Vec<_>>());
        Self {
            circuit,
            relation: Relation::new(emitted.circuit),
            honest,
            cases,
        }
    }

    fn publishes_its_defaults(&self) {
        check(&self.honest, &self.circuit).unwrap();
        let (commitment, _) = self.honest.preimage.communications_commitment.unwrap();
        assert_eq!(self.commitment(None), commitment);
        assert!(self.satisfied(&[], None, None));
    }

    fn inputs(&self, changed: Option<usize>) -> impl Iterator<Item = (bool, &Input)> {
        let cases = self.cases.iter().enumerate();
        cases.flat_map(move |(index, case)| {
            let is_changed = changed == Some(index);
            case.inputs.iter().map(move |input| (is_changed, input))
        })
    }

    fn commitment(&self, returned: Option<usize>) -> Fr {
        let (_, opening) = self.honest.preimage.communications_commitment.unwrap();
        let fields = self.inputs(returned).flat_map(|(is_chosen, input)| {
            if is_chosen {
                input.chosen.clone()
            } else {
                input.default.clone()
            }
        });
        transient_commit(&fields.collect::<Vec<_>>(), opening)
    }

    fn satisfied(&self, removed: &[usize], read: Option<usize>, returned: Option<usize>) -> bool {
        let mut preimage = self.honest.preimage.clone();
        let (_, opening) = preimage.communications_commitment.unwrap();
        preimage.communications_commitment = Some((self.commitment(returned), opening));
        let reads = self.inputs(read).map(|(is_chosen, input)| {
            let value = if is_chosen {
                &input.chosen
            } else {
                &input.default
            };
            (input.name.as_str(), value.clone())
        });
        let reads = reads.collect::<Vec<_>>();
        self.relation
            .satisfied(removed, &self.honest, &preimage, &reads)
    }

    fn is_pinned(&self, case: usize) {
        let input = &self.cases[case].inputs[0].name;
        assert!(
            !self.satisfied(&[], Some(case), Some(case)),
            "a skipped read returns a chosen value: {input}"
        );
        let pin = first_assertion_on(&self.circuit, input);
        assert!(
            self.satisfied(&[pin], Some(case), Some(case)),
            "refused for another reason: {input}"
        );
    }

    fn is_masked(&self, case: usize) {
        let input = &self.cases[case].inputs[0].name;
        assert!(
            !self.satisfied(&[], Some(case), Some(case)),
            "a skipped read returns a chosen value: {input}"
        );
        assert!(
            self.satisfied(&[], Some(case), None),
            "a skipped read changes the public statement: {input}"
        );
    }
}

fn instructions(circuit: &[u8]) -> Vec<Json> {
    let circuit: Json = serde_json::from_slice(circuit).unwrap();
    circuit["instructions"].as_array().unwrap().clone()
}

fn first_assertion_on(circuit: &CheckedCircuit, input: &str) -> usize {
    let mut derived = BTreeSet::from([input.to_owned()]);
    for (index, step) in circuit.instructions.iter().enumerate() {
        let step = serde_json::to_value(step).unwrap();
        let (mut reads, mut writes) = (vec![], vec![]);
        for (field, value) in step.as_object().unwrap() {
            let values = value.as_array().cloned().unwrap_or(vec![value.clone()]);
            let names = values.iter().filter_map(Json::as_str).map(str::to_owned);
            if ["output", "outputs"].contains(&field.as_str()) {
                writes.extend(names);
            } else {
                reads.extend(names);
            }
        }
        if reads.iter().any(|name| derived.contains(name)) {
            if step["op"] == "assert" {
                return index;
            }
            derived.extend(writes);
        }
    }
    panic!("no assertion on {input}");
}

fn check_each(emitted: &Emitted, cases: Vec<Case>) {
    let call = SkippedCall::new(emitted, cases);
    for (index, case) in call.cases.iter().enumerate() {
        match case.defence {
            Defence::Pin => call.is_pinned(index),
            Defence::Mask => call.is_masked(index),
        }
    }
    call.publishes_its_defaults();
}

fn record(name: &str) -> Vec<Case> {
    vec![
        pinned(&format!("{name}_amount"), Chosen::Number(7)),
        pinned(&format!("{name}_flag"), Chosen::Number(1)),
        pinned(&format!("{name}_count"), Chosen::Number(7)),
        masked_chunk(&format!("{name}_payload"), 0),
        masked_chunk(&format!("{name}_payload"), 1),
        masked_point(&format!("{name}_holder")),
    ]
}

#[test]
fn a_skipped_read_of_each_type_publishes_only_its_default() {
    let mut cases = vec![
        pinned("nativeRead", Chosen::Number(7)),
        pinned("flagRead", Chosen::Number(1)),
        pinned("countRead", Chosen::Number(7)),
        masked_chunk("shortRead", 0),
        masked_chunk("longRead", 0),
        masked_chunk("longRead", 1),
        pinned("jubjubScalarRead", Chosen::Number(7)),
        masked_point("jubjubPointRead"),
    ];
    for (family, prefix) in [
        (ForeignFamily::Secp256k1, "secp"),
        (ForeignFamily::Secp256r1, "p256"),
        (ForeignFamily::Curve25519, "edwards"),
    ] {
        for (role, suffix) in [
            (ForeignRole::Base, "Base"),
            (ForeignRole::Scalar, "Scalar"),
            (ForeignRole::Point, "Point"),
        ] {
            let name = format!("{prefix}{suffix}Read");
            cases.push(pinned(&name, Chosen::Foreign(family, role)));
        }
    }
    cases.extend(record("recordRead"));
    cases.extend(record("nestedRead"));
    let emitted = Emitted {
        plan: include_str!("fixtures/skipped-reads/321/SkippedReads.inspect.impact.json").into(),
        circuit: include_bytes!("fixtures/skipped-reads/321/SkippedReads.inspect.zkir"),
    };
    check_each(&emitted, cases);
}

fn opaque_reads() -> Emitted {
    Emitted {
        plan: include_str!(
            "fixtures/skipped-opaque-reads/321/SkippedOpaqueReads.inspect.impact.json"
        )
        .into(),
        circuit: include_bytes!(
            "fixtures/skipped-opaque-reads/321/SkippedOpaqueReads.inspect.zkir"
        ),
    }
}

#[test]
fn a_skipped_read_of_an_opaque_value_publishes_only_its_default() {
    let cases =
        ["payloadRead", "textRead", "titleRead"].map(|name| pinned(name, Chosen::Number(7)));
    check_each(&opaque_reads(), cases.into());
}

#[test]
fn a_skipped_text_read_needs_its_own_guarded_path_to_text() {
    let plan: Json = serde_json::from_str(&opaque_reads().plan).unwrap();
    let refused_after = |index: usize, change: &dyn Fn(&mut Json), reason: &str| {
        let mut plan = plan.clone();
        change(&mut plan["operations"][index]);
        let plan: Plan = serde_json::from_value(plan).unwrap();
        refused(skipped_call(&plan), reason);
    };
    let count = plan["operations"].as_array().unwrap().len();
    for (index, form, slot, reason) in [
        (
            count - 5,
            "indexPath",
            0,
            "typed ledger type differs from state schema",
        ),
        (
            count - 2,
            "index",
            1,
            "typed tree path does not select a scalar leaf",
        ),
    ] {
        assert_eq!(plan["operations"][index]["operation"]["op"], form);
        refused_after(
            index,
            &|index| index["operation"]["slot"] = json!(slot),
            reason,
        );
        refused_after(
            index,
            &|index| index["operation"] = json!({"op": "dup"}),
            "OpaqueString read has no state path",
        );
        refused_after(
            index,
            &|index| index["guard"] = json!({"tag": "bool", "value": false}),
            "OpaqueString read has no state path",
        );
    }
}

#[test]
#[ignore = "requires the official k9 SRS in NOCTIUM_SKIPPED_READS_PROOF_PARAMETERS"]
fn a_call_that_skips_opaque_reads_proves() -> anyhow::Result<()> {
    let emitted = opaque_reads();
    let circuit = load_circuit(emitted.circuit)?;
    let call = skipped_call(&serde_json::from_str(&emitted.plan)?)?;
    check(&call, &circuit)?;
    let bytes = std::fs::read(std::env::var("NOCTIUM_SKIPPED_READS_PROOF_PARAMETERS")?)?;
    let parameters = TrustedParameters::from_bytes(&bytes, 9, K9_SRS_SHA256)?;
    let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
    let (proof, mut statement, _) =
        block_on(circuit.prove(OsRng, &parameters, prover_key, &call.preimage))?;
    let verifier = ParamsVerifier::read(bytes.as_slice())?;
    verifier_key.verify(&verifier, &proof, statement.iter().copied())?;
    statement[1] = statement[1] + Fr::from(1u64);
    refused(
        verifier_key.verify(&verifier, &proof, statement.iter().copied()),
        "Invalid outer proof",
    );
    Ok(())
}
