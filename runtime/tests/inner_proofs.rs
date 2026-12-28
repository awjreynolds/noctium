use anyhow::Result;
use futures::executor::block_on;
use midnight_circuits::hash::poseidon::PoseidonState;
use midnight_circuits::instructions::{AssignmentInstructions, PublicInputInstructions};
use midnight_circuits::types::{AssignedBit, AssignedNative};
use midnight_curves::Fq;
use midnight_proofs::{
    circuit::{Layouter, Value},
    plonk,
    utils::SerdeFormat,
};
use midnight_zk_stdlib::{
    KZG, Relation, ZkStdLib, ZkStdLibArch, optimal_k, prove, setup_pk, setup_vk,
};
use noctium_runtime::{
    inner_proofs::{InnerCircuit, Witness},
    load_circuit,
};
use rand::rngs::OsRng;
use serde_json::{Value as Json, json};
use serialize::{Deserializable, Serializable};
use sha2::{Digest, Sha256};
use std::{io, path::PathBuf};
use transient_crypto::proofs::DeferredAccumulator;
use transient_crypto::{
    curve::Fr,
    proofs::{
        KeyLocation, PARAMS_VERIFIER, ParamsProver, ParamsProverProvider, ProofPreimage,
        accumulator_pi_len,
    },
};
use zkir::ir_instructions::accumulate::accumulate_offcircuit;
use zkir::ir_instructions::prepare_verification::{
    prepare_verification_incircuit, prepare_verification_offcircuit,
};

struct Files;
impl ParamsProverProvider for Files {
    async fn get_params(&self, k: u8) -> io::Result<ParamsProver> {
        let dir =
            PathBuf::from(std::env::var_os("MIDNIGHT_PP").expect("verified parameter directory"));
        let path = dir.join(format!("bls_midnight_2p{k}"));
        eprintln!("reading {}", path.display());
        ParamsProver::read(io::BufReader::new(std::fs::File::open(path)?))
    }
}

#[derive(Clone)]
enum Scalar {
    Leaf,
    Fixed(DeferredAccumulator),
    Recursive(Vec<u8>),
}

impl Relation for Scalar {
    type Instance = Vec<Fq>;
    type Witness = Vec<u8>;
    type Error = plonk::Error;

    fn format_instance(fields: &Vec<Fq>) -> Result<Vec<Fq>, plonk::Error> {
        Ok(fields.clone())
    }

    fn circuit(
        &self,
        lib: &ZkStdLib,
        layouter: &mut impl Layouter<Fq>,
        fields: Value<Vec<Fq>>,
        proof: Value<Vec<u8>>,
    ) -> Result<(), plonk::Error> {
        let value: AssignedNative<Fq> = if matches!(self, Self::Fixed(_)) {
            lib.assign_fixed(layouter, Fq::from(123))?
        } else {
            lib.assign(layouter, fields.map(|v| v[0]))?
        };
        lib.constrain_as_public_input(layouter, &value)?;
        if let Self::Fixed(acc) = self {
            for field in acc.as_public_input() {
                let cell: AssignedNative<Fq> = lib.assign_fixed(layouter, field)?;
                lib.constrain_as_public_input(layouter, &cell)?;
            }
        }
        if let Self::Recursive(child) = self {
            let guard: AssignedBit<Fq> = lib.assign_fixed(layouter, true)?;
            let deferred =
                prepare_verification_incircuit(lib, layouter, child, &[value], proof, &guard)?;
            let chip = lib.bls12_381();
            deferred.constrain_as_public_input(layouter, chip, chip.scalar_field_chip())?;
        }
        Ok(())
    }

    fn used_chips(&self) -> ZkStdLibArch {
        let recursive = matches!(self, Self::Recursive(_));
        ZkStdLibArch {
            poseidon: recursive,
            bls12_381: recursive,
            ..Default::default()
        }
    }
    fn write_relation<W: io::Write>(&self, out: &mut W) -> io::Result<()> {
        match self {
            Self::Leaf => 0u8.serialize(out),
            Self::Fixed(acc) => {
                1u8.serialize(out)?;
                acc.serialize(out)
            }
            Self::Recursive(child) => {
                2u8.serialize(out)?;
                child.serialize(out)
            }
        }
    }
    fn read_relation<R: io::Read>(input: &mut R) -> io::Result<Self> {
        match u8::deserialize(input, 0)? {
            0 => Ok(Self::Leaf),
            1 => Ok(Self::Fixed(DeferredAccumulator::deserialize(input, 0)?)),
            2 => Ok(Self::Recursive(Vec::deserialize(input, 0)?)),
            _ => Err(io::ErrorKind::InvalidData.into()),
        }
    }
}

fn poseidon(relation: Scalar, fields: Vec<Fq>, proof: Vec<u8>) -> Result<(Vec<u8>, Vec<u8>)> {
    let k = optimal_k(&relation) as u8;
    eprintln!("Poseidon k={k}");
    let params = block_on(Files.get_params(k))?;
    let vk = setup_vk::<_, KZG>(params.as_ref(), &relation);
    let mut key = vec![];
    vk.write(&mut key, SerdeFormat::Processed)?;
    let pk = setup_pk(&relation, &vk);
    let bytes =
        prove::<_, PoseidonState<Fq>, KZG>(params.as_ref(), &pk, &relation, &fields, proof, OsRng)?;
    eprintln!("Poseidon proof {} bytes", bytes.len());
    Ok((key, bytes))
}

fn base() -> Json {
    json!({"version":{"major":4,"minor":0},"inputs":[{"name":"%input_x","type":"Scalar<BLS12-381>"}],"outputs":[],"do_communications_commitment":false,"instructions":[
        {"op":"impact","guard":"0x01","inputs":["%input_x"]},{"op":"output","vals":[]}
    ]})
}

fn candidate(key: &[u8], carry: bool) -> Json {
    let mut ir = base();
    ir["inner_vks"] = json!([key]);
    let rows = ir["instructions"].as_array_mut().unwrap();
    let end = rows.pop().unwrap();
    rows.push(json!({"op":"inner_proof","guard":"0x01","output":"%p_0"}));
    let mut fields = vec!["%input_x".to_owned()];
    if carry {
        let tail: Vec<_> = (0..accumulator_pi_len())
            .map(|i| format!("%e_0_{i}"))
            .collect();
        rows.push(
            json!({"op":"private_input","guard":"0x01","type":"Accumulator","output":"%c_0"}),
        );
        rows.push(json!({"op":"encode","input":"%c_0","outputs":tail}));
        fields.extend(tail);
    }
    rows.push(json!({"op":"prepare_verification","guard":"0x01","proof":"%p_0","instance":fields,"vk_hash":format!("0x{}",hex::encode(Sha256::digest(key))),"output":"%a_0"}));
    if carry {
        rows.push(json!({"op":"accumulate","inputs":["%a_0","%c_0"],"output":"%a"}));
    }
    rows.push(json!({"op":"verify_accumulator","input":if carry {"%a"}else{"%a_0"}}));
    rows.push(end);
    ir
}

fn load(ir: &Json, key: &[u8], carry: bool) -> Result<InnerCircuit> {
    InnerCircuit::load(
        &serde_json::to_vec(ir)?,
        &load_circuit(serde_json::to_vec(&base())?.as_slice())?,
        Sha256::digest(key).into(),
        &[&["%input_x"]],
        carry,
    )
}

fn preimage(x: u64) -> ProofPreimage {
    ProofPreimage {
        binding_input: Fr::from(99),
        inputs: vec![Fr::from(x)],
        communications_commitment: None,
        public_transcript_inputs: vec![Fr::from(x)],
        public_transcript_outputs: vec![],
        private_transcript: vec![],
        inner_proofs: vec![],
        key_location: KeyLocation("scalar".into()),
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Example {
    Single,
    Fixed,
    Recursive,
}

fn run(example: Example) -> Result<()> {
    let fields = vec![Fq::from(123)];
    let (key, proof) = poseidon(Scalar::Leaf, fields.clone(), vec![])?;
    let deferred = prepare_verification_offcircuit(&key, &fields, &proof, true)?;
    assert!(deferred.check(&PARAMS_VERIFIER));
    let carry = example != Example::Single;
    let instance = if carry {
        [fields, deferred.as_public_input()].concat()
    } else {
        fields
    };
    let (key, proof) = match example {
        Example::Single => (key, proof),
        Example::Fixed => poseidon(Scalar::Fixed(deferred), instance.clone(), vec![])?,
        Example::Recursive => poseidon(Scalar::Recursive(key), instance.clone(), proof)?,
    };
    let ir = candidate(&key, carry);
    let circuit = load(&ir, &key, carry)?;
    let witness = Witness {
        proof: &proof,
        carried: carry.then_some(deferred),
    };
    let witnesses = &[witness];
    circuit.prepare(&preimage(123), witnesses, &PARAMS_VERIFIER)?;
    let err = circuit
        .prepare(&preimage(456), witnesses, &PARAMS_VERIFIER)
        .unwrap_err();
    assert_eq!(err.to_string(), "invalid inner proof");
    eprintln!("PASS wrong inner statement refused");
    if carry {
        let err = circuit
            .prepare(
                &preimage(123),
                &[Witness {
                    proof: &proof,
                    carried: None,
                }],
                &PARAMS_VERIFIER,
            )
            .unwrap_err();
        assert_eq!(err.to_string(), "wrong carried accumulator count");
        eprintln!("PASS missing inner carry refused");
    }
    if example == Example::Recursive {
        assert_eq!(circuit.k(), 19);
        eprintln!("PASS recursive preflight, outer requires k=19");
        return Ok(());
    }
    let statement = [Fr::from(99), Fr::from(123)];
    let (mut outer, vk) = block_on(circuit.prove(
        &preimage(123),
        witnesses,
        &Files,
        &PARAMS_VERIFIER,
        &statement,
    ))?;
    assert_eq!(outer.accumulators.len(), 1);
    if carry {
        let own = prepare_verification_offcircuit(&key, &instance, &proof, true)?;
        assert_eq!(
            outer.accumulators[0],
            accumulate_offcircuit(&[own, deferred])?
        );
        assert_ne!(outer.accumulators[0], own);
    } else {
        assert_eq!(outer.accumulators[0], deferred);
    }
    eprintln!("PASS outer proof {} bytes and pairing", outer.bytes.len());
    outer.accumulators.clear();
    let err = vk
        .verify(&PARAMS_VERIFIER, &outer, statement.into_iter())
        .unwrap_err();
    assert_eq!(
        err.to_string(),
        "proof carries 0 accumulators, but its key expects 1"
    );
    eprintln!("PASS missing outer accumulator refused");
    Ok(())
}

#[test]
#[ignore = "requires verified parameters and native proving"]
fn real_inner_proof() -> Result<()> {
    run(Example::Single)
}

#[test]
#[ignore = "requires verified parameters and a fixed carried pairing"]
fn real_carried_accumulator() -> Result<()> {
    run(Example::Fixed)
}

#[test]
#[ignore = "requires verified parameters at k=9 and k=10"]
fn exact_admission_and_preflight() -> Result<()> {
    let (key, proof) = poseidon(Scalar::Leaf, vec![Fq::from(123)], vec![])?;
    let params = block_on(Files.get_params(10))?;
    let other = setup_vk::<_, KZG>(params.as_ref(), &Scalar::Leaf);
    let mut wrong = Vec::new();
    other.write(&mut wrong, SerdeFormat::Processed)?;
    assert_ne!(key, wrong);
    let ir = candidate(&key, false);
    let circuit = load(&ir, &key, false)?;
    let witness = &[Witness {
        proof: &proof,
        carried: None,
    }];
    circuit.prepare(&preimage(123), witness, &PARAMS_VERIFIER)?;
    let swapped = candidate(&wrong, false);
    assert_eq!(
        load(&swapped, &key, false).err().unwrap().to_string(),
        "inner key digest mismatch"
    );
    let other_circuit = load(&swapped, &wrong, false)?;
    assert_eq!(
        other_circuit
            .prepare(&preimage(123), witness, &PARAMS_VERIFIER)
            .unwrap_err()
            .to_string(),
        "invalid inner proof"
    );
    eprintln!("PASS substituted key and proof under wrong key refused");
    let (_, wrong_proof) = poseidon(Scalar::Leaf, vec![Fq::from(456)], vec![])?;
    let err = circuit
        .prepare(
            &preimage(123),
            &[Witness {
                proof: &wrong_proof,
                carried: None,
            }],
            &PARAMS_VERIFIER,
        )
        .unwrap_err();
    assert_eq!(err.to_string(), "invalid inner proof");
    eprintln!("PASS valid inner proof of a different value refused");
    assert_eq!(
        circuit
            .prepare(&preimage(123), &[], &PARAMS_VERIFIER)
            .unwrap_err()
            .to_string(),
        "wrong inner proof count"
    );
    for (index, field, value) in [
        (0, "guard", "0x00"),
        (1, "guard", "0x00"),
        (2, "proof", "%p_1"),
        (3, "input", "%other"),
    ] {
        let mut bad = ir.clone();
        bad["instructions"][index][field] = json!(value);
        assert_eq!(
            load(&bad, &key, false).err().unwrap().to_string(),
            "inner proof program differs from trusted entrypoint"
        );
    }
    let mut missing = ir.clone();
    missing["instructions"].as_array_mut().unwrap().remove(3);
    assert_eq!(
        load(&missing, &key, false).err().unwrap().to_string(),
        "inner proof program differs from trusted entrypoint"
    );
    let mut extra = key.clone();
    extra.push(0);
    assert_eq!(
        load(&candidate(&extra, false), &extra, false)
            .err()
            .unwrap()
            .to_string(),
        "trailing inner key bytes"
    );
    assert_eq!(
        load(&candidate(&key, true), &key, true)
            .err()
            .unwrap()
            .to_string(),
        "inner key arity mismatch"
    );
    Ok(())
}

#[test]
#[ignore = "requires a recursive Poseidon proof at k=17"]
fn recursive_carry_preflight() -> Result<()> {
    run(Example::Recursive)
}

#[test]
fn requires_one_pinned_key_before_parsing() {
    let mut ir = candidate(&[1], false);
    assert_eq!(
        load(&ir, &[2], false).err().unwrap().to_string(),
        "inner key digest mismatch"
    );
    for table in [json!([]), json!([[1], [1]])] {
        ir["inner_vks"] = table;
        assert_eq!(
            load(&ir, &[1], false).err().unwrap().to_string(),
            "expected one inner key"
        );
    }
}

#[test]
#[ignore = "requires verified parameters at k=9"]
fn ordered_batch_with_public_transcript() -> Result<()> {
    let (key, first) = poseidon(Scalar::Leaf, vec![Fq::from(123)], vec![])?;
    let (_, second) = poseidon(Scalar::Leaf, vec![Fq::from(456)], vec![])?;
    let mut ordinary = base();
    let read =
        json!({"op":"public_input","guard":null,"type":"Scalar<BLS12-381>","output":"%input_y"});
    ordinary["instructions"]
        .as_array_mut()
        .unwrap()
        .insert(0, read.clone());
    let mut ir = candidate(&key, false);
    let rows = ir["instructions"].as_array_mut().unwrap();
    rows.insert(0, read);
    let mut prepare = rows[3].clone();
    prepare["proof"] = json!("%p_1");
    prepare["output"] = json!("%a_1");
    prepare["instance"] = json!(["%input_y"]);
    rows.splice(
        4..5,
        [
            json!({"op":"inner_proof","guard":"0x01","output":"%p_1"}),
            prepare,
            json!({"op":"accumulate","inputs":["%a_0","%a_1"],"output":"%a"}),
            json!({"op":"verify_accumulator","input":"%a"}),
        ],
    );
    let admit = |candidate: &Json| {
        InnerCircuit::load(
            &serde_json::to_vec(candidate)?,
            &load_circuit(serde_json::to_vec(&ordinary)?.as_slice())?,
            Sha256::digest(&key).into(),
            &[&["%input_x"], &["%input_y"]],
            false,
        )
    };
    let circuit = admit(&ir)?;
    let mut image = preimage(123);
    image.public_transcript_outputs.push(Fr::from(456));
    let mut witnesses = [
        Witness {
            proof: &first,
            carried: None,
        },
        Witness {
            proof: &second,
            carried: None,
        },
    ];
    circuit.prepare(&image, &witnesses, &PARAMS_VERIFIER)?;
    witnesses.reverse();
    assert_eq!(
        circuit
            .prepare(&image, &witnesses, &PARAMS_VERIFIER)
            .unwrap_err()
            .to_string(),
        "invalid inner proof"
    );
    ir["instructions"][6]["inputs"] = json!(["%a_1", "%a_0"]);
    assert_eq!(
        admit(&ir).err().unwrap().to_string(),
        "inner proof program differs from trusted entrypoint"
    );
    Ok(())
}
