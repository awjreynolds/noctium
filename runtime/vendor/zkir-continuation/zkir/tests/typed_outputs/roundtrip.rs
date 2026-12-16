// This file is part of midnight-ledger.
// Copyright (C) Midnight Foundation
// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// You may not use this file except in compliance with the License.
// You may obtain a copy of the License at
// http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Positive end-to-end tests for the typed `outputs` field and `Output`
//! terminator. Each test exercises one shape of typed return: one per
//! `IrType`, plus one multi-output case.
//!
//! Every IR sets `do_communications_commitment = true` so that the prover
//! actually invokes `encode_offcircuit` (and `encode_incircuit` in-circuit)
//! on each declared output. Without that flag set, the encoding paths sit
//! in dead code (see the `if self.do_communications_commitment` branches in
//! `IrSource::preprocess` / `IrSource::circuit`) and these tests would only
//! check signature conformance, not the full encode/decode round-trip.
//!
//! The recipe is the same in every test (see
//! `common::assert_typed_output_roundtrip`):
//!   load JSON IR -> compute commitment over inputs ++ encoded expected
//!   outputs -> keygen -> prove -> verify against `[binding, commitment]`.

use std::borrow::Cow;

use midnight_zkir::{IrSource, ir_types::IrValue};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use transient_crypto::{
    curve::Fr,
    hash::transient_commit,
    proofs::{KeyLocation, PARAMS_VERIFIER, ProofPreimage, Zkir},
};

use crate::common::{TestParams, TestResolver, assert_typed_output_roundtrip};

fn fr_from_be_hex(value: &str) -> Fr {
    let bytes = const_hex::decode(value).expect("known Poseidon output is valid hex");
    let bytes_le = bytes.into_iter().rev().collect::<Vec<_>>();
    Fr::from_le_bytes(&bytes_le).expect("known Poseidon output is in the native field")
}

fn poseidon_outputs_commitment(inputs: &[Fr], outputs: &[Fr], rand: Fr) -> Fr {
    let mut committed = Vec::with_capacity(inputs.len() + outputs.len());
    committed.extend_from_slice(inputs);
    committed.extend_from_slice(outputs);
    transient_commit(&committed, rand)
}

#[actix_rt::test]
async fn poseidon_permutation_v1_proves_exact_lanes_and_binds_order() {
    // This is the raw width-three permutation, not sponge absorb/squeeze.
    // TestParams reads the matching K file from the pinned Midnight public
    // parameter set via MIDNIGHT_PP. Keep this integration fixture at K=7.
    let ir_raw = r#"{
       "version": { "major": 3, "minor": 3 },
       "inputs": [
          { "name": "%in0", "type": "Scalar<BLS12-381>" },
          { "name": "%in1", "type": "Scalar<BLS12-381>" },
          { "name": "%in2", "type": "Scalar<BLS12-381>" }
       ],
       "outputs": [
          "Scalar<BLS12-381>",
          "Scalar<BLS12-381>",
          "Scalar<BLS12-381>"
       ],
       "do_communications_commitment": true,
       "instructions": [
          {
             "op": "poseidon_permutation_v1",
             "inputs": ["%in0", "%in1", "%in2"],
             "outputs": ["%out0", "%out1", "%out2"]
          },
          { "op": "output", "vals": ["%out0", "%out1", "%out2"] }
       ]
    }"#;
    let inputs = [Fr::from(0u64), Fr::from(1u64), Fr::from(2u64)];
    let outputs = [
        fr_from_be_hex("0adce03a461e0b599b8fcb8e6b304f984a344dc79e9c625de7f57bd5b3e49ed6"),
        fr_from_be_hex("630e9f46c1f70f1091e45f0318856e13f60f70adbf5ffa489f547f1f47a748e5"),
        fr_from_be_hex("523b675602a83a5172c413259e4f2d6efd5d5f6b519baa7eac71340c47029939"),
    ];

    let ir = IrSource::load(ir_raw.as_bytes()).expect("IR JSON must parse");
    let k = ir.k();
    assert_eq!(k, 7, "PoseidonPermutationV1 fixture must remain at K=7");
    eprintln!("PoseidonPermutationV1 [0,1,2] proof uses K={k}");

    let params = TestParams;
    let (pk, vk) = ir.keygen(&params).await.expect("keygen must succeed");
    let rand = Fr::from(7u64);
    let commitment = poseidon_outputs_commitment(&inputs, &outputs, rand);
    let preimage = ProofPreimage {
        binding_input: Fr::from(42u64),
        communications_commitment: Some((commitment, rand)),
        inputs: inputs.to_vec(),
        private_transcript: vec![],
        public_transcript_inputs: vec![],
        public_transcript_outputs: vec![],
        key_location: KeyLocation(Cow::Borrowed("builtin")),
    };
    let (proof, _) = preimage
        .prove::<IrSource>(
            &mut ChaCha20Rng::from_seed([42; 32]),
            &params,
            &TestResolver {
                pk,
                vk: vk.clone(),
                ir,
            },
        )
        .await
        .expect("exact CPU lanes must satisfy the in-circuit permutation");

    vk.verify(
        &PARAMS_VERIFIER,
        &proof,
        [Fr::from(42u64), commitment].into_iter(),
    )
    .expect("proof must verify with the exact output commitment");

    let mut changed_output = outputs;
    changed_output[2] = Fr::from(3u64);
    let changed_commitment = poseidon_outputs_commitment(&inputs, &changed_output, rand);
    assert_ne!(commitment, changed_commitment);
    assert!(
        vk.verify(
            &PARAMS_VERIFIER,
            &proof,
            [Fr::from(42u64), changed_commitment].into_iter(),
        )
        .is_err(),
        "proof must reject a changed public output commitment"
    );

    let swapped_outputs = [outputs[1], outputs[0], outputs[2]];
    let swapped_commitment = poseidon_outputs_commitment(&inputs, &swapped_outputs, rand);
    assert_ne!(commitment, swapped_commitment);
    assert!(
        vk.verify(
            &PARAMS_VERIFIER,
            &proof,
            [Fr::from(42u64), swapped_commitment].into_iter(),
        )
        .is_err(),
        "proof must reject swapped output lanes"
    );
}

#[actix_rt::test]
async fn native_identity() {
    // Output the input directly. Exercises Output{vals: [<input ref>]}
    // without an intervening compute instruction.
    let input: Fr = 123.into();
    assert_typed_output_roundtrip(
        r#"{
           "version": { "major": 3, "minor": 0 },
           "inputs": [
              { "name": "%v_0", "type": "Scalar<BLS12-381>" }
           ],
           "outputs": ["Scalar<BLS12-381>"],
           "do_communications_commitment": true,
           "instructions": [
               { "op": "output", "vals": ["%v_0"] }
           ]
        }"#,
        vec![input],
        vec![IrValue::Native(input)],
    )
    .await;
}

#[actix_rt::test]
async fn native_via_copy() {
    // Output a value that came from a `copy` instruction. Exercises Output
    // resolving an operand that points at instruction-produced memory.
    let input: Fr = 123.into();
    assert_typed_output_roundtrip(
        r#"{
           "version": { "major": 3, "minor": 0 },
           "inputs": [
              { "name": "%v_0", "type": "Scalar<BLS12-381>" }
           ],
           "outputs": ["Scalar<BLS12-381>"],
           "do_communications_commitment": true,
           "instructions": [
               { "op": "copy", "val": "%v_0", "output": "%v_1" },
               { "op": "output", "vals": ["%v_1"] }
           ]
        }"#,
        vec![input],
        vec![IrValue::Native(input)],
    )
    .await;
}

#[actix_rt::test]
async fn bool_identity() {
    // Output a Bool input directly. Exercises the Bool arm of
    // encode_incircuit / encode_offcircuit and the Bool input assignment.
    for b in [true, false] {
        assert_typed_output_roundtrip(
            r#"{
               "version": { "major": 3, "minor": 0 },
               "inputs": [
                  { "name": "%b", "type": "Bool" }
               ],
               "outputs": ["Bool"],
               "do_communications_commitment": true,
               "instructions": [
                   { "op": "output", "vals": ["%b"] }
               ]
            }"#,
            vec![Fr::from(b as u64)],
            vec![IrValue::Bool(b)],
        )
        .await;
    }
}

#[actix_rt::test]
async fn bool_via_neg() {
    // Output the logical negation of a Bool input, exercising `neg` on a Bool
    // (which yields a Bool) followed by encoding it as a typed output.
    for b in [true, false] {
        assert_typed_output_roundtrip(
            r#"{
               "version": { "major": 3, "minor": 0 },
               "inputs": [
                  { "name": "%b", "type": "Bool" }
               ],
               "outputs": ["Bool"],
               "do_communications_commitment": true,
               "instructions": [
                   { "op": "neg", "a": "%b", "output": "%nb" },
                   { "op": "output", "vals": ["%nb"] }
               ]
            }"#,
            vec![Fr::from(b as u64)],
            vec![IrValue::Bool(!b)],
        )
        .await;
    }
}

#[actix_rt::test]
async fn byte_identity() {
    // Output a Byte input directly. Exercises the Byte arm of
    // encode_incircuit / encode_offcircuit and the Byte input assignment.
    for b in [0u8, 1, 42, 255] {
        assert_typed_output_roundtrip(
            r#"{
               "version": { "major": 3, "minor": 0 },
               "inputs": [
                  { "name": "%b", "type": "Byte" }
               ],
               "outputs": ["Byte"],
               "do_communications_commitment": true,
               "instructions": [
                   { "op": "output", "vals": ["%b"] }
               ]
            }"#,
            vec![Fr::from(b as u64)],
            vec![IrValue::Byte(b)],
        )
        .await;
    }
}

#[actix_rt::test]
async fn bytes_n_identity() {
    // Output a Bytes(n) input directly for several n (spanning the 31-byte
    // chunk boundary), exercising encode_incircuit / encode_offcircuit and the
    // Bytes(n) input assignment.
    use midnight_zkir::ir_instructions::encode::encode_offcircuit;
    for n in [1usize, 31, 32, 48, 63] {
        let bytes: Vec<u8> = (0..n as u8).collect();
        let inputs: Vec<Fr> = encode_offcircuit(&IrValue::Bytes(bytes.clone()))
            .into_iter()
            .map(|v| v.try_into().unwrap())
            .collect();
        assert_typed_output_roundtrip(
            &format!(
                r#"{{
               "version": {{ "major": 3, "minor": 0 }},
               "inputs": [
                  {{ "name": "%b", "type": "Bytes<{n}>" }}
               ],
               "outputs": ["Bytes<{n}>"],
               "do_communications_commitment": true,
               "instructions": [
                   {{ "op": "output", "vals": ["%b"] }}
               ]
            }}"#
            ),
            inputs,
            vec![IrValue::Bytes(bytes)],
        )
        .await;
    }
}

#[actix_rt::test]
async fn multi_output_native_pair() {
    // Two Native outputs from the same input. Exercises the per-position
    // arity & type loop in the Output arm.
    let input: Fr = 9.into();
    assert_typed_output_roundtrip(
        r#"{
           "version": { "major": 3, "minor": 0 },
           "inputs": [
              { "name": "%v_0", "type": "Scalar<BLS12-381>" }
           ],
           "outputs": ["Scalar<BLS12-381>", "Scalar<BLS12-381>"],
           "do_communications_commitment": true,
           "instructions": [
               { "op": "copy", "val": "%v_0", "output": "%v_1" },
               { "op": "copy", "val": "%v_0", "output": "%v_2" },
               { "op": "output", "vals": ["%v_1", "%v_2"] }
           ]
        }"#,
        vec![input],
        vec![IrValue::Native(input), IrValue::Native(input)],
    )
    .await;
}
