//! Opt-in verification of the compiler's unconditional inner proof batches.
use anyhow::{Context, Result, ensure};
use midnight_proofs::utils::SerdeFormat;
use midnight_zk_stdlib::{KZG, MidnightVK};
use sha2::{Digest, Sha256};
use transient_crypto::curve::Fr;
use transient_crypto::proofs::{
    DeferredAccumulator, InnerProofWitness, ParamsProverProvider, ParamsVerifier, Proof,
    ProofPreimage, VerifierKey, Zkir, accumulator_pi_len,
};
use zkir::ir::Operand;
use zkir::ir_instructions::prepare_verification::verify_offcircuit;
use zkir::ir_types::IrType;
use zkir::{Identifier, Instruction, IrSource};

pub struct InnerCircuit {
    ir: IrSource,
    statements: Vec<Vec<Source>>,
    carry: bool,
}

enum Source {
    Argument(usize),
    Transcript(usize),
}

pub struct Witness<'a> {
    pub proof: &'a [u8],
    pub carried: Option<DeferredAccumulator>,
}

fn source(base: &IrSource, name: &str) -> Result<Source> {
    let mut offset = 0;
    for input in &base.inputs {
        let field = serde_json::to_value(input)?;
        let ty: IrType = serde_json::from_value(field["type"].clone())?;
        if field["name"] == name && ty == IrType::Native {
            return Ok(Source::Argument(offset));
        }
        offset += ty.encoded_len();
    }
    offset = 0;
    for instruction in base.instructions.iter() {
        if let Instruction::PublicInput {
            guard,
            val_t,
            output,
        } = instruction
        {
            ensure!(
                guard.is_none() || guard == &Some(Operand::Immediate(Fr::from(1))),
                "conditional public input"
            );
            if output.0 == name && *val_t == IrType::Native {
                return Ok(Source::Transcript(offset));
            }
            offset += val_t.encoded_len();
        }
    }
    anyhow::bail!("expected a public Native input")
}

impl InnerCircuit {
    pub fn load(
        bytes: &[u8],
        base: &IrSource,
        digest: [u8; 32],
        statements: &[&[&str]],
        carry: bool,
    ) -> Result<Self> {
        crate::refuse_inner_proofs(base)?;
        let ir = IrSource::load(bytes)?;
        let [key] = ir.inner_vks.as_slice() else {
            anyhow::bail!("expected one inner key")
        };
        ensure!(
            Sha256::digest(key)[..] == digest,
            "inner key digest mismatch"
        );
        let mut reader = key.as_slice();
        let vk = MidnightVK::<KZG>::read(&mut reader, SerdeFormat::Processed)?;
        ensure!(reader.is_empty(), "trailing inner key bytes");
        ensure!(!statements.is_empty(), "empty proof batch");
        let mut expected = base.clone();
        expected.inner_vks = ir.inner_vks.clone();
        let rows = std::sync::Arc::make_mut(&mut expected.instructions);
        let Some(output @ Instruction::Output { .. }) = rows.pop() else {
            anyhow::bail!("expected terminal output")
        };
        let mut sources = Vec::new();
        let mut accs = Vec::new();
        for (i, fields) in statements.iter().enumerate() {
            ensure!(
                (1..=3).contains(&fields.len()),
                "expected one to three Native fields"
            );
            sources.push(
                fields
                    .iter()
                    .map(|name| source(base, name))
                    .collect::<Result<Vec<_>>>()?,
            );
            let mut instance: Vec<_> = fields
                .iter()
                .map(|name| Operand::Variable(Identifier(name.to_string())))
                .collect();
            let proof = Identifier(format!("%p_{i}"));
            let acc = Identifier(format!("%a_{i}"));
            let guard = Operand::Immediate(Fr::from(1));
            rows.push(Instruction::InnerProof {
                guard: guard.clone(),
                output: proof.clone(),
            });
            accs.push(Operand::Variable(acc.clone()));
            if carry {
                let id = Identifier(format!("%c_{i}"));
                let outputs: Vec<_> = (0..accumulator_pi_len())
                    .map(|j| Identifier(format!("%e_{i}_{j}")))
                    .collect();
                rows.push(Instruction::PrivateInput {
                    guard: Some(guard.clone()),
                    val_t: IrType::Accumulator,
                    output: id.clone(),
                });
                instance.extend(outputs.iter().cloned().map(Operand::Variable));
                let input = Operand::Variable(id);
                rows.push(Instruction::Encode {
                    input: input.clone(),
                    outputs,
                });
                accs.push(input);
            }
            ensure!(
                instance.len() == vk.nb_public_inputs(),
                "inner key arity mismatch"
            );
            rows.push(Instruction::PrepareVerification {
                guard,
                vk_hash: digest.to_vec(),
                instance,
                proof,
                output: acc,
            });
        }
        let input = if let [only] = accs.as_slice() {
            only.clone()
        } else {
            let output = Identifier("%a".into());
            rows.push(Instruction::Accumulate {
                inputs: accs,
                output: output.clone(),
            });
            Operand::Variable(output)
        };
        rows.push(Instruction::VerifyAccumulator { input });
        rows.push(output);
        ensure!(
            ir == expected,
            "inner proof program differs from trusted entrypoint"
        );
        Ok(Self {
            ir,
            statements: sources,
            carry,
        })
    }

    pub fn k(&self) -> u8 {
        self.ir.k()
    }

    pub fn prepare(
        &self,
        base: &ProofPreimage,
        witnesses: &[Witness<'_>],
        params: &ParamsVerifier,
    ) -> Result<ProofPreimage> {
        ensure!(
            base.inner_proofs.is_empty() && witnesses.len() == self.statements.len(),
            "wrong inner proof count"
        );
        let mut preimage = base.clone();
        for (fields, witness) in self.statements.iter().zip(witnesses) {
            ensure!(
                witness.carried.is_some() == self.carry,
                "wrong carried accumulator count"
            );
            let mut instance = Vec::new();
            for source in fields {
                let field = match source {
                    Source::Argument(i) => base.inputs.get(*i),
                    Source::Transcript(i) => base.public_transcript_outputs.get(*i),
                }
                .context("missing public field")?;
                instance.push(field.0);
            }
            if let Some(acc) = witness.carried {
                ensure!(acc.check(params), "invalid carried accumulator");
                let encoded = acc.as_public_input();
                preimage
                    .private_transcript
                    .extend(encoded.iter().copied().map(Fr));
                instance.extend(encoded);
            }
            verify_offcircuit(params, &self.ir.inner_vks[0], &instance, witness.proof)
                .context("invalid inner proof")?;
            preimage
                .inner_proofs
                .push(InnerProofWitness::Direct(witness.proof.to_vec()));
        }
        self.ir.check(&preimage)?;
        Ok(preimage)
    }

    pub async fn prove(
        &self,
        base: &ProofPreimage,
        witnesses: &[Witness<'_>],
        parameters: &impl ParamsProverProvider,
        verifier: &ParamsVerifier,
        statement: &[Fr],
    ) -> Result<(Proof, VerifierKey)> {
        let preimage = self.prepare(base, witnesses, verifier)?;
        let (pk, vk) = self.ir.keygen(parameters).await?;
        ensure!(vk.accumulators() == 1, "expected one outer accumulator");
        let (proof, public, _) = self
            .ir
            .prove(rand::rngs::OsRng, parameters, pk, &preimage)
            .await?;
        ensure!(public == statement, "wrong outer statement");
        vk.verify(verifier, &proof, statement.iter().copied())?;
        Ok((proof, vk))
    }
}
