//! Exercise the pinned upstream proving path for both pair callback matrices.

use anyhow::{Context, Result, bail, ensure};
use base_crypto::fab::AlignedValue;
use futures::executor::block_on;
use noctium_runtime::{
    Execution, Value, artifacts::digest, field_value, proof::TrustedParameters, zkir::IrSource,
};
use onchain_runtime::communication_commitment;
use rand::rngs::OsRng;
use serialize::tagged_serialize;
use std::{fs, path::Path};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, ProverKey, VerifierKey, Zkir},
    repr::FieldRepr,
};

const SRS_SHA256: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";

pub(super) struct MatrixProver {
    verified: usize,
    rejected: usize,
    contract: &'static str,
    has_call_arguments: bool,
    parameters: TrustedParameters,
    verifier_parameters: ParamsVerifier,
    prover_key: ProverKey<IrSource>,
    verifier_key: VerifierKey,
}

impl MatrixProver {
    pub(super) fn new(circuit: &IrSource, path: &Path, has_call_arguments: bool) -> Result<Self> {
        // Key digests come from the pinned ZKIR compiler for each emitted CALL circuit.
        let (contract, prover_digest, verifier_digest) = if has_call_arguments {
            (
                "PairCallArguments",
                "a7140ddfd7d2794b5c9f878d07d60865e5066fd324cc9fe7857940a5864536fc",
                "89f837b0267514c3cb9bedf2a79931194e72e3e7a49f9829b8cd7876aa8643ad",
            )
        } else {
            (
                "PairWitness",
                "6602598a58f0779c2c202a080ded7e3236ec1bed2eeea4989edfbadf6177dc45",
                "09fbb2cbba08107900bf453d988c275d7903a142eefa19753abbd9de738161bd",
            )
        };
        let k = circuit.k();
        ensure!(k == 9, "expected the {contract} K9 circuit, got K{k}");
        let bytes =
            fs::read(path).with_context(|| format!("read K9 parameters at {}", path.display()))?;
        let parameters = TrustedParameters::from_bytes(&bytes, k, SRS_SHA256)?;
        let verifier_parameters = ParamsVerifier::read(bytes.as_slice())?;
        let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
        let mut prover_bytes = Vec::new();
        let mut verifier_bytes = Vec::new();
        tagged_serialize(&prover_key, &mut prover_bytes)?;
        tagged_serialize(&verifier_key, &mut verifier_bytes)?;
        ensure!(
            digest(&prover_bytes) == prover_digest && digest(&verifier_bytes) == verifier_digest,
            "generated {contract} K9 keys differ from the pinned ZKIR compiler keys"
        );
        Ok(Self {
            verified: 0,
            rejected: 0,
            contract,
            has_call_arguments,
            parameters,
            verifier_parameters,
            prover_key,
            verifier_key,
        })
    }

    pub(super) fn verify(
        &mut self,
        circuit: &IrSource,
        execution: &Execution,
        expected_success: bool,
    ) -> Result<()> {
        let preimage = &execution.preimage;
        let contract = self.contract;
        let result =
            block_on(circuit.prove(OsRng, &self.parameters, self.prover_key.clone(), preimage));
        if !expected_success {
            let Err(error) = result else {
                bail!("upstream prover accepted an invalid {contract} assignment");
            };
            ensure!(
                error.root_cause().to_string() == "Failed direct assertion",
                "upstream prover rejected {contract} for an unexpected reason: {error:#}"
            );
            self.rejected += 1;
            return Ok(());
        }

        let (proof, proved_statement, activity) =
            result.with_context(|| format!("prove the {contract} call"))?;
        ensure!(
            activity == execution.activity_schedule && activity.iter().all(Option::is_none),
            "upstream prover returned unexpected {contract} activity"
        );
        let (commitment, opening) = preimage
            .communications_commitment
            .with_context(|| format!("missing {contract} communication commitment"))?;
        let expected_commitment = self.commitment(execution, opening)?;
        ensure!(
            commitment == expected_commitment,
            "unexpected {contract} commitment"
        );
        let expected_statement: Vec<_> = [Fr::from(0u64), expected_commitment]
            .into_iter()
            .chain(execution.program.iter().flat_map(|op| op.field_vec()))
            .collect();
        ensure!(
            proved_statement == expected_statement,
            "upstream prover returned an unexpected {contract} public statement"
        );
        self.verifier_key
            .verify(
                &self.verifier_parameters,
                &proof,
                expected_statement.into_iter(),
            )
            .with_context(|| format!("verify the {contract} proof"))?;
        self.verified += 1;
        Ok(())
    }

    fn commitment(&self, execution: &Execution, opening: Fr) -> Result<Fr> {
        let inputs = execution.preimage.inputs.as_slice();
        let returns = execution.returns();
        if self.has_call_arguments {
            let [amount, okay] = inputs else {
                bail!("expected two PairCallArguments header fields");
            };
            let [(name, Value::UInt { number, .. })] = returns else {
                bail!("expected one PairCallArguments UInt return");
            };
            ensure!(name == "amount", "unexpected PairCallArguments return name");
            let arguments = [*amount, *okay].map(field_value);
            let output = field_value(Fr::from(u64::try_from(number)?));
            Ok(communication_commitment(
                AlignedValue::concat(arguments.iter()),
                output,
                opening,
            ))
        } else {
            ensure!(
                inputs.is_empty() && returns.is_empty(),
                "unexpected PairWitness payload"
            );
            let empty = AlignedValue::concat(&[]);
            Ok(communication_commitment(empty.clone(), empty, opening))
        }
    }

    pub(super) fn finish(self) -> Result<()> {
        let Self {
            contract,
            verified,
            rejected,
            ..
        } = self;
        ensure!(
            (verified, rejected) == (32, 96),
            "incomplete {contract} K9 coverage: verified {verified}, rejected {rejected}"
        );
        println!("\n{contract} K9 verified {verified} rejected {rejected}");
        Ok(())
    }
}
