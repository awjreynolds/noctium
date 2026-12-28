//! Exercise the pinned upstream proving path for the ScalarWitness callback matrix.

use anyhow::{Context, Result, bail, ensure};
use futures::executor::block_on;
use noctium_runtime::{CheckedCircuit, Execution, proof::TrustedParameters, zkir::IrSource};
use rand::rngs::OsRng;
use std::{fs, path::Path};
use transient_crypto::{
    proofs::{ParamsVerifier, ProverKey, VerifierKey, Zkir},
    repr::FieldRepr,
};

const SRS_SHA256: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";

pub(super) struct MatrixProver {
    verified: usize,
    rejected: usize,
    parameters: TrustedParameters,
    verifier_parameters: ParamsVerifier,
    prover_key: ProverKey<IrSource>,
    verifier_key: VerifierKey,
}

impl MatrixProver {
    pub(super) fn new(circuit: &CheckedCircuit, path: &Path) -> Result<Self> {
        let k = circuit.k();
        ensure!(k == 9, "expected the ScalarWitness K9 circuit, got K{k}");
        let bytes =
            fs::read(path).with_context(|| format!("read K9 parameters at {}", path.display()))?;
        let parameters = TrustedParameters::from_bytes(&bytes, k, SRS_SHA256)?;
        let verifier_parameters = ParamsVerifier::read(bytes.as_slice())?;
        let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
        Ok(Self {
            verified: 0,
            rejected: 0,
            parameters,
            verifier_parameters,
            prover_key,
            verifier_key,
        })
    }

    pub(super) fn verify(
        &mut self,
        circuit: &CheckedCircuit,
        execution: &Execution,
        expected_success: bool,
    ) -> Result<()> {
        let preimage = &execution.preimage;
        let result =
            block_on(circuit.prove(OsRng, &self.parameters, self.prover_key.clone(), preimage));
        if !expected_success {
            let Err(error) = result else {
                bail!("upstream prover accepted an invalid ScalarWitness assignment");
            };
            // Pinned ZKIR rejects false callback assertions during preprocessing.
            ensure!(
                error.root_cause().to_string() == "Failed direct assertion",
                "upstream prover rejected the assignment for an unexpected reason: {error:#}"
            );
            self.rejected += 1;
            return Ok(());
        }

        let (proof, proved_statement, activity) = result.context("prove the ScalarWitness call")?;
        ensure!(
            activity == execution.activity_schedule && activity.iter().all(Option::is_none),
            "upstream prover returned unexpected ScalarWitness activity"
        );
        let (commitment, _) = preimage
            .communications_commitment
            .context("missing ScalarWitness communication commitment")?;
        let expected_statement: Vec<_> = [preimage.binding_input, commitment]
            .into_iter()
            .chain(execution.program.iter().flat_map(|op| op.field_vec()))
            .collect();
        ensure!(
            proved_statement == expected_statement,
            "upstream prover returned an unexpected ScalarWitness public statement"
        );
        self.verifier_key
            .verify(
                &self.verifier_parameters,
                &proof,
                expected_statement.into_iter(),
            )
            .context("verify the ScalarWitness proof")?;
        self.verified += 1;
        Ok(())
    }

    pub(super) fn finish(self) -> Result<()> {
        ensure!(
            (self.verified, self.rejected) == (16, 496),
            "incomplete upstream processor coverage"
        );
        println!(
            "\nScalarWitness K9 verified {} rejected {}",
            self.verified, self.rejected
        );
        Ok(())
    }
}
