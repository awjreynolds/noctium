#[test]
#[ignore = "requires NOCTIUM_MINT_BINDING_ARTIFACTS, NOCTIUM_CLAIM_MINT_PROOF_SRS and NOCTIUM_MINT_PROOF_SRS"]
fn confidential_token_mint_proves_linked_intent() -> anyhow::Result<()> {
    use futures::executor::block_on;
    use ledger::structure::{INITIAL_PARAMETERS, ProofVersioned};
    use noctium_runtime::{assembly::NativeIntent, proof::TrustedParameters};
    use rand::rngs::OsRng;
    use serialize::tagged_serialize;
    use transient_crypto::proofs::{
        KeyLocation, ParamsVerifier, Proof, ProofPreimage, ProvingKeyMaterial, ProvingProvider,
        Resolver, VerifierKey, Zkir,
    };

    // Generate both key pairs locally. No deployed verifier or funded ledger
    // snapshot is involved in this unbalanced intent.
    struct Slot {
        circuit: IrSource,
        params: TrustedParameters,
        verifier_params: ParamsVerifier,
        verifier: VerifierKey,
        keys: ProvingKeyMaterial,
    }
    impl Slot {
        fn new(
            circuit: IrSource,
            path_var: &str,
            k: u8,
            digest: &str,
            expected_verifier: &str,
        ) -> anyhow::Result<Self> {
            assert_eq!(circuit.k(), k);
            let bytes = std::fs::read(std::env::var(path_var)?)?;
            let params = TrustedParameters::from_bytes(&bytes, k, digest)?;
            let verifier_params = ParamsVerifier::read(bytes.as_slice())?;
            let (prover, verifier) = block_on(circuit.keygen(&params))?;
            let mut keys = ProvingKeyMaterial {
                prover_key: Vec::new(),
                verifier_key: Vec::new(),
                ir_source: Vec::new(),
            };
            tagged_serialize(&prover, &mut keys.prover_key)?;
            tagged_serialize(&verifier, &mut keys.verifier_key)?;
            // Independently generated with the pinned upstream zkir compile.
            assert_eq!(
                noctium_runtime::artifacts::digest(&keys.verifier_key),
                expected_verifier,
                "unexpected k={k} verifier key"
            );
            tagged_serialize(&circuit, &mut keys.ir_source)?;
            Ok(Self {
                circuit,
                params,
                verifier_params,
                verifier,
                keys,
            })
        }
    }

    #[derive(Clone, Copy)]
    struct Local<'a>(&'a BTreeMap<KeyLocation, Slot>);
    impl Resolver for Local<'_> {
        async fn resolve_key(
            &self,
            key: KeyLocation,
        ) -> std::io::Result<Option<ProvingKeyMaterial>> {
            Ok(self.0.get(&key).map(|slot| slot.keys.clone()))
        }
    }
    impl ProvingProvider for Local<'_> {
        async fn check(&self, preimage: &ProofPreimage) -> anyhow::Result<Vec<Option<usize>>> {
            Ok(preimage.check(&self.0[&preimage.key_location].circuit)?)
        }
        async fn prove(
            self,
            preimage: &ProofPreimage,
            binding: Option<Fr>,
        ) -> anyhow::Result<Proof> {
            let slot = &self.0[&preimage.key_location];
            let mut bound = preimage.clone();
            bound.binding_input = binding.expect("ledger must supply the intent binding");
            let (proof, activity) = bound.prove::<IrSource>(OsRng, &slot.params, &self).await?;
            assert_eq!(activity, self.check(preimage).await?);
            Ok(proof)
        }
        fn split(&mut self) -> Self {
            *self
        }
        fn resolver(&self) -> &impl Resolver {
            self
        }
    }

    let (intent, caller, mint) = prepare_linked_mint()?;
    let slots = [
        Slot::new(
            caller,
            "NOCTIUM_CLAIM_MINT_PROOF_SRS",
            9,
            "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
            "e67f174ac9602d3f74104255ec2870be5c8ee81cc77977169736866f3b72e5d1",
        )?,
        Slot::new(
            mint,
            "NOCTIUM_MINT_PROOF_SRS",
            15,
            MINT_SRS_SHA,
            "0e22dd3e1b8a3168dfa9ce294ef5ce342c97d21877f6773df28a9549b9fc1633",
        )?,
    ];
    let location = |address: &[u8], name: &[u8]| {
        KeyLocation(
            format!(
                "{}:{}",
                hex::encode(address),
                std::str::from_utf8(name).unwrap()
            )
            .into(),
        )
    };
    let materials = intent
        .calls()
        .zip(slots)
        .map(|(call, slot)| (location(&call.address.0.0, &call.entry_point.0), slot))
        .collect::<BTreeMap<_, _>>();
    assert_eq!(materials.len(), 2);
    let (_, proved) = block_on(intent.prove(
        1,
        Local(&materials),
        &INITIAL_PARAMETERS.cost_model.runtime_cost_model,
    ))?;
    assert_eq!(proved.binding_commitment, intent.binding_commitment);
    let calls = proved.calls().collect::<Vec<_>>();
    assert_eq!(calls.len(), 2);
    assert!(calls[0].calls(calls[1]));

    // The ledger hashes the common commitment together with each call's
    // address, entrypoint, costs and effects. Only the first field changes
    // when the same call is checked against a different intent commitment.
    let other = NativeIntent::empty(&mut OsRng, intent.ttl);
    for (index, (before, call)) in intent.calls().zip(&calls).enumerate() {
        assert_eq!(call.address, before.address);
        assert_eq!(call.entry_point, before.entry_point);
        assert_eq!(
            call.communication_commitment,
            before.communication_commitment
        );
        let slot = &materials[&location(&call.address.0.0, &call.entry_point.0)];
        let ProofVersioned::V3(proof) = &call.proof else {
            anyhow::bail!("expected a v3 attached proof");
        };
        let ProofVersioned::V3(swapped) = &calls[1 - index].proof else {
            anyhow::bail!("expected a v3 proof on the other call");
        };
        let statement = call.public_inputs(proved.binding_commitment.into())?;
        let other_statement = call.public_inputs(other.binding_commitment.into())?;
        assert_ne!(statement[0], other_statement[0]);
        assert_eq!(statement[1..], other_statement[1..]);
        slot.verifier
            .verify(&slot.verifier_params, proof, statement.iter().copied())?;
        assert!(
            slot.verifier
                .verify(&slot.verifier_params, swapped, statement.into_iter())
                .is_err(),
            "the other call's proof verified in this slot"
        );
        assert!(
            slot.verifier
                .verify(&slot.verifier_params, proof, other_statement.into_iter())
                .is_err(),
            "attached proof verified against a different intent"
        );
    }
    println!(
        "{}",
        json!({
            "operations": ["TokenMinter.claimMint", "ConfidentialToken.mint"],
            "verifiedAttachedProofs": calls.len(),
            "differentIntentRejected": true,
            "swappedProofsRejected": true,
        })
    );
    Ok(())
}
