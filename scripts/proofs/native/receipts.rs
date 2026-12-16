{
// Publish only public identities and digests, never the owner messages.
        fn digest(bytes: &[u8]) -> String {
            hex::encode(Sha256::digest(bytes))
        }
        fn operation(material: &Material) -> anyhow::Result<Json> {
            let bundle = &material.bundle;
            Ok(json!({
                "entrypoint": material.plan.entrypoint,
                "compilerRevision": bundle.manifest().compiler.source_revision,
                "manifestSha256": bundle.authenticated_manifest_sha256().ok_or_else(
                    || anyhow::anyhow!("missing manifest pin"))?,
                "circuitSha256": digest(bundle.file(Role::Circuit)?),
                "impactSha256": digest(bundle.file(Role::Plan)?),
                "profileSha256": digest(bundle.file(Role::Profile)?),
                "verifierSha256": digest(bundle.file(Role::VerifierKey)?),
                "k": material.parameters.k(),
                "srsSha256": material.parameters.sha256(),
            }))
        }
        fn installed_verifier(
            state: &ContractState<Db>,
            entrypoint: &EntryPointBuf,
        ) -> anyhow::Result<Vec<u8>> {
            let operation = state.operations.get(entrypoint)
                .ok_or_else(|| anyhow::anyhow!("receipt is missing the submitted operation"))?;
            let verifier = operation.v3.as_ref()
                .ok_or_else(|| anyhow::anyhow!("receipt is missing the installed V3 verifier"))?;
            let mut bytes = Vec::new();
            serialize::tagged_serialize(verifier, &mut bytes)?;
            Ok(bytes)
        }
        fn observation(node: &Node, r: &FinalizedReceipt) -> anyhow::Result<Json> {
            let parameters = node.finalized_ledger_parameters_at(&r.block_hash, r.height)?;
            let secondary: BTreeMap<_, _> = r
                .secondary_states
                .iter()
                .map(|(address, bytes)| (address, digest(bytes)))
                .collect();
            Ok(json!({
                "chain": r.chain, "event": r.event,
                "inclusionHash": r.block_hash, "inclusionHeight": r.height,
                "finalizedHash": r.finalized_hash, "finalizedHeight": r.finalized_height,
                "extrinsicBlake2b256": r.extrinsic_hash, "extrinsicIndex": r.extrinsic_index,
                "transactionId": r.transaction_id, "intentId": r.intent_id,
                "contractAddress": r.contract_address,
                "stateSha256": digest(&r.contract_state),
                "secondaryStateSha256": secondary,
                "ledgerParametersSha256": digest(&parameters),
            }))
        }
        // The checked public reference above binds these sealed bytes and both
        // ordered states to the linked receipt. Read the slots from those bytes.
        let noctium_runtime::funding::SealedTransaction::Standard(submitted) =
            tagged_deserialize(bound.bytes())?
        else {
            anyhow::bail!("expected a standard linked transaction");
        };
        let linked = submitted.intents.get(&CONTRACT_SEGMENT)
            .ok_or_else(|| anyhow::anyhow!("missing submitted contract intent"))?;
        anyhow::ensure!(
            linked.actions.len() == 2 && linked.calls().eq(attached.calls()),
            "submitted calls differ from the attached proof pair"
        );
        let mut deployments = Vec::with_capacity(2);
        for (slot, (call, (deploy, initial, finalized, material))) in linked.calls().zip([
            (&caller_deploy_receipt, &caller_initial, &finalized_caller, &caller),
            (&callee_deploy_receipt, &token_initial, &finalized_callee, &mint),
        ]).enumerate() {
            let address = hex::encode(call.address.0.0);
            let entrypoint = std::str::from_utf8(&call.entry_point.0)?;
            anyhow::ensure!(
                address == deploy.contract_address && entrypoint == material.plan.entrypoint,
                "submitted slot differs from its deployment or bundle"
            );
            let installed = installed_verifier(initial, &call.entry_point)?;
            anyhow::ensure!(
                installed == material.bundle.file(Role::VerifierKey)?
                    && installed == installed_verifier(finalized, &call.entry_point)?,
                "installed verifier differs from its bundle or finalized call state"
            );
            deployments.push(json!({
                "slot": slot,
                "contractAddress": address,
                "entrypoint": entrypoint,
                "profileSha256": digest(material.bundle.file(Role::Profile)?),
                "verifierSha256": digest(&installed),
                "intentId": receipt.intent_id,
                "stateSha256": digest(&deploy.contract_state),
            }));
        }
        let (code, metadata) = node.runtime_fingerprint();
        let report = json!({
            "version": 1, "runtimeCode": code, "metadataFingerprint": metadata,
            "operations": [operation(&caller)?, operation(&register)?, operation(&mint)?],
            "deployments": deployments,
            "receipts": {
                "deployToken": observation(&node, &callee_deploy_receipt)?,
                "deployCaller": observation(&node, &caller_deploy_receipt)?,
                "registerWithKey": observation(&node, &registration_receipt)?,
                "claimMintAndMint": observation(&node, &receipt)?,
            }
        });
        println!("NOCTIUM_FUNDED_MINT={report}");
}
