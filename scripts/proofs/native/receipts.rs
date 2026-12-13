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
        let (code, metadata) = node.runtime_fingerprint();
        let report = json!({
            "version": 1, "runtimeCode": code, "metadataFingerprint": metadata,
            "operations": [operation(&caller)?, operation(&register)?, operation(&mint)?],
            "receipts": {
                "deployToken": observation(&node, &callee_deploy_receipt)?,
                "deployCaller": observation(&node, &caller_deploy_receipt)?,
                "registerWithKey": observation(&node, &registration_receipt)?,
                "claimMintAndMint": observation(&node, &receipt)?,
            }
        });
        println!("NOCTIUM_FUNDED_MINT={report}");
}
