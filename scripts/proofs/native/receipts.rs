{
        use ledger::structure::{PedersenDowngradeable, ProofVersioned};
        use transient_crypto::{
            commitment::PureGeneratorPedersen,
            proofs::{ParamsVerifier, VerifierKey},
        };

        mod settled_release {
            use super::*;
            include!("settled_release.rs");
        }
        use settled_release::check_settled_mint_release;

        // Publish only public identities and digests, never the owner messages.
        fn digest(bytes: &[u8]) -> String {
            hex::encode(Sha256::digest(bytes))
        }
        fn operation(material: &Material) -> anyhow::Result<Json> {
            let bundle = &material.bundle;
            Ok(json!({
                "entrypoint": material.plan.entrypoint,
                "compilerDigest": bundle.manifest().compiler.source_digest,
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
            let verifier = operation.v4.as_ref()
                .ok_or_else(|| anyhow::anyhow!("receipt is missing the installed V4 verifier"))?;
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
        let sealed = tagged_deserialize(bound.bytes())?;
        let dust = funded_mint_dust::project(&sealed, bound.policy().max_dust)?;
        let noctium_runtime::funding::SealedTransaction::Standard(submitted) = sealed else {
            anyhow::bail!("expected a standard linked transaction");
        };
        let linked = submitted.intents.get(&CONTRACT_SEGMENT)
            .ok_or_else(|| anyhow::anyhow!("missing submitted contract intent"))?;
        anyhow::ensure!(
            linked.actions.len() == 2 && linked.calls().eq(attached.calls()),
            "submitted calls differ from the attached proof pair"
        );
        // The parent binding lives on the sealed intent, outside each call.
        let sealed_binding = <PureGeneratorPedersen as PedersenDowngradeable<Db>>::downgrade(
            &linked.binding_commitment,
        );
        let frozen_binding = frozen.binding_commitment();
        anyhow::ensure!(
            sealed_binding == frozen_binding,
            "submitted parent binding differs from the frozen draft"
        );
        let registration_binding = registration_coordinator.draft().binding_commitment();
        let check_settled_release = matches!(
            std::env::var("NOCTIUM_MINT_SETTLED_RELEASE").as_deref(),
            Ok("1")
        );
        let mut settled_fields = Vec::new();
        let mut deployments = Vec::with_capacity(2);
        for (slot, (call, (deploy, initial, finalized, material))) in linked.calls().zip([
            (&caller_deploy_receipt, &caller_initial, &finalized_caller, &caller),
            (&callee_deploy_receipt, &token_initial, &finalized_callee, &mint),
        ]).enumerate() {
            let expected = frozen
                .calls()
                .get(slot)
                .ok_or_else(|| anyhow::anyhow!("missing frozen call at slot {slot}"))?
                .public_inputs(frozen_binding)?;
            let width = if slot == 0 { 43 } else { 300 };
            let matches_draft =
                |fields: &[Fr]| fields.len() == width && fields == expected.as_slice();
            let fields = call.public_inputs(sealed_binding)?;
            anyhow::ensure!(
                matches_draft(&fields),
                "submitted public fields differ from the frozen draft at slot {slot}"
            );
            // Substituting the registration parent must change only the binding field.
            let crossed = call.public_inputs(registration_binding)?;
            anyhow::ensure!(
                !matches_draft(&crossed) && crossed.get(1..) == fields.get(1..),
                "registration parent did not isolate the binding at slot {slot}"
            );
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
            let ProofVersioned::V4(proof) = &call.proof else {
                anyhow::bail!("expected a submitted V4 proof at slot {slot}");
            };
            let mut key_bytes = installed.as_slice();
            let verifier: VerifierKey = tagged_deserialize(&mut key_bytes)?;
            anyhow::ensure!(
                key_bytes.is_empty(),
                "installed verifier has trailing bytes"
            );
            let srs =
                fs::read(srs_dir.join(format!("bls_midnight_2p{}", material.parameters.k())))?;
            anyhow::ensure!(
                digest(&srs) == material.parameters.sha256(),
                "verifier parameters changed at slot {slot}"
            );
            let parameters = ParamsVerifier::read(srs.as_slice())?;
            verifier.verify(&parameters, proof, fields.iter().copied())?;
            anyhow::ensure!(
                verifier
                    .verify(&parameters, proof, crossed.into_iter())
                    .is_err(),
                "submitted proof accepted the registration binding at slot {slot}"
            );
            if check_settled_release {
                settled_fields.push((fields, expected[0]));
            }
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
        let settled_release_report = if check_settled_release {
            let [(caller_fields, caller_binding), (mint_fields, mint_binding)] =
                settled_fields.as_slice()
            else {
                anyhow::bail!("expected two receipt-verified mint statements");
            };
            let mut sealed_calls = linked.calls();
            let (Some(sealed_caller), Some(sealed_mint), None) =
                (sealed_calls.next(), sealed_calls.next(), sealed_calls.next())
            else {
                anyhow::bail!("expected two ordered sealed mint calls");
            };
            let (target, commitment) = linked_mint_target(sealed_caller, sealed_mint)?;
            anyhow::ensure!(
                target == callee.0.0 && commitment == offers[1].commitment(),
                "settled mint link differs from the frozen offer"
            );

            // Use the entering state from the snapshot passed to freeze and attach.
            // For this development history, the last token update was registration.
            let entering = snapshot.state.contract
                .get(&callee)
                .ok_or_else(|| anyhow::anyhow!("token contract missing from mint snapshot"))?;
            anyhow::ensure!(
                entering.data == registration_final.data,
                "entering mint state differs from the finalized registration"
            );
            let check_release = |caller: &[Fr],
                                 callee: &[Fr],
                                 target: &[u8; 32],
                                 recipient: &[u8; 32],
                                 state: &ChargedState<Db>| {
                check_settled_mint_release(
                    caller, callee, [*caller_binding, *mint_binding], target, recipient,
                    commitment, &mint.plan, state,
                )
            };
            check_release(
                caller_fields,
                mint_fields,
                &target,
                &recipient,
                &entering.data,
            )?;

            // The inputs reached this point through receipt correlation and proof verification.
            // Cross one projection input at a time without changing the submitted transaction.
            let refuses = |result: anyhow::Result<()>, expected: &str| {
                anyhow::ensure!(
                    result
                        .err()
                        .is_some_and(|error| error.to_string() == expected),
                    "settled mint negative did not reach the expected check: {expected}"
                );
                Ok::<_, anyhow::Error>(())
            };
            refuses(
                check_release(
                    mint_fields,
                    caller_fields,
                    &target,
                    &recipient,
                    &entering.data,
                ),
                "unexpected settled mint statement width",
            )?;
            let mut crossed_caller = caller_fields.clone();
            let mut crossed_mint = mint_fields.clone();
            std::mem::swap(&mut crossed_caller[0], &mut crossed_mint[0]);
            refuses(
                check_release(
                    &crossed_caller,
                    &crossed_mint,
                    &target,
                    &recipient,
                    &entering.data,
                ),
                "settled mint binding differs from the frozen call",
            )?;
            let mut wrong_target = target;
            wrong_target[31] ^= 1;
            refuses(
                check_release(
                    caller_fields,
                    mint_fields,
                    &wrong_target,
                    &recipient,
                    &entering.data,
                ),
                "settled mint caller claim differs from the submitted target",
            )?;
            let mut wrong_recipient = recipient;
            wrong_recipient[31] ^= 1;
            let membership_mismatch =
                "settled mint membership differs from the entering token state";
            refuses(
                check_release(
                    caller_fields,
                    mint_fields,
                    &target,
                    &wrong_recipient,
                    &entering.data,
                ),
                membership_mismatch,
            )?;
            for slot_field in [128, 143, 163, 178] {
                let mut other_slot = mint_fields.clone();
                other_slot[slot_field] = mint_fields[slot_field] + Fr::from(1u64);
                refuses(
                    check_release(
                        caller_fields,
                        &other_slot,
                        &target,
                        &recipient,
                        &entering.data,
                    ),
                    membership_mismatch,
                )?;
            }

            // Add just one actual post-state membership child to the entering state.
            // All unselected recipient entries and other token slots stay identical.
            let StateValue::Array(entering_slots) = entering.data.get_ref() else {
                anyhow::bail!("expected an entering mint state array");
            };
            let key = AlignedValue::from(recipient);
            for name in ["memos", "creditEpochs"] {
                let slot = mint
                    .plan
                    .state
                    .iter()
                    .position(|field| field.name == name)
                    .ok_or_else(|| anyhow::anyhow!("missing settled mint membership slot"))?;
                let (Some(StateValue::Map(before)), StateValue::Map(after)) = (
                    entering_slots.get(slot),
                    state_slot(&mint.plan, &finalized_callee.data, name),
                ) else {
                    anyhow::bail!("expected a settled mint membership map");
                };
                anyhow::ensure!(
                    before.get(&key).is_none(),
                    "expected a fresh mint membership child"
                );
                let child = after.get(&key).ok_or_else(|| {
                    anyhow::anyhow!("finalized mint omitted the recipient membership child")
                })?;
                let with_child = |owner: AlignedValue| {
                    let changed_map = StateValue::Map(before.insert(owner, (*child).clone()));
                    let changed = entering_slots.insert(slot, changed_map).ok_or_else(|| {
                        anyhow::anyhow!("unable to cross the entering mint membership")
                    })?;
                    Ok::<_, anyhow::Error>(ChargedState::new(StateValue::Array(changed)))
                };
                let unrelated = with_child(wrong_recipient.into())?;
                check_release(caller_fields, mint_fields, &target, &recipient, &unrelated)?;
                let crossed = with_child(key.clone())?;
                refuses(
                    check_release(caller_fields, mint_fields, &target, &recipient, &crossed),
                    membership_mismatch,
                )?;
            }
            Some(json!({
                "schemaVersion": 1,
                "transactionId": receipt.transaction_id,
                "extrinsicBlake2b256": receipt.extrinsic_hash,
                "intentId": receipt.intent_id,
                "claimChecked": true,
                "membershipChecked": true,
            }))
        } else {
            None
        };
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
        let dust_report = json!({
            "transactionId": receipt.transaction_id,
            "extrinsicBlake2b256": receipt.extrinsic_hash,
            "fundingSegment": noctium_runtime::funding::FUNDING_SEGMENT,
            "dustSpendCount": dust.count,
            "dustSpentSpecks": dust.specks.to_string(),
        });
        println!("NOCTIUM_FUNDED_MINT_DUST={dust_report}");
        if let Some(settled_release_report) = settled_release_report {
            println!("NOCTIUM_FUNDED_MINT_SETTLED_RELEASE={settled_release_report}");
        }
}
