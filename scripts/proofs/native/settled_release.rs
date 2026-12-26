// The caller supplies the sealed statements after checking both proofs and
// the receipt for this pair. This compares only the selected release fields.
pub(super) fn check_settled_mint_release(
    caller_fields: &[Fr],
    mint_fields: &[Fr],
    frozen_bindings: [Fr; 2],
    token_address: &[u8; 32],
    recipient: &[u8; 32],
    mint_commitment: Fr,
    mint_plan: &Plan,
    entering: &ChargedState<Db>,
) -> anyhow::Result<()> {
    fn bytes32_fields(bytes: &[u8; 32]) -> [Fr; 2] {
        let mut low = *bytes;
        low[31] = 0;
        [
            Fr::from(u64::from(bytes[31])),
            Fr::from_le_bytes(&low).expect("31 bytes fit in a field element"),
        ]
    }

    anyhow::ensure!(
        caller_fields.len() == 43 && mint_fields.len() == 300,
        "unexpected settled mint statement width"
    );

    // Ledger binds the shared parent to each call's address, entry point and gas.
    // Compare the two headers in the same order as the frozen draft.
    anyhow::ensure!(
        [caller_fields[0], mint_fields[0]] == frozen_bindings,
        "settled mint binding differs from the frozen call"
    );

    let f = Fr::from;
    let tag = -f(2u64);
    let [target_hi, target_lo] = bytes32_fields(token_address);
    let mint_selector = onchain_runtime::state::EntryPointBuf(b"mint".to_vec()).ep_hash();
    let [selector_hi, selector_lo] = bytes32_fields(&mint_selector.0);
    // The two header fields precede claimMint groups 2 (route) and 7 (claim).
    let route = [f(12), f(1), f(32), target_hi, target_lo];
    let claim = [
        f(16), f(1), f(3), f(32), f(32), tag, target_hi, target_lo, selector_hi, selector_lo,
        mint_commitment,
    ];
    anyhow::ensure!(
        caller_fields[1] != mint_commitment
            && mint_fields[1] == mint_commitment
            && caller_fields[7..12] == route
            && caller_fields[19..30] == claim,
        "settled mint caller claim differs from the submitted target"
    );

    let StateValue::Array(root) = entering.get_ref() else {
        anyhow::bail!("unexpected entering token state layout");
    };
    anyhow::ensure!(
        mint_plan.entrypoint == "mint" && root.len() == mint_plan.state.len(),
        "unexpected entering token state layout"
    );
    let key = AlignedValue::from(*recipient);
    let present = |slot: usize, name: &str| -> anyhow::Result<bool> {
        let declaration = mint_plan
            .state
            .get(slot)
            .ok_or_else(|| anyhow::anyhow!("missing entering token map declaration"))?;
        anyhow::ensure!(
            declaration.name == name
                && declaration.kind.pointer("/tree/map/0").and_then(Json::as_str)
                    == Some("Bytes<32>"),
            "unexpected entering token map declaration"
        );
        let Some(StateValue::Map(map)) = root.get(slot) else {
            anyhow::bail!("unexpected entering token map");
        };
        Ok(map.get(&key).is_some())
    };
    let has_memos = present(3, "memos")?;
    let has_epoch = present(4, "creditEpochs")?;

    // Match ConfidentialTokenMintRelease.allowed, groups 28 through 45.
    // The start includes the two header fields. Absent children authorize
    // their corresponding initialization. Present children leave zero padding.
    let [key_hi, key_lo] = bytes32_fields(recipient);
    let push_key = [f(16), f(1), f(1), f(32), key_hi, key_lo];
    let membership = |slot: u64, present: bool| {
        [
            [f(48), f(80), f(1), f(1), f(slot)].as_slice(),
            push_key.as_slice(),
            [f(24), f(12), f(1), f(1), f(present as u64)].as_slice(),
        ]
        .concat()
    };
    let mut expected = membership(3, has_memos);
    if has_memos {
        expected.extend([f(0); 19]);
    } else {
        expected.extend([f(112), f(1), f(1), f(3)]);
        expected.extend(push_key);
        expected.extend([17, 51, 0, 0, 1, 1, 8, 0, 146].map(f));
    }
    expected.extend(membership(4, has_epoch));
    if has_epoch {
        expected.extend([f(0); 16]);
    } else {
        expected.extend([f(112), f(1), f(1), f(4)]);
        expected.extend(push_key);
        expected.extend([17, 1, 1, 8, 0, 146].map(f));
    }
    anyhow::ensure!(
        mint_fields[124..191] == expected,
        "settled mint membership differs from the entering token state"
    );
    Ok(())
}
