use super::*;
use anyhow::{Context as _, ensure};
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::structure::{ContractCall, INITIAL_PARAMETERS, LedgerState};
use noctium_runtime::{
    assembly::{CheckedNativeCall, CompositionOffer},
    create_state,
    proof::{CompositionDraft, IndependentComposition},
};
use onchain_runtime::{
    context::QueryContext,
    error::TranscriptRejected,
    state::{ContractState, EntryPointBuf},
    vm_error::OnchainProgramError,
};

const OWNER: &str = "NOCTIUM_ASSURANCE_MINT_SEED_OWNER";
const OFFERS: &str = "NOCTIUM_MINT_SEED_OFFERS ";
const AMOUNT: u64 = 12;
const OPENING: u64 = 113;

fn artifacts_directory() -> anyhow::Result<std::path::PathBuf> {
    Ok(std::env::var_os("NOCTIUM_MINT_BINDING_ARTIFACTS")
        .context("missing mint binding artifacts")?
        .into())
}

#[test]
#[ignore = "internal mint-only producer for the offline composition check"]
fn owner() -> anyhow::Result<()> {
    ensure!(
        std::env::var_os(OWNER).is_some(),
        "{OWNER}: only confidential_token_mint_independent_seed_offers starts this test"
    );
    let [address_hex, recipient_hex, state_hex]: [String; 3] =
        serde_json::from_reader(std::io::stdin().lock())?;
    let address = ContractAddress(HashOutput(
        hex::decode(address_hex)?
            .try_into()
            .map_err(|_| anyhow::anyhow!("invalid mint address"))?,
    ));
    let recipient: [u8; 32] = hex::decode(recipient_hex)?
        .try_into()
        .map_err(|_| anyhow::anyhow!("invalid mint recipient"))?;
    let initial: ContractState<Db> =
        serialize::tagged_deserialize(hex::decode(state_hex)?.as_slice())?;
    let (plan, circuit, control) = load_pinned_mint(&artifacts_directory()?.join("callee"))?;
    let key = map_record(&plan, &initial.data, "encryptionKeys", &recipient);
    let [key_x, key_y] = key.as_slice() else {
        anyhow::bail!("invalid registered key");
    };

    // Both roles use the agreed synthetic amount and opening. Only this
    // process prepares mint inputs and supplies the two freshSeed replies.
    let mut values = BTreeMap::from([
        ("recipient".into(), bytes(&recipient)),
        ("value".into(), json!(AMOUNT.to_string())),
        (
            "recipientPk".into(),
            point_json_from_coordinates([*key_x, *key_y]),
        ),
        ("epoch".into(), json!("1")),
    ]);
    let previous = map_record(&plan, &initial.data, "pending", &recipient);
    ensure!(previous.len() == 4, "invalid entering pending ciphertext");
    for (name, field) in ["previousC1X", "previousC1Y", "previousC2X", "previousC2Y"]
        .into_iter()
        .zip(previous)
    {
        values.insert(name.into(), json!(field_decimal(field)));
    }

    let offers = [[0x31; 32], [0x32; 32]]
        .into_iter()
        .map(|seed| -> anyhow::Result<String> {
            let inputs = collect_native_inputs(
                "mint",
                &control,
                values.clone(),
                &[0; 32],
                &[0; 32],
                &[seed],
                None,
                2,
            );
            let execution = prepare(&plan, &inputs, &initial.data, &INITIAL_PARAMETERS, address)?;
            let offer = CheckedNativeCall {
                execution: &execution,
                circuit: &circuit,
                initial_context: QueryContext::new(initial.data.clone(), address),
                entry_point: EntryPointBuf(b"mint".to_vec()),
                communication_commitment_rand: Fr::from(OPENING),
            }
            .composition_offer(&INITIAL_PARAMETERS)?;
            Ok(hex::encode(offer.public_bytes()?))
        })
        .collect::<anyhow::Result<Vec<_>>>()?;
    println!("{OFFERS}{}", serde_json::to_string(&offers)?);
    Ok(())
}

fn request_offers(request: [String; 3]) -> anyhow::Result<[String; 2]> {
    use std::process::{Command, Stdio};

    let mut child = Command::new(std::env::current_exe()?)
        .args([
            "mint_seed_owners::owner",
            "--exact",
            "--ignored",
            "--nocapture",
        ])
        .env_clear()
        .env("NOCTIUM_MINT_BINDING_ARTIFACTS", artifacts_directory()?)
        .env(OWNER, "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let sent = serde_json::to_writer(
        child.stdin.take().expect("piped mint owner input"),
        &request,
    );
    let output = child.wait_with_output()?;
    sent?;
    ensure!(
        output.status.success(),
        "mint seed owner exited with {}",
        output.status
    );
    let stdout = std::str::from_utf8(&output.stdout)?;
    let mut frames = stdout
        .lines()
        .filter_map(|line| line.split_once(OFFERS).map(|(_, frame)| frame));
    let frame = frames.next().context("missing public mint owner offers")?;
    ensure!(
        frames.next().is_none(),
        "unexpected second mint owner frame"
    );
    Ok(serde_json::from_str(frame)?)
}

fn caller_material(directory: &std::path::Path) -> anyhow::Result<(Plan, IrSource)> {
    let read = |suffix: &str, digest: &str| -> anyhow::Result<Vec<u8>> {
        let file = directory.join(format!(
            "caller/OpenZeppelinPort.TokenMinter.claimMint{suffix}"
        ));
        let bytes = std::fs::read(file)?;
        assert_eq!(
            noctium_runtime::artifacts::digest(&bytes),
            digest,
            "unexpected caller {suffix}"
        );
        Ok(bytes)
    };
    let plan = serde_json::from_slice(&read(
        ".impact.json",
        "20fdef88be3ca791d94648bda3d593be70c0b7165d382dc0eb0123d29fc96b55",
    )?)?;
    let circuit = IrSource::load(
        read(
            ".zkir",
            "9bd9c7e3418e11db2a486705438f505da8f0e5d44fa81551964580aab8172e23",
        )?
        .as_slice(),
    )?;
    Ok((plan, circuit))
}

#[test]
#[ignore = "requires fresh caller and callee artifacts in NOCTIUM_MINT_BINDING_ARTIFACTS"]
fn confidential_token_mint_independent_seed_offers() -> anyhow::Result<()> {
    let directory = artifacts_directory()?;
    let callee_directory = directory.join("callee");
    let (fixture, _, initial_mint) = ObservedMint::register(&callee_directory)?;
    let (caller_plan, caller_circuit) = caller_material(&directory)?;
    let caller = ContractAddress(HashOutput([0xc2; 32]));
    let mint = ContractAddress(HashOutput([0xaa; 32]));
    let initial_caller = create_state(
        &caller_plan,
        &BTreeMap::from([
            ("route".into(), bytes(&mint.0.0)),
            ("issuanceCount".into(), json!("0")),
        ]),
    )?;
    let execution = prepare(
        &caller_plan,
        &BTreeMap::from([
            ("opening".into(), json!(field_decimal(Fr::from(OPENING)))),
            ("recipient".into(), bytes(&fixture.account)),
            ("value".into(), json!(AMOUNT.to_string())),
        ]),
        &initial_caller,
        &INITIAL_PARAMETERS,
        caller,
    )?;
    assert_eq!(
        state_cell(&caller_plan, &execution.after.state, "issuanceCount"),
        &AlignedValue::from(1u64)
    );
    let caller_offer = CheckedNativeCall {
        execution: &execution,
        circuit: &caller_circuit,
        initial_context: QueryContext::new(initial_caller.clone(), caller),
        entry_point: EntryPointBuf(b"claimMint".to_vec()),
        communication_commitment_rand: Fr::from(53u64),
    }
    .composition_offer(&INITIAL_PARAMETERS)?;
    let caller_offer_bytes = caller_offer.public_bytes()?;
    let caller_offer = CompositionOffer::from_public_bytes(&caller_offer_bytes)?;

    let mut snapshot = LedgerState::<Db>::new("local");
    let mut caller_contract = ContractState::<Db>::default();
    caller_contract.data = initial_caller;
    snapshot.contract = snapshot.contract.insert(caller, caller_contract);
    let mut mint_contract = ContractState::<Db>::default();
    mint_contract.data = initial_mint.clone();
    let mut state_bytes = Vec::new();
    serialize::tagged_serialize(&mint_contract, &mut state_bytes)?;
    snapshot.contract = snapshot.contract.insert(mint, mint_contract);
    let [first, second] = request_offers([
        hex::encode(mint.0.0),
        hex::encode(fixture.account),
        hex::encode(state_bytes),
    ])?;

    let first_mint = CompositionOffer::from_public_bytes(&hex::decode(first)?)?;
    let second_mint = CompositionOffer::from_public_bytes(&hex::decode(second)?)?;
    assert_eq!(first_mint.commitment(), second_mint.commitment());
    let ttl = 1_800_000_000;
    let frozen = IndependentComposition::freeze(
        &[caller_offer.clone(), first_mint],
        &snapshot,
        ttl,
        &mut rand::rngs::OsRng,
    )?;
    let binding = frozen.draft().binding_commitment();
    let alternate =
        CompositionDraft::from_offers(&[caller_offer, second_mint], &snapshot, binding, ttl)?;

    let secret = encryption_scalar(&fixture.encryption_secret);
    let cost = &snapshot.parameters.cost_model.runtime_cost_model;
    let replay_mint_slot = |slot: &ContractCall<(), Db>, entering: &ChargedState<Db>| {
        let mut context = QueryContext::new(entering.clone(), slot.address);
        for transcript in slot
            .guaranteed_transcript
            .iter()
            .chain(&slot.fallible_transcript)
        {
            context = context.run_transcript(transcript, cost)?.context;
        }
        Ok::<_, TranscriptRejected<Db>>(context.state)
    };
    let replay = |draft: &CompositionDraft| -> anyhow::Result<_> {
        let [caller_slot, mint_slot] = draft.calls() else {
            anyhow::bail!("expected a caller and a mint");
        };
        assert_eq!(caller_slot.address, caller);
        assert_eq!(mint_slot.address, mint);
        assert_eq!(caller_slot.entry_point.0, b"claimMint");
        assert_eq!(mint_slot.entry_point.0, b"mint");
        assert!(caller_slot.calls(mint_slot));
        let after = replay_mint_slot(mint_slot, &initial_mint)
            .map_err(|_| anyhow::anyhow!("mint offer did not replay from the entering state"))?;
        assert_eq!(fixture.supply(&after)?, u128::from(AMOUNT));
        assert_eq!(
            map_record(&fixture.plan, &after, "creditEpochs", &fixture.account),
            [Fr::from(1u64)]
        );
        let pending = fixture.pending(&after);
        assert_eq!(decrypt_small(pending, secret, AMOUNT), AMOUNT);
        let (count, memos) = memo_records(&fixture.plan, &after, &fixture.account);
        assert_eq!(count, 1);
        let [memo] = memos.as_slice() else {
            anyhow::bail!("expected one mint memo");
        };
        let [x, y, memo_amount] = memo.as_slice() else {
            anyhow::bail!("invalid mint memo coordinates");
        };
        let memo = Memo {
            ephemeral: point_from_coordinates(*x, *y),
            amount: *memo_amount,
        };
        assert_eq!(decrypt_credit_memo(memo, secret, AMOUNT), AMOUNT);
        Ok((caller_slot.public_inputs(binding)?, pending, memo, after))
    };
    let (first_caller, first_pending, first_memo, first_after) = replay(frozen.draft())?;
    let (second_caller, second_pending, second_memo, _) = replay(&alternate)?;
    assert_eq!(first_caller, second_caller);
    assert_ne!(first_pending.c1, second_pending.c1);
    assert_ne!(first_memo.ephemeral, second_memo.ephemeral);
    // A successful sibling mint advanced the entering state. The second
    // offer's checked reads still refer to the original snapshot.
    assert!(
        matches!(
            replay_mint_slot(&alternate.calls()[1], &first_after),
            Err(TranscriptRejected::Execution(
                OnchainProgramError::ReadMismatch { .. }
            )),
        ),
        "stale mint offer did not report a ledger read mismatch"
    );
    println!(
        "independent native mint seeds matched one caller claim and distinct encrypted credits"
    );
    Ok(())
}
