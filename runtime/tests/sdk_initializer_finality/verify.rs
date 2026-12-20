use anyhow::{Context, Result, ensure};
use base_crypto::fab::AlignedValue;
use ledger::structure::{ContractAction, PedersenDowngradeable, ProofVersioned, Transaction};
use noctium_runtime::{
    Db,
    artifacts::digest,
    deployment_audit::{decode, encode},
    field_value,
    funding::{CONTRACT_SEGMENT, FUNDING_SEGMENT, SealedTransaction},
};
use onchain_runtime::{communication_commitment, state::ContractState};
use transient_crypto::{
    commitment::PureGeneratorPedersen,
    curve::Fr,
    proofs::{PARAMS_VERIFIER, ParamsVerifier},
};

fn statement(binding: Fr, opening: Fr, seed: u64) -> [Fr; 40] {
    let f = Fr::from;
    let result = field_value(f(seed));
    let communication = communication_commitment(AlignedValue::concat(&[]), result, opening);
    let tag = -f(2u64);
    // The 11 Impact groups assert allow, read the initial amount and spent
    // cells, then write 1 to the spent cell. The call returns the amount.
    #[rustfmt::skip]
    let fields = [
        binding, communication,
        f(16), f(1), f(1), tag, f(1),
        f(12), f(1), tag, f(1),
        f(48),
        f(80), f(1), tag, f(0),
        f(12), f(1), tag, f(seed),
        f(48),
        f(80), f(1), tag, f(1),
        f(12), f(1), tag, f(0),
        f(16), f(1), f(1), tag, f(1),
        f(17), f(1), f(1), tag, f(1),
        f(145),
    ];
    fields
}

pub(super) fn inspect(
    bytes: &[u8],
    initial: &ContractState<Db>,
    address: &str,
    seed: u64,
    opening: Fr,
    params: &ParamsVerifier,
) -> Result<()> {
    let transaction: SealedTransaction = decode(bytes)?;
    ensure!(
        encode(&transaction)? == bytes,
        "noncanonical inspect transaction"
    );
    let Transaction::Standard(tx) = transaction else {
        anyhow::bail!("wrong sealed inspect transaction type");
    };
    let fee = tx
        .intents
        .get(&FUNDING_SEGMENT)
        .context("missing fee intent")?;
    let dust = fee.dust_actions.as_ref().context("missing DUST action")?;
    ensure!(
        dust.spends.iter_deref().next().is_some(),
        "missing DUST spend"
    );
    let intent = tx
        .intents
        .get(&CONTRACT_SEGMENT)
        .context("missing inspect intent")?;
    let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
        anyhow::bail!("missing inspect call");
    };
    ensure!(
        intent.actions.len() == 1
            && call.entry_point.0 == b"inspect"
            && hex::encode(call.address.0.0) == address,
        "wrong sealed inspect call"
    );
    let ProofVersioned::V3(proof) = &call.proof else {
        anyhow::bail!("missing V3 inspect proof");
    };
    let operation = initial
        .operations
        .get(&call.entry_point)
        .context("missing installed inspect operation")?;
    let verifier = operation
        .v3_vk()
        .context("missing installed inspect verifier")?;
    ensure!(
        digest(&encode(verifier)?) == super::VERIFIER,
        "wrong installed inspect verifier"
    );
    let binding =
        <PureGeneratorPedersen as PedersenDowngradeable<Db>>::downgrade(&intent.binding_commitment);
    let fields = call.public_inputs(binding)?;
    // The ledger derives the first field from the sealed intent commitment.
    // Reconstruct the return commitment and the full Impact program separately.
    let binding_input = *fields.first().context("missing inspect binding")?;
    ensure!(
        fields.as_slice() == statement(binding_input, opening, seed),
        "wrong sealed inspect statement or amount result for seed {seed}"
    );
    verifier.verify(params, proof, fields.iter().copied())?;
    verifier.verify(&PARAMS_VERIFIER, proof, fields.iter().copied())?;
    for index in 0..fields.len() {
        let mut changed = fields.clone();
        changed[index] = Fr::from(u64::from(fields[index] == Fr::from(0u64)));
        ensure!(
            verifier.verify(params, proof, changed.into_iter()).is_err(),
            "inspect proof accepted changed statement field {index}"
        );
    }
    Ok(())
}
