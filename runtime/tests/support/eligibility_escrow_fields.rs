//! Public field comparison for the synthetic two-contract escrow fixture.
use anyhow::{Result, ensure};
use ledger::structure::{ContractCall, INITIAL_PARAMETERS, ProofKind};
use noctium_runtime::{Db, field_decimal};
use onchain_runtime::{ops::Op, transcript::Transcript};
use serde_json::{Value as Json, json};
use transient_crypto::{commitment::Pedersen, curve::Fr, hash::transient_hash, repr::FieldRepr};

fn serialized_hex(value: &impl serialize::Serializable) -> Result<String> {
    let mut bytes = Vec::new();
    serialize::Serializable::serialize(value, &mut bytes)?;
    Ok(hex::encode(bytes))
}

fn metadata(part: &Transcript<Db>) -> Result<Json> {
    Ok(json!({
        "operationCount": part.program.len(),
        "computeTime": part.gas.compute_time.into_picoseconds(),
        "readTime": part.gas.read_time.into_picoseconds(),
        "bytesWritten": part.gas.bytes_written,
        "bytesDeleted": part.gas.bytes_deleted,
        "effects": serialized_hex(&part.effects)?,
    }))
}

// The fixture has no inactive operations. A sealed transcript therefore has
// the same program and gas as its pre-preview partition, with no Noop costs.
pub fn public_case<P: ProofKind<Db>>(
    call: &ContractCall<P, Db>,
    parent: Pedersen,
    statement: &[Fr],
    tag: Fr,
) -> Result<Json> {
    let commitment = transient_hash(&[Fr::from(11u64), Fr::from(7u64), tag]);
    let (communication, public_value, count, width) = match call.entry_point.0.as_slice() {
        b"authorize" => (commitment, tag, 12, 40),
        b"release" => {
            ensure!(
                statement.get(29) == Some(&commitment),
                "wrong public registry claim"
            );
            (transient_hash(&[Fr::from(53u64)]), commitment, 27, 87)
        }
        _ => anyhow::bail!("unexpected escrow entrypoint"),
    };
    ensure!(
        statement.len() == width,
        "unexpected escrow statement width"
    );
    ensure!(
        call.communication_commitment == communication && statement[1] == communication,
        "escrow communication header differs from fixture"
    );
    let mut groups = Vec::with_capacity(count);
    for op in call
        .guaranteed_transcript
        .iter()
        .chain(&call.fallible_transcript)
        .flat_map(|part| part.program.iter_deref())
    {
        ensure!(!matches!(op, Op::Noop { .. }), "unexpected escrow Noop");
        let mut fields = Vec::new();
        op.field_repr(&mut fields);
        groups.push(fields);
    }
    ensure!(
        groups.len() == count && groups.iter().flatten().eq(statement[2..].iter()),
        "escrow operation groups differ from the verified statement"
    );
    let costs = &INITIAL_PARAMETERS.cost_model.runtime_cost_model;
    let public = groups
        .into_iter()
        .map(|g| g.into_iter().map(field_decimal).collect::<Vec<_>>())
        .collect::<Vec<_>>();
    Ok(json!({
        "tagOrCommitment": field_decimal(public_value),
        "groups": public,
        "statement": statement.iter().copied().map(field_decimal).collect::<Vec<_>>(),
        "communication": field_decimal(communication),
        "address": hex::encode(call.address.0.0),
        "entryPoint": hex::encode(&call.entry_point.0),
        "parentPedersen": serialized_hex(&parent)?,
        "noopConstant": costs.noop_constant.into_picoseconds(),
        "noopCoefficient": costs.noop_coeff_arg.into_picoseconds(),
        "guaranteed": call.guaranteed_transcript.as_deref().map(metadata).transpose()?,
        "fallible": call.fallible_transcript.as_deref().map(metadata).transpose()?,
    }))
}
