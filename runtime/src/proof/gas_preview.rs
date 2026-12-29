use super::*;

pub(super) struct CallPreview<P: ProofKind<Db>> {
    pub(super) call: ContractCall<P, Db>,
    pub(super) statement: Vec<Fr>,
}

pub(super) fn preview_transcript_activity(
    old: &onchain_runtime::transcript::Transcript<Db>,
    activity: &[Option<usize>],
    cursor: &mut usize,
    cost_model: &onchain_runtime::cost_model::CostModel,
) -> Result<onchain_runtime::transcript::Transcript<Db>> {
    let mut program = Vec::new();
    for op in old.program.iter_deref() {
        while let Some(Some(skip)) = activity.get(*cursor) {
            let skip = u32::try_from(*skip).map_err(|_| Error::UnsupportedActivity)?;
            program.push(onchain_runtime::ops::Op::Noop { n: skip });
            *cursor = (*cursor).checked_add(1).ok_or(Error::UnsupportedActivity)?;
        }
        if !matches!(activity.get(*cursor), Some(None)) {
            return Err(Error::UnsupportedActivity);
        }
        program.push((*op).clone());
        *cursor = (*cursor).checked_add(1).ok_or(Error::UnsupportedActivity)?;
    }
    while let Some(Some(skip)) = activity.get(*cursor) {
        let skip = u32::try_from(*skip).map_err(|_| Error::UnsupportedActivity)?;
        program.push(onchain_runtime::ops::Op::Noop { n: skip });
        *cursor = (*cursor).checked_add(1).ok_or(Error::UnsupportedActivity)?;
    }

    let mut merged = Vec::with_capacity(program.len());
    let mut pending_noop = 0u32;
    let mut added_gas = 0u64;
    for op in program {
        match op {
            onchain_runtime::ops::Op::Noop { n } => {
                pending_noop = pending_noop
                    .checked_add(n)
                    .ok_or(Error::UnsupportedActivity)?;
            }
            op => {
                if pending_noop != 0 {
                    added_gas = added_gas
                        .checked_add(noop_gas(cost_model, pending_noop)?)
                        .ok_or(Error::UnsupportedActivity)?;
                    merged.push(onchain_runtime::ops::Op::Noop { n: pending_noop });
                    pending_noop = 0;
                }
                merged.push(op);
            }
        }
    }
    if pending_noop != 0 {
        added_gas = added_gas
            .checked_add(noop_gas(cost_model, pending_noop)?)
            .ok_or(Error::UnsupportedActivity)?;
        merged.push(onchain_runtime::ops::Op::Noop { n: pending_noop });
    }
    let original_gas = old.gas.compute_time.into_picoseconds();
    let compute_time = original_gas
        .checked_add(added_gas)
        .ok_or(Error::UnsupportedActivity)?;
    let mut transcript = old.clone();
    transcript.program = merged.into();
    transcript.gas.compute_time = CostDuration::from_picoseconds(compute_time);
    Ok(transcript)
}

pub(super) fn noop_gas(
    cost_model: &onchain_runtime::cost_model::CostModel,
    count: u32,
) -> Result<u64> {
    let linear = cost_model
        .noop_coeff_arg
        .into_picoseconds()
        .checked_mul(u64::from(count))
        .ok_or(Error::UnsupportedActivity)?;
    cost_model
        .noop_constant
        .into_picoseconds()
        .checked_add(linear)
        .ok_or(Error::UnsupportedActivity)
}

pub(super) fn preview_call_activity<P: ProofKind<Db>>(
    call: &ContractCall<P, Db>,
    activity: &[Option<usize>],
    binding_commitment: Pedersen,
    cost_model: &onchain_runtime::cost_model::CostModel,
) -> Result<CallPreview<P>> {
    let op_count = call
        .guaranteed_transcript
        .iter()
        .chain(call.fallible_transcript.iter())
        .try_fold(0usize, |count, transcript| {
            count.checked_add(transcript.program.len())
        })
        .ok_or(Error::UnsupportedActivity)?;
    if activity.iter().filter(|entry| entry.is_none()).count() != op_count {
        return Err(Error::UnsupportedActivity);
    }
    let mut call = call.clone();
    let mut cursor = 0usize;
    if let Some(old) = call.guaranteed_transcript.as_ref() {
        call.guaranteed_transcript = Some(storage::arena::Sp::new(preview_transcript_activity(
            old,
            activity,
            &mut cursor,
            cost_model,
        )?));
    }
    if let Some(old) = call.fallible_transcript.as_ref() {
        call.fallible_transcript = Some(storage::arena::Sp::new(preview_transcript_activity(
            old,
            activity,
            &mut cursor,
            cost_model,
        )?));
    }
    if cursor != activity.len() {
        return Err(Error::UnsupportedActivity);
    }
    let statement = call
        .public_inputs(binding_commitment)
        .map_err(|_| Error::InvalidIntent)?;
    Ok(CallPreview { call, statement })
}
