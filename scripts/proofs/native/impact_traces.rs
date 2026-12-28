/// The ledger instructions of one call and what refused it. The Lean side evaluates the compiled
/// plan for the same call, so both rows must be equal.
struct TracedCall<'a> {
    contract: &'a str,
    entrypoint: &'a str,
    plan: &'a Plan,
    circuit: &'a CheckedCircuit,
    address: coin_structure::contract::ContractAddress,
}

impl TracedCall<'_> {
    /// `earlier` is a state that accepts the same instructions. A call that the ledger refuses
    /// never becomes an execution, so its instructions come from there.
    fn trace(
        &self,
        inputs: &BTreeMap<String, Json>,
        state: &ChargedState<Db>,
        earlier: &ChargedState<Db>,
    ) -> anyhow::Result<Json> {
        use transient_crypto::repr::FieldRepr;

        let build = |state: &ChargedState<Db>| {
            prepare(
                self.plan,
                inputs,
                state,
                &ledger::structure::INITIAL_PARAMETERS,
                self.address,
            )
        };
        let (execution, refused_at) = match build(state) {
            Ok(execution) => (execution, None),
            Err(error) => match error.root_cause().to_string().as_str() {
                "unsigned value outside declared type" => {
                    return Ok(self.row(inputs, Some("operand"), None, None));
                }
                "native state transcript rejected (spent nullifier or state mismatch)" => {
                    let execution = build(earlier)?;
                    let at = first_refused(&execution.program, state, self.address)?;
                    (execution, Some(at))
                }
                _ => return Err(error),
            },
        };
        let checked = accept_or_refuse(check(&execution, self.circuit).map_err(Into::into))?;
        let (refused_by, at) = match (checked, refused_at) {
            (None, _) => (Some("circuit"), None),
            (Some(_), Some(at)) => (Some("ledger"), Some(at)),
            (Some(_), None) => (None, None),
        };
        let groups: Vec<Vec<Fr>> = execution.program.iter().map(FieldRepr::field_vec).collect();
        anyhow::ensure!(
            groups
                .iter()
                .flatten()
                .eq(execution.preimage.public_transcript_inputs.iter()),
            "the instructions differ from the proof input"
        );
        Ok(self.row(inputs, refused_by, at, Some(groups)))
    }

    fn row(
        &self,
        inputs: &BTreeMap<String, Json>,
        refused_by: Option<&str>,
        at: Option<usize>,
        groups: Option<Vec<Vec<Fr>>>,
    ) -> Json {
        let groups = groups.map(|groups| {
            groups
                .into_iter()
                .map(|group| group.into_iter().map(field_decimal).collect::<Vec<_>>())
                .collect::<Vec<_>>()
        });
        json!({
            "contract": self.contract,
            "entrypoint": self.entrypoint,
            "inputs": inputs,
            "accepted": refused_by.is_none(),
            "refusedBy": refused_by,
            "at": at,
            "groups": groups,
        })
    }
}

/// Run ever longer prefixes until an instruction fails. A prefix that only stops early leaves a
/// deeper stack, which is a different error.
fn first_refused(
    program: &noctium_runtime::Program,
    state: &ChargedState<Db>,
    address: coin_structure::contract::ContractAddress,
) -> anyhow::Result<usize> {
    use onchain_runtime::{context::QueryContext, error::TranscriptRejected};

    let context = QueryContext::new(state.clone(), address);
    let cost = &ledger::structure::INITIAL_PARAMETERS
        .cost_model
        .runtime_cost_model;
    (0..program.len())
        .find(|last| {
            matches!(
                context.query(&program[..=*last], None, cost),
                Err(TranscriptRejected::Execution(_))
            )
        })
        .ok_or_else(|| anyhow::anyhow!("the ledger refused no single instruction"))
}
