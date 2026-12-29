use super::*;
use transient_crypto::hash::transient_hash;

#[derive(Clone, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub(super) struct Claim {
    sequence: u64,
    address: [u8; 32],
    selector: [u8; 32],
    fields: Vec<String>,
}

pub(super) fn check(execution: &Execution, claims: &[Claim]) -> Result<()> {
    let mut actual = execution
        .guaranteed
        .iter()
        .chain(execution.fallible.iter())
        .flat_map(|t| t.effects.claimed_contract_calls.iter())
        .map(|claim| claim.into_inner())
        .collect::<Vec<_>>();
    actual.sort_by_key(|row| row.0);
    ensure!(claims.len() == actual.len(), "claim count");
    for (i, (claim, (seq, target, selector, digest))) in claims.iter().zip(actual).enumerate() {
        let fields = claim.fields()?;
        ensure!(
            !fields.is_empty()
                && seq == i as u64
                && claim.sequence == seq
                && target.0.0 == claim.address
                && selector.0 == claim.selector
                && transient_hash(&fields) == digest,
            "source and query claims differ"
        );
    }
    Ok(())
}

impl Claim {
    pub(super) fn same_call(&self, other: &Claim) -> bool {
        self.address == other.address
            && self.selector == other.selector
            && self.fields.iter().skip(1).eq(other.fields.iter().skip(1))
    }

    fn fields(&self) -> Result<Vec<Fr>> {
        self.fields.iter().map(|value| field(value)).collect()
    }
}

pub(super) struct Child {
    address: [u8; 32],
    selector: [u8; 32],
    opening: Fr,
    arguments: Vec<Fr>,
    results: Option<Vec<Fr>>,
}

impl Child {
    pub(super) fn new(
        ops: &Operations,
        book: &Book,
        opening: Fr,
        accepted: Option<&Execution>,
    ) -> Result<Self> {
        let visit = book.visit.as_ref().context("missing child visit")?;
        let plan = &ops[&format!("{}.{}", book.contract, visit.operation)].plan;
        let mut arguments = Vec::new();
        for name in &plan.call_inputs {
            let value = visit.inputs.get(name).context("missing call argument")?;
            arguments.extend(input_fields(plan, name, value)?);
        }
        let results = accepted.map(result_fields).transpose()?;
        Ok(Self {
            address: book.address,
            selector: EntryPointBuf(visit.operation.as_bytes().to_vec())
                .ep_hash()
                .0,
            opening,
            arguments,
            results,
        })
    }

    fn differences(&self, claim: &Claim) -> Result<Vec<&'static str>> {
        let fields = claim.fields()?;
        let (opening, rest) = fields.split_first().context("empty claim")?;
        let (arguments, results) = rest.split_at(self.arguments.len().min(rest.len()));
        let same_results = match &self.results {
            Some(expected) => results == expected,
            None => true,
        };
        Ok([
            ("address", claim.address == self.address),
            ("selector", claim.selector == self.selector),
            ("opening", *opening == self.opening),
            ("arguments", arguments == self.arguments),
            ("results", same_results),
        ]
        .into_iter()
        .filter_map(|(part, same)| (!same).then_some(part))
        .collect())
    }
}

pub(super) fn difference(claims: &[Claim], child: Option<&Child>) -> Result<Option<String>> {
    let Some(child) = child else {
        return Ok(Some("no call".into()));
    };
    let mut parts = Vec::new();
    for claim in claims {
        parts.push(child.differences(claim)?);
    }
    parts.sort_by_key(Vec::len);
    let closest = parts.first().context("no contract call claim")?;
    Ok(match (closest.is_empty(), parts.len()) {
        (true, 1) => None,
        (true, _) => Some("no call".into()),
        (false, _) => Some(closest.join(", ")),
    })
}
