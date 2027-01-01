use super::*;
use noctium_runtime::{
    Db, Execution, MODULUS, ScalarType, input_fields,
    zkir::{Identifier, Instruction, IrSource, ir::Operand, ir_types::IrType},
};
use num_bigint::BigUint;
use onchain_runtime::context::QueryContext;
use std::sync::Arc;
use transient_crypto::{curve::Fr, hash::transient_commit, proofs::ProofPreimage};

#[path = "statement.rs"]
mod statement;
use statement::{Texts, Verdict};
#[path = "wires.rs"]
mod wires;

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Change {
    names: Vec<String>,
    state: Option<String>,
    inputs: Fields,
    before: Fields,
    after: Fields,
    outputs: Fields,
    events: Option<Vec<RecordedEvent>>,
    pub(super) refused: Option<bool>,
    #[serde(default)]
    duplicate: bool,
    #[serde(default, rename = "refusalStart")]
    refusal_start: bool,
    #[serde(default, rename = "invalidPoint")]
    invalid_point: bool,
    #[serde(rename = "preparationRefusal")]
    preparation_refusal: Option<PreparationRefusal>,
    #[serde(rename = "refusalSite")]
    refusal_site: Option<RefusalSite>,
}

impl Change {
    pub(super) fn describe(&self, original: &Call) -> Vec<String> {
        let state = self.state.iter().map(|field| format!("starting {field}"));
        state.chain(self.inputs_changed(original)).collect()
    }

    fn inputs_changed(&self, original: &Call) -> Vec<String> {
        let names = self.names.iter().cloned();
        names
            .filter(|name| self.inputs.get(name) != original.inputs.get(name))
            .collect()
    }

    pub(super) fn source_call(&self, original: &Call) -> Call {
        Call {
            operation: original.operation.clone(),
            contract: original.contract.clone(),
            scope: original.scope,
            block_time_seconds: original.block_time_seconds,
            inputs: self.inputs.clone(),
            constructor: None,
            wallet: Fields::new(),
            wallet_calls: vec![],
            wallet_rule: None,
            source_reason: None,
            later_refusal: None,
            unchecked_wallet: false,
            wallet_after: Fields::new(),
            before: self.before.clone(),
            after: self.after.clone(),
            outputs: self.outputs.clone(),
            events: self.events.clone(),
            invalid_point: self.invalid_point,
            refused: self.refused == Some(true),
            any_constraint: self.refused == Some(true),
            preparation_refusal: self.preparation_refusal,
            ledger_refusal: None,
            refusal_site: self.refusal_site.clone(),
            changes: None,
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Tape {
    Argument,
    Private,
    Public,
}

struct Slot {
    name: String,
    owner: Option<String>,
    tape: Tape,
    start: usize,
    width: usize,
    largest: Option<BigUint>,
}

#[derive(Clone)]
struct Assignment {
    arguments: Vec<Fr>,
    private: Vec<Fr>,
    public: Vec<Fr>,
    inactive: BTreeSet<String>,
}

impl Assignment {
    fn tape(&mut self, tape: Tape) -> &mut Vec<Fr> {
        match tape {
            Tape::Argument => &mut self.arguments,
            Tape::Private => &mut self.private,
            Tape::Public => &mut self.public,
        }
    }

    fn values(&self, slot: &Slot) -> &[Fr] {
        let tape = match slot.tape {
            Tape::Argument => &self.arguments,
            Tape::Private => &self.private,
            Tape::Public => &self.public,
        };
        &tape[slot.start..slot.start + slot.width]
    }

    fn get(&self, slot: &Slot) -> Fr {
        self.values(slot)[0]
    }

    fn with_values(&self, slot: &Slot, values: &[Fr]) -> Self {
        let mut changed = self.clone();
        changed.tape(slot.tape)[slot.start..slot.start + slot.width].copy_from_slice(values);
        changed
    }

    fn with(&self, slot: &Slot, value: Fr) -> Self {
        self.with_values(slot, &[value])
    }
}

struct Statement {
    fields: Vec<Fr>,
    commitment: Fr,
}

enum Outcome {
    CircuitRefuses,
    LedgerRefuses,
    LedgerUnsupported,
    Accepted(Statement, Box<QueryContext<Db>>),
}

struct Meter {
    circuit: IrSource,
    revealed: usize,
}

struct Subject<'a> {
    plan: &'a Plan,
    open: IrSource,
    meter: Meter,
    activity: Meter,
    unconstrained: Meter,
    slots: Vec<Slot>,
    unused: BTreeSet<String>,
    texts: Texts,
}

const OTHER_CALL: &str = "another call that the source accepts";
const NO_EFFECT: &str = "accepted by the source with the same public result";
const INACTIVE: &str = "skipped ledger read with no public effect";
const LEDGER: &str = "accepted by the circuit, refused by the ledger";
const UNJUDGED: &str = "accepted by the circuit, NOT JUDGED";
const DUPLICATE_UNJUDGED: &str = "duplicate rule not judged";
const START_UNJUDGED: &str = "refused starting state not judged";
const NO_READS: &str = "no statement that the ledger can read";
const ONE_VALUE: &str = "only one possible value, nothing to change";
const VALID_ONLY: &str = "tried only with valid values of its type";
const NO_WIRE: &str = "no wire of the circuit carries it";
const UNVARIED: &str = "no trial gave its wires another valid value";
const NO_SOURCE: &str = "no value of the source owns this wire";
const STATEMENT: &str = "public statement";

#[derive(Default, Serialize)]
pub(super) struct Tally {
    calls: usize,
    tried: usize,
    trials: usize,
    refused: usize,
    #[serde(rename = "notRefused")]
    left: BTreeMap<&'static str, BTreeMap<String, Kept>>,
    outcomes: BTreeMap<&'static str, usize>,
    untried: BTreeMap<&'static str, usize>,
    #[serde(skip)]
    faults: BTreeSet<String>,
    #[serde(skip)]
    seen: BTreeSet<Vec<u8>>,
}

#[derive(Default, Serialize)]
#[serde(rename_all = "camelCase")]
struct Kept {
    alone: usize,
    with_others: usize,
}

fn identity(kind: &str, fields: &[&[Fr]], stored: &impl Serialize) -> Result<Vec<u8>> {
    let numbers: Vec<Vec<_>> = fields
        .iter()
        .map(|tape| tape.iter().map(Fr::as_le_bytes).collect())
        .collect();
    Ok(serde_json::to_vec(&(kind, numbers, stored))?)
}

fn distinct(names: &[String]) -> Vec<String> {
    let mut found: Vec<String> = vec![];
    for name in names {
        if !found.contains(name) {
            found.push(name.clone());
        }
    }
    found
}

fn field(number: &BigUint) -> Result<Fr> {
    Fr::from_le_bytes(&number.to_bytes_le()).context("field value")
}

fn decimal(text: &str) -> Result<BigUint> {
    BigUint::parse_bytes(text.as_bytes(), 10).context("decimal value")
}

fn inverse(number: &BigUint) -> Result<Fr> {
    let modulus = decimal(MODULUS)?;
    field(&number.modpow(&(&modulus - 2u8), &modulus))
}

fn guard(instruction: &Instruction) -> Option<&Operand> {
    match instruction {
        Instruction::PrivateInput { guard, .. } | Instruction::PublicInput { guard, .. } => {
            guard.as_ref()
        }
        _ => None,
    }
}

fn as_proved(circuit: &CheckedCircuit) -> IrSource {
    let mut open = circuit.as_ir().clone();
    let mut steps = vec![];
    for (index, mut step) in circuit.instructions.iter().cloned().enumerate() {
        match &mut step {
            Instruction::PrivateInput { guard, .. } | Instruction::PublicInput { guard, .. } => {
                *guard = None;
            }
            Instruction::LessThan { bits, .. } => *bits = (*bits + *bits % 2).max(4),
            Instruction::Assert { cond } => {
                let zero = Identifier(format!("%noctium_zero_{index}"));
                let other = Identifier(format!("%noctium_other_{index}"));
                steps.push(Instruction::TestEq {
                    a: cond.clone(),
                    b: Operand::Immediate(0.into()),
                    output: zero.clone(),
                });
                steps.push(Instruction::Not {
                    a: Operand::Variable(zero),
                    output: other.clone(),
                });
                *cond = Operand::Variable(other);
            }
            _ => (),
        }
        steps.push(step);
    }
    open.instructions = Arc::new(steps);
    open
}

const UNCONSUMED: &str = "Transcripts not fully consumed";

pub(super) fn check_transcript_diagnostic() -> Result<()> {
    let circuit = IrSource {
        version: Default::default(),
        inputs: vec![],
        outputs: vec![],
        do_communications_commitment: false,
        instructions: Arc::new(vec![Instruction::Output { vals: vec![] }]),
        inner_vks: vec![],
    };
    let preimage = ProofPreimage {
        inputs: vec![],
        private_transcript: vec![],
        public_transcript_inputs: vec![Fr::from(0u64)],
        public_transcript_outputs: vec![],
        inner_proofs: vec![],
        binding_input: Fr::from(0u64),
        communications_commitment: None,
        key_location: transient_crypto::proofs::KeyLocation("check".into()),
    };
    ensure!(
        preimage
            .check(&circuit)
            .is_err_and(|error| error.to_string() == UNCONSUMED),
        "Replay cannot identify unused circuit inputs. Check the installed circuit checker version."
    );
    Ok(())
}

impl Meter {
    fn new(circuit: &IrSource, reveal: Option<Vec<Operand>>) -> Result<Self> {
        let mut circuit = circuit.clone();
        let steps = Arc::make_mut(&mut circuit.instructions);
        let Some(Instruction::Output { vals }) = steps.pop() else {
            bail!("circuit has no final output")
        };
        if reveal.is_some() {
            steps.retain(|step| {
                !matches!(
                    step,
                    Instruction::Assert { .. }
                        | Instruction::ConstrainEq { .. }
                        | Instruction::ConstrainBits { .. }
                        | Instruction::ConstrainToBoolean { .. }
                )
            });
        }
        let inputs = reveal.unwrap_or(vals);
        let revealed = inputs.len();
        steps.push(Instruction::Impact {
            guard: Operand::Immediate(1.into()),
            inputs,
        });
        steps.push(Instruction::Output { vals: vec![] });
        circuit.outputs.clear();
        circuit.do_communications_commitment = false;
        Ok(Self { circuit, revealed })
    }

    fn read(&self, mut preimage: ProofPreimage) -> Result<Option<(Vec<Fr>, Vec<Fr>)>> {
        let mut seed = std::mem::take(&mut preimage.public_transcript_inputs);
        seed.extend(vec![Fr::from(0u64); self.revealed]);
        for start in [seed, vec![]] {
            preimage.public_transcript_inputs = start;
            loop {
                let Err(error) = preimage.check(&self.circuit) else {
                    let mut fields = preimage.public_transcript_inputs.clone();
                    let revealed = fields.split_off(fields.len() - self.revealed);
                    return Ok(Some((fields, revealed)));
                };
                let text = error.to_string();
                if text == UNCONSUMED {
                    break;
                }
                let Some((index, value)) = computed_field(&text)? else {
                    return Ok(None);
                };
                let fields = &mut preimage.public_transcript_inputs;
                match fields.get_mut(index) {
                    Some(slot) => *slot = value,
                    None => fields.push(value),
                }
            }
        }
        bail!("the checker did not read the whole assignment")
    }
}

fn computed_field(text: &str) -> Result<Option<(usize, Fr)>> {
    let Some(rest) = text.strip_prefix("Public transcript input mismatch for input ") else {
        return Ok(None);
    };
    let (index, rest) = rest.split_once(';').context("checker message")?;
    let (_, value) = rest
        .rsplit_once("computed: Some(")
        .context("checker message")?;
    let value = value.strip_suffix(')').context("checker message")?;
    let bytes = if value == "-" {
        vec![]
    } else {
        hex::decode(value)?
    };
    let value = Fr::from_le_bytes(&bytes).context("checker message")?;
    Ok(Some((index.parse()?, value)))
}

fn owns(source: &str, slot: &str) -> bool {
    let index = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
    let part = |prefix: &str| {
        slot.strip_prefix(prefix)
            .and_then(|rest| rest.strip_prefix(source))
            .and_then(|rest| rest.strip_prefix('_'))
    };
    slot == source
        || part("").is_some_and(|rest| rest.strip_prefix("byte_").is_some_and(index))
        || part("_noctium_bytes_").is_some_and(index)
        || part("_noctium_bytes32_").is_some_and(|rest| matches!(rest, "high" | "low31"))
}

fn slots(plan: &Plan, circuit: &CheckedCircuit) -> Result<Vec<Slot>> {
    let mut slots = vec![];
    let mut ends = [0; 3];
    let (shared, own): (Vec<_>, Vec<_>) = plan
        .circuit
        .inputs
        .iter()
        .cloned()
        .partition(|input| plan.call_inputs.contains(&input.name));
    let mut add = |identifier: &str, tape: Tape, ty: &IrType| -> Result<()> {
        let name = identifier.strip_prefix("%input_").unwrap_or(identifier);
        let width = ty.encoded_len();
        let inputs = if tape == Tape::Argument {
            &shared
        } else {
            &own
        };
        let owner = wires::owner(inputs, name, tape)?;
        let read = plan.reads.iter().find(|read| owns(&read.name, name));
        let source = owner
            .map(|input| &input.name)
            .or(read.map(|read| &read.name));
        slots.push(Slot {
            name: source.map_or(name, |source| source).into(),
            owner: owner.map(|input| input.name.clone()),
            tape,
            start: ends[tape as usize],
            width,
            largest: None,
        });
        ends[tape as usize] += width;
        Ok(())
    };
    for input in serde_json::to_value(circuit)?["inputs"]
        .as_array()
        .context("circuit inputs")?
    {
        let ty: IrType = serde_json::from_value(input["type"].clone())?;
        add(
            input["name"].as_str().context("input name")?,
            Tape::Argument,
            &ty,
        )?;
    }
    for instruction in circuit.instructions.iter() {
        match instruction {
            Instruction::PrivateInput { val_t, output, .. } => {
                add(&output.0, Tape::Private, val_t)?
            }
            Instruction::PublicInput { val_t, output, .. } => add(&output.0, Tape::Public, val_t)?,
            _ => (),
        }
    }
    let reads = plan.reads.iter().map(|read| (&read.name, &read.ty));
    let inputs = plan
        .circuit
        .inputs
        .iter()
        .map(|input| (&input.name, &input.ty));
    for (name, ty) in inputs.chain(reads) {
        set_largest(&mut slots, name, ty)?;
    }
    Ok(slots)
}

fn set_largest(slots: &mut [Slot], name: &str, ty: &str) -> Result<()> {
    let Ok(ty) = ScalarType::parse(ty) else {
        return Ok(());
    };
    let mut parts: Vec<_> = slots
        .iter_mut()
        .filter(|slot| slot.width == 1 && slot.owner.as_deref().unwrap_or(&slot.name) == name)
        .collect();
    if parts.is_empty() {
        return Ok(());
    }
    let largest = match &ty {
        ScalarType::Bool => vec![Some(1u8.into())],
        ScalarType::UInt(maximum) => vec![Some(maximum.clone())],
        _ => match ty.bytes_length() {
            Some(length) => wires::byte_widths(name, length, parts.len())?
                .into_iter()
                .map(|bytes| Some((BigUint::from(1u8) << (8 * bytes)) - 1u8))
                .collect(),
            None => vec![None; parts.len()],
        },
    };
    ensure!(largest.len() == parts.len(), "'{name}' has too many wires");
    for (slot, largest) in parts.iter_mut().zip(largest) {
        slot.largest = largest;
    }
    Ok(())
}

impl<'a> Subject<'a> {
    fn new(plan: &'a Plan, circuit: &CheckedCircuit, texts: Texts) -> Result<Self> {
        let open = as_proved(circuit);
        let guards: Vec<_> = circuit
            .instructions
            .iter()
            .filter_map(guard)
            .cloned()
            .collect();
        Ok(Self {
            plan,
            meter: Meter::new(&open, None)?,
            activity: Meter::new(circuit, Some(guards.clone()))?,
            unconstrained: Meter::new(&open, Some(guards))?,
            slots: slots(plan, circuit)?,
            unused: wires::unused_reads(&serde_json::to_value(&*circuit.instructions)?),
            open,
            texts,
        })
    }

    fn assignment(&self, circuit: &CheckedCircuit, execution: &Execution) -> Result<Assignment> {
        let given = &execution.preimage;
        let (_, active) = self
            .activity
            .read(given.clone())?
            .context("unsupported assignment")?;
        let full = Assignment {
            arguments: given.inputs.clone(),
            private: vec![],
            public: vec![],
            inactive: BTreeSet::new(),
        };
        let mut private = given.private_transcript.iter().copied();
        let mut public = given.public_transcript_outputs.iter().copied();
        self.fill(circuit, full, &active, |slot, _| {
            let given = match slot.tape {
                Tape::Private => private.next(),
                Tape::Argument | Tape::Public => public.next(),
            };
            given.context("short assignment")
        })
    }

    fn fill(
        &self,
        circuit: &CheckedCircuit,
        mut full: Assignment,
        active: &[Fr],
        mut value: impl FnMut(&Slot, usize) -> Result<Fr>,
    ) -> Result<Assignment> {
        let mut active = active.iter();
        full.private.clear();
        full.public.clear();
        full.inactive.clear();
        let inputs = circuit.instructions.iter().filter(|step| {
            matches!(
                step,
                Instruction::PrivateInput { .. } | Instruction::PublicInput { .. }
            )
        });
        let slots = self.slots.iter().filter(|slot| slot.tape != Tape::Argument);
        for (step, slot) in inputs.zip(slots) {
            let skipped = guard(step).is_some() && active.next() == Some(&0.into());
            if skipped {
                full.inactive.insert(slot.name.clone());
            }
            for index in slot.start..slot.start + slot.width {
                let value = if skipped {
                    0.into()
                } else {
                    value(slot, index)?
                };
                full.tape(slot.tape).push(value);
            }
        }
        Ok(full)
    }

    fn owned(&self, name: &str) -> impl Iterator<Item = &Slot> {
        self.slots
            .iter()
            .filter(move |slot| slot.owner.as_deref() == Some(name))
    }

    fn may_balance(&self, slot: &Slot, other: &Slot) -> bool {
        if other.owner == slot.owner {
            return other.start.abs_diff(slot.start) == 1;
        }
        let parts = self.slots.iter().filter(|part| part.owner == other.owner);
        parts.count() <= 4
    }

    fn preimage(&self, assignment: &Assignment, honest: &ProofPreimage) -> ProofPreimage {
        let mut preimage = honest.clone();
        preimage.inputs = assignment.arguments.clone();
        preimage.private_transcript = assignment.private.clone();
        preimage.public_transcript_outputs = assignment.public.clone();
        preimage
    }

    fn with_ledger_reads(
        &self,
        circuit: &CheckedCircuit,
        assignment: &Assignment,
        honest: &ProofPreimage,
        before: &QueryContext<Db>,
    ) -> Result<Option<Assignment>> {
        let mut current = assignment.clone();
        for _ in 0..=self.slots.len() {
            let preimage = self.preimage(&current, honest);
            let Some((fields, active)) = self.unconstrained.read(preimage)? else {
                return Ok(None);
            };
            let Some(reads) = statement::reads(&fields, &self.texts, before) else {
                return Ok(None);
            };
            let mut reads = reads.into_iter();
            let old = current.clone();
            current = self.fill(circuit, current, &active, |slot, index| {
                Ok(match slot.tape {
                    Tape::Private => old.private[index],
                    Tape::Argument | Tape::Public => reads.next().unwrap_or(old.public[index]),
                })
            })?;
            if current.public == old.public && current.private == old.private {
                return Ok(Some(current));
            }
        }
        Ok(None)
    }

    fn attempt(
        &self,
        assignment: &Assignment,
        honest: &ProofPreimage,
        before: &QueryContext<Db>,
    ) -> Result<Outcome> {
        let mut preimage = self.preimage(assignment, honest);
        let Some((fields, returned)) = self.meter.read(preimage.clone())? else {
            return Ok(Outcome::CircuitRefuses);
        };
        let (_, randomness) = honest.communications_commitment.context("commitment")?;
        let communicated = [assignment.arguments.clone(), returned].concat();
        let commitment = transient_commit(&communicated[..], randomness);
        preimage.public_transcript_inputs = fields.clone();
        preimage.communications_commitment = Some((commitment, randomness));
        preimage
            .check(&self.open)
            .map_err(|_| anyhow::anyhow!("the checker refuses its own statement"))?;
        Ok(match statement::run(&fields, &self.texts, before) {
            Verdict::Refused => Outcome::LedgerRefuses,
            Verdict::Unsupported => Outcome::LedgerUnsupported,
            Verdict::Accepted(after) => Outcome::Accepted(Statement { fields, commitment }, after),
        })
    }
}

struct Trial<'a> {
    subject: &'a Subject<'a>,
    circuit: &'a CheckedCircuit,
    honest: Execution,
    assignment: Assignment,
    call: &'a Call,
    before: QueryContext<Db>,
    tally: &'a mut Tally,
    fresh: bool,
    varied: BTreeSet<usize>,
}

impl Trial<'_> {
    fn attempt(&mut self, assignment: &Assignment) -> Result<Outcome> {
        self.attempt_from(assignment, &self.before.clone(), &self.call.before)
    }

    fn attempt_from(
        &mut self,
        assignment: &Assignment,
        before: &QueryContext<Db>,
        stored: &Fields,
    ) -> Result<Outcome> {
        let outcome = self
            .subject
            .attempt(assignment, &self.honest.preimage, before)?;
        let tapes: [&[Fr]; 3] = [
            &assignment.arguments,
            &assignment.private,
            &assignment.public,
        ];
        let refused = matches!(outcome, Outcome::CircuitRefuses);
        self.count(identity("assignment", &tapes, stored)?, refused);
        Ok(outcome)
    }

    fn count(&mut self, change: Vec<u8>, refused: bool) {
        self.tally.trials += 1;
        self.fresh = self.tally.seen.insert(change);
        if self.fresh {
            self.tally.tried += 1;
            self.tally.refused += usize::from(refused);
        }
    }

    fn keep(&mut self, reason: &'static str, names: &[String]) {
        if !self.fresh {
            return;
        }
        *self.tally.outcomes.entry(reason).or_default() += 1;
        self.name(reason, names);
    }

    fn name(&mut self, reason: &'static str, names: &[String]) {
        let names = distinct(names);
        let group = names.len() > 1;
        let left = self.tally.left.entry(reason).or_default();
        for name in names {
            let kept = left.entry(name).or_default();
            if group {
                kept.with_others += 1;
            } else {
                kept.alone += 1;
            }
        }
    }

    fn untried(
        &mut self,
        reason: &'static str,
        names: &[String],
        change: &impl Serialize,
    ) -> Result<()> {
        self.fresh = self.tally.seen.insert(identity(reason, &[], change)?);
        if self.fresh {
            *self.tally.untried.entry(reason).or_default() += 1;
            self.name(reason, names);
        }
        Ok(())
    }

    fn fault(&mut self, names: &[String], reason: &str) {
        let names = distinct(names).join(" and ");
        self.tally
            .faults
            .insert(format!("changed {names}: {reason}"));
    }

    fn unchanged(&self, statement: &Statement) -> bool {
        statement.fields == self.honest.preimage.public_transcript_inputs
            && Some(statement.commitment)
                == self
                    .honest
                    .preimage
                    .communications_commitment
                    .map(|(value, _)| value)
    }

    fn outside_source(&mut self, name: &[String], assignment: &Assignment) -> Result<bool> {
        match self.attempt(assignment)? {
            Outcome::CircuitRefuses => return Ok(false),
            Outcome::LedgerRefuses => self.keep(LEDGER, name),
            Outcome::LedgerUnsupported => self.keep(UNJUDGED, name),
            Outcome::Accepted(..) => {
                self.fault(name, "accepted with a value outside its source type");
            }
        }
        Ok(true)
    }

    fn statement(&mut self) -> Result<()> {
        let honest = self.honest.preimage.clone();
        let mut altered = vec![];
        for index in 0..honest.public_transcript_inputs.len() {
            let mut changed = honest.clone();
            let value = changed.public_transcript_inputs[index];
            changed.public_transcript_inputs[index] = value + 1.into();
            altered.push(changed);
        }
        let mut changed = honest;
        let (commitment, randomness) = changed.communications_commitment.context("commitment")?;
        changed.communications_commitment = Some((commitment + 1.into(), randomness));
        altered.push(changed);
        for changed in altered {
            let (commitment, _) = changed.communications_commitment.context("commitment")?;
            let original = &self.assignment;
            let fields: [&[Fr]; 4] = [
                &original.arguments,
                &original.private,
                &changed.public_transcript_inputs,
                &[commitment],
            ];
            let change = identity(STATEMENT, &fields, &self.call.before)?;
            let reason = changed
                .check(self.circuit.as_ir())
                .err()
                .map(|e| e.to_string());
            self.count(change, reason.is_some());
            let names = [STATEMENT.into()];
            match reason.as_deref() {
                None => self.fault(&names, "accepted with the same private assignment"),
                Some("Communications commitment mismatch") => (),
                Some(text) if computed_field(text)?.is_some() => (),
                Some(_) => bail!("a changed statement was refused for another reason"),
            }
        }
        Ok(())
    }

    fn wires(&mut self) -> Result<()> {
        let subject = self.subject;
        for input in &subject.plan.circuit.inputs {
            let name = std::slice::from_ref(&input.name);
            let ty = ScalarType::parse(&input.ty)?;
            let value = self.call.inputs.get(&input.name).context("input")?;
            let expected = input_fields(subject.plan, &input.name, value)?.len();
            let wires: Vec<_> = subject.owned(&input.name).collect();
            let chunked =
                ty.bytes_length().is_some() && wires.iter().all(|slot| slot.tape == Tape::Argument);
            let found: usize = wires.iter().map(|slot| slot.width).sum();
            if found != expected {
                self.fault(name, NO_WIRE);
            } else if wires::has_one_value(&ty) {
                self.untried(ONE_VALUE, name, &input.name)?;
            } else if !self.varied(&input.name, chunked) {
                self.fault(name, UNVARIED);
            } else if ty != ScalarType::Native && wires.iter().any(|slot| slot.largest.is_none()) {
                self.untried(VALID_ONLY, name, &input.name)?;
            }
        }
        for slot in &subject.slots {
            if slot.owner.is_none() && slot.tape != Tape::Public {
                self.fault(std::slice::from_ref(&slot.name), NO_SOURCE);
            }
        }
        Ok(())
    }

    fn varied(&self, name: &str, every: bool) -> bool {
        let slots = self.subject.slots.iter().enumerate();
        let mut wires = slots.filter(|(_, slot)| slot.owner.as_deref() == Some(name));
        if every {
            wires.all(|(index, _)| self.varied.contains(&index))
        } else {
            wires.any(|(index, _)| self.varied.contains(&index))
        }
    }

    fn reads(&mut self) -> Result<()> {
        let subject = self.subject;
        let reads = subject.slots.iter().filter(|slot| slot.owner.is_none());
        for slot in reads.filter(|slot| slot.tape == Tape::Public) {
            if slot.width != 1 {
                self.untried("NOT CHANGED", std::slice::from_ref(&slot.name), &slot.name)?;
                continue;
            }
            let honest = self.assignment.get(slot);
            let mut values = vec![honest + 1.into(), honest - 1.into(), 0.into(), 1.into()];
            if let Some(largest) = &slot.largest {
                values.push(field(&(largest + 1u8))?);
            }
            let mut tried = vec![honest];
            for value in values {
                if tried.contains(&value) {
                    continue;
                }
                tried.push(value);
                let changed = self.assignment.with(slot, value);
                self.read(std::slice::from_ref(&slot.name), &changed)?;
            }
        }
        Ok(())
    }

    fn flags_with_values(&mut self) -> Result<()> {
        let subject = self.subject;
        let reads = || {
            let slots = subject.slots.iter();
            slots.filter(|slot| slot.owner.is_none() && slot.tape == Tape::Public)
        };
        let names: BTreeSet<_> = reads().map(|slot| &slot.name).collect();
        for flag in reads().filter(|slot| slot.width == 1 && slot.largest == Some(1u8.into())) {
            let opposite = Fr::from(1u64) - self.assignment.get(flag);
            for name in names.iter().filter(|name| **name != &flag.name) {
                let mut changed = self.assignment.with(flag, opposite);
                let parts: Vec<_> = reads().filter(|slot| &slot.name == *name).collect();
                if parts.iter().any(|slot| slot.width != 1) {
                    continue;
                }
                for slot in &parts {
                    changed = changed.with(slot, opposite);
                }
                if parts
                    .iter()
                    .any(|slot| self.assignment.get(slot) != opposite)
                {
                    self.read(&[flag.name.clone(), (*name).clone()], &changed)?;
                }
            }
        }
        Ok(())
    }

    fn read(&mut self, names: &[String], changed: &Assignment) -> Result<()> {
        match self.attempt(changed)? {
            Outcome::CircuitRefuses => (),
            Outcome::LedgerRefuses => self.keep(LEDGER, names),
            Outcome::LedgerUnsupported => self.keep(UNJUDGED, names),
            Outcome::Accepted(statement, _)
                if names
                    .iter()
                    .all(|name| self.assignment.inactive.contains(name))
                    && self.unchanged(&statement) =>
            {
                self.keep(INACTIVE, names);
            }
            Outcome::Accepted(statement, _)
                if names.iter().all(|name| self.subject.unused.contains(name))
                    && self.unchanged(&statement) =>
            {
                self.keep(NO_EFFECT, names);
            }
            Outcome::Accepted(..) => {
                self.fault(names, "accepted with a value that the ledger does not hold");
            }
        }
        Ok(())
    }

    fn ranges(&mut self) -> Result<()> {
        let subject = self.subject;
        let owned = || {
            let slots = subject.slots.iter();
            slots.filter(|slot| slot.owner.is_some() && slot.width == 1)
        };
        for slot in owned() {
            let Some(largest) = &slot.largest else {
                continue;
            };
            let honest = self.assignment.get(slot);
            let step = field(&(largest + 1u8))?;
            let carry_below = inverse(&(largest + 1u8))?;
            let values = [
                step,
                honest + step,
                Fr::from(0u64) - 1.into(),
                honest + carry_below,
            ];
            for value in values {
                let changed = self.assignment.with(slot, value);
                if self.outside_source(std::slice::from_ref(&slot.name), &changed)? {
                    continue;
                }
                for other in owned().filter(|other| subject.may_balance(slot, other)) {
                    let rest = self.assignment.get(other);
                    let mut balances = vec![rest + value - honest, rest - value + honest];
                    if other.owner == slot.owner {
                        balances.push(rest - 1.into());
                    }
                    for balance in balances {
                        let name = [slot.name.clone(), other.name.clone()];
                        self.outside_source(&name, &changed.with(other, balance))?;
                    }
                }
            }
        }
        Ok(())
    }

    fn ranges_after(&mut self, change: &[String], assignment: &Assignment) -> Result<()> {
        for slot in &self.subject.slots {
            let (Some(largest), Some(_)) = (&slot.largest, &slot.owner) else {
                continue;
            };
            let changed = assignment.with(slot, field(&(largest + 1u8))?);
            let name = [std::slice::from_ref(&slot.name), change].concat();
            self.outside_source(&name, &changed)?;
        }
        Ok(())
    }

    fn with_inputs(&self, change: &Change, names: &[String]) -> Result<Option<Assignment>> {
        let mut assignment = self.assignment.clone();
        for name in names {
            let value = change.inputs.get(name).context("missing changed input")?;
            let values = input_fields(self.subject.plan, name, value)?;
            let slots: Vec<_> = self.subject.owned(name).collect();
            if slots.is_empty() {
                return Ok(None);
            }
            let mut rest = values.as_slice();
            for slot in &slots {
                ensure!(rest.len() >= slot.width, "changed input width");
                let (own, after) = rest.split_at(slot.width);
                assignment = assignment.with_values(slot, own);
                rest = after;
            }
            ensure!(rest.is_empty(), "changed input width");
            ensure!(
                slots
                    .iter()
                    .any(|slot| assignment.values(slot) != self.assignment.values(slot)),
                "the change of '{name}' does not change its wires"
            );
        }
        Ok(Some(assignment))
    }

    fn encodes_the_source_call(&self) -> Result<()> {
        for (name, value) in &self.call.inputs {
            let slots: Vec<_> = self.subject.owned(name).collect();
            let given: Vec<_> = slots
                .iter()
                .flat_map(|slot| self.assignment.values(slot))
                .copied()
                .collect();
            ensure!(
                slots.is_empty() || given == input_fields(self.subject.plan, name, value)?,
                "the wires of '{name}' do not hold its value"
            );
        }
        Ok(())
    }

    fn change(&mut self, change: &Change) -> Result<()> {
        let plan = self.subject.plan;
        let inputs = change.inputs_changed(self.call);
        let name = change.describe(self.call);
        ensure!(!name.is_empty(), "change without a changed value");
        let state = replay_state(plan, &change.before)?;
        let Some(assignment) = self.with_inputs(change, &inputs)? else {
            return Ok(());
        };
        let mut source = None;
        if change.refused == Some(false) {
            source = self.call.execution(plan, &change.inputs, &state).ok();
            let call = change.source_call(self.call);
            if let Err(error) = replay(&call, plan, self.circuit) {
                self.fault(&name, &format!("differs from the source call in {error}"));
                return Ok(());
            }
        }
        let before = self.call.context(state);
        if change.state.is_none() {
            let outcome = self.attempt_from(&assignment, &before, &change.before)?;
            for (index, slot) in self.subject.slots.iter().enumerate() {
                if self.assignment.values(slot) != assignment.values(slot) {
                    self.varied.insert(index);
                }
            }
            self.judge(&name, change, outcome, source.as_ref());
        }
        let adapted = self.subject.with_ledger_reads(
            self.circuit,
            &assignment,
            &self.honest.preimage,
            &before,
        )?;
        let Some(adapted) = adapted else {
            let tried = (&change.inputs, &change.before);
            return if change.refusal_start {
                self.untried(START_UNJUDGED, &name, &tried)
            } else if change.duplicate {
                self.untried(DUPLICATE_UNJUDGED, &name, &tried)
            } else {
                self.untried(NO_READS, &name, &tried)
            };
        };
        let outcome = self.attempt_from(&adapted, &before, &change.before)?;
        let accepted = matches!(outcome, Outcome::Accepted(..));
        self.judge(&name, change, outcome, source.as_ref());
        if accepted && change.state.is_none() {
            self.ranges_after(&name, &adapted)?;
        }
        Ok(())
    }

    fn judge(
        &mut self,
        name: &[String],
        change: &Change,
        outcome: Outcome,
        source: Option<&Execution>,
    ) {
        let (statement, after) = match outcome {
            Outcome::CircuitRefuses => return,
            Outcome::LedgerRefuses | Outcome::LedgerUnsupported if change.refusal_start => {
                return self.keep(START_UNJUDGED, name);
            }
            Outcome::LedgerRefuses | Outcome::LedgerUnsupported if change.duplicate => {
                return self.keep(DUPLICATE_UNJUDGED, name);
            }
            Outcome::LedgerRefuses => return self.keep(LEDGER, name),
            Outcome::LedgerUnsupported => return self.keep(UNJUDGED, name),
            Outcome::Accepted(statement, after) => (statement, after),
        };
        match (change.refused, source) {
            (Some(true), _) => self.fault(name, "accepted, but the source refuses it"),
            (Some(false), Some(source)) => {
                let commitment = source.preimage.communications_commitment;
                let same = statement.fields == source.preimage.public_transcript_inputs
                    && after.state.get_ref() == source.after.state.get_ref()
                    && after.effects == source.after.effects
                    && commitment.map(|(value, _)| value) == Some(statement.commitment);
                if !same {
                    self.fault(
                        name,
                        "accepted with a public result that the source does not give",
                    );
                } else if self.unchanged(&statement) {
                    self.keep(NO_EFFECT, name);
                } else {
                    self.keep(OTHER_CALL, name);
                }
            }
            _ => self.keep(UNJUDGED, name),
        }
    }
}

pub(super) fn check(
    call: &Call,
    changes: &[Change],
    plan: &Plan,
    circuit: &CheckedCircuit,
    tally: &mut Tally,
) -> Result<()> {
    let mut values = vec![&call.inputs, &call.before, &call.after, &call.outputs];
    for change in changes {
        values.extend([
            &change.inputs,
            &change.before,
            &change.after,
            &change.outputs,
        ]);
    }
    let texts = Texts::of(values.into_iter().flat_map(Fields::values));
    let subject = Subject::new(plan, circuit, texts)?;
    let state = replay_state(plan, &call.before)?;
    let honest = call.execution(plan, &call.inputs, &state)?;
    let assignment = subject.assignment(circuit, &honest)?;
    let mut trial = Trial {
        subject: &subject,
        circuit,
        assignment,
        honest,
        call,
        before: call.context(state),
        tally,
        fresh: true,
        varied: BTreeSet::new(),
    };
    let original = trial.assignment.clone();
    let outcome = subject.attempt(&original, &trial.honest.preimage, &trial.before)?;
    let Outcome::Accepted(statement, after) = outcome else {
        bail!("the source call does not pass the changed-value check")
    };
    ensure!(
        trial.unchanged(&statement) && after.state.get_ref() == trial.honest.after.state.get_ref(),
        "the changed-value check does not reproduce the source call"
    );
    trial.encodes_the_source_call()?;
    trial.tally.calls += 1;
    trial.statement()?;
    trial.reads()?;
    trial.flags_with_values()?;
    trial.ranges()?;
    for change in changes {
        trial.change(change)?;
    }
    trial.wires()?;
    Ok(())
}

pub(super) fn report<'a>(
    operations: impl Iterator<Item = &'a String>,
    tallies: &BTreeMap<String, Tally>,
) -> Result<()> {
    println!("Changed values, as a dishonest prover could send them:");
    let mut faults = 0;
    for name in operations {
        let Some(tally) = tallies.get(name) else {
            println!("  {name}: NOT CHECKED, no accepted call in the tests");
            continue;
        };
        println!(
            "  {name}: {} different changes to {} accepted calls, {} refused by the circuit ({} trials)",
            tally.tried, tally.calls, tally.refused, tally.trials
        );
        for (reason, values) in &tally.left {
            let values: Vec<_> = values
                .iter()
                .map(|(value, kept)| match kept.with_others {
                    0 => format!("{value} ({})", kept.alone),
                    others => format!("{value} ({}, with others {others})", kept.alone),
                })
                .collect();
            println!("    {reason}: {}", values.join(", "));
        }
        for fault in &tally.faults {
            println!("    FAIL {fault}");
        }
        faults += tally.faults.len();
    }
    println!("  This is a sample. It does not prove that a circuit is fully constrained.");
    ensure!(faults == 0, "{faults} replay faults");
    Ok(())
}
