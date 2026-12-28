use super::*;
use noctium_runtime::{
    Db, Execution, MODULUS, ScalarType,
    zkir::{Identifier, Instruction, IrSource, ir::Operand, ir_types::IrType},
};
use num_bigint::BigUint;
use onchain_runtime::context::QueryContext;
use std::sync::Arc;
use transient_crypto::{curve::Fr, hash::transient_commit, proofs::ProofPreimage};

#[path = "statement.rs"]
mod statement;
use statement::Verdict;

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Change {
    names: Vec<String>,
    state: Option<String>,
    inputs: Fields,
    before: Fields,
    after: Fields,
    outputs: Fields,
    refused: Option<bool>,
}

impl Change {
    fn source_call(&self, operation: &str) -> Call {
        Call {
            operation: operation.into(),
            inputs: self.inputs.clone(),
            constructor: None,
            wallet: Fields::new(),
            wallet_after: Fields::new(),
            before: self.before.clone(),
            after: self.after.clone(),
            outputs: self.outputs.clone(),
            refused: false,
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

    fn get(&self, slot: &Slot) -> Fr {
        match slot.tape {
            Tape::Argument => self.arguments[slot.start],
            Tape::Private => self.private[slot.start],
            Tape::Public => self.public[slot.start],
        }
    }

    fn with(&self, slot: &Slot, value: Fr) -> Self {
        let mut changed = self.clone();
        changed.tape(slot.tape)[slot.start] = value;
        changed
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
}

const OTHER_CALL: &str = "another call that the source accepts";
const NO_EFFECT: &str = "accepted by the source with the same public result";
const INACTIVE: &str = "skipped ledger read with no public effect";
const LEDGER: &str = "accepted by the circuit, refused by the ledger";
const UNJUDGED: &str = "accepted by the circuit, NOT JUDGED";
const UNUSED: &str = "not part of the circuit";
const NO_READS: &str = "no statement that the ledger can read";
const STATEMENT: &str = "public statement";

#[derive(Default, Serialize)]
pub(super) struct Tally {
    calls: usize,
    tried: usize,
    refused: usize,
    #[serde(skip)]
    left: BTreeMap<&'static str, BTreeMap<String, [usize; 2]>>,
    #[serde(skip)]
    faults: BTreeSet<String>,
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
                if text == "Transcripts not fully consumed" {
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
    let mut add = |identifier: &str, tape: Tape, ty: &IrType| {
        let name = identifier.strip_prefix("%input_").unwrap_or(identifier);
        let width = ty.encoded_len();
        let owner = plan
            .circuit
            .inputs
            .iter()
            .find(|input| owns(&input.name, name));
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
        );
    }
    for instruction in circuit.instructions.iter() {
        match instruction {
            Instruction::PrivateInput { val_t, output, .. } => add(&output.0, Tape::Private, val_t),
            Instruction::PublicInput { val_t, output, .. } => add(&output.0, Tape::Public, val_t),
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
    let count = parts.len();
    for (index, slot) in parts.iter_mut().enumerate() {
        slot.largest = match &ty {
            ScalarType::Bool => Some(1u8.into()),
            ScalarType::UInt(maximum) => Some(maximum.clone()),
            _ => match ty.bytes_length() {
                Some(length) if count == length => Some(255u8.into()),
                Some(length) => {
                    let bytes = if index == 0 {
                        length - 31 * (count - 1)
                    } else {
                        31
                    };
                    Some((BigUint::from(1u8) << (8 * bytes)) - 1u8)
                }
                None => None,
            },
        };
    }
    Ok(())
}

fn encode(value: &Json, count: usize) -> Result<Vec<Fr>> {
    if let Some(flag) = value.as_bool() {
        return Ok(vec![Fr::from(u64::from(flag))]);
    }
    if let Some(text) = value.as_str() {
        return Ok(vec![field(&decimal(text)?)?]);
    }
    let bytes: Vec<u8> = serde_json::from_value(value["values"].clone())?;
    let width = if count == bytes.len() { 1 } else { 31 };
    let mut chunks = vec![];
    for chunk in bytes.chunks(width) {
        chunks.push(field(&BigUint::from_bytes_le(chunk))?);
    }
    if width == 31 {
        chunks.reverse();
    }
    Ok(chunks)
}

impl<'a> Subject<'a> {
    fn new(plan: &'a Plan, circuit: &CheckedCircuit) -> Result<Self> {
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
            open,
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
            let Some(reads) = statement::reads(&fields, before) else {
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
        Ok(match statement::run(&fields, before) {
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
}

impl Trial<'_> {
    fn attempt(&mut self, assignment: &Assignment) -> Result<Outcome> {
        self.attempt_from(assignment, &self.before.clone())
    }

    fn attempt_from(
        &mut self,
        assignment: &Assignment,
        before: &QueryContext<Db>,
    ) -> Result<Outcome> {
        let outcome = self
            .subject
            .attempt(assignment, &self.honest.preimage, before)?;
        self.tally.tried += 1;
        if matches!(outcome, Outcome::CircuitRefuses) {
            self.tally.refused += 1;
        }
        Ok(outcome)
    }

    fn keep(&mut self, reason: &'static str, names: &[String]) {
        let left = self.tally.left.entry(reason).or_default();
        for name in names {
            left.entry(name.clone()).or_default()[usize::from(names.len() > 1)] += 1;
        }
    }

    fn fault(&mut self, names: &[String], reason: &str) {
        let names = names.join(" and ");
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
            self.tally.tried += 1;
            let reason = changed
                .check(self.circuit.as_ir())
                .err()
                .map(|e| e.to_string());
            let names = [STATEMENT.into()];
            match reason.as_deref() {
                None => self.fault(&names, "accepted with the same private assignment"),
                Some("Communications commitment mismatch") => self.tally.refused += 1,
                Some(text) if computed_field(text)?.is_some() => self.tally.refused += 1,
                Some(_) => bail!("a changed statement was refused for another reason"),
            }
        }
        Ok(())
    }

    fn reads(&mut self) -> Result<()> {
        let subject = self.subject;
        for slot in subject.slots.iter().filter(|slot| slot.owner.is_none()) {
            if slot.tape != Tape::Public || slot.width != 1 {
                self.keep("NOT CHANGED", std::slice::from_ref(&slot.name));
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
                self.read(slot, &changed)?;
            }
        }
        Ok(())
    }

    fn read(&mut self, slot: &Slot, changed: &Assignment) -> Result<()> {
        match self.attempt(changed)? {
            Outcome::CircuitRefuses => (),
            Outcome::LedgerRefuses => self.keep(LEDGER, std::slice::from_ref(&slot.name)),
            Outcome::LedgerUnsupported => self.keep(UNJUDGED, std::slice::from_ref(&slot.name)),
            Outcome::Accepted(statement, _)
                if self.assignment.inactive.contains(&slot.name) && self.unchanged(&statement) =>
            {
                self.keep(INACTIVE, std::slice::from_ref(&slot.name));
            }
            Outcome::Accepted(..) => {
                self.fault(
                    std::slice::from_ref(&slot.name),
                    "accepted with a value that the ledger does not hold",
                );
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

    fn with_inputs(&mut self, change: &Change) -> Result<Assignment> {
        let mut assignment = self.assignment.clone();
        for name in &change.names {
            let slots: Vec<_> = self
                .subject
                .slots
                .iter()
                .filter(|slot| slot.owner.as_ref() == Some(name))
                .collect();
            if slots.is_empty() {
                self.keep(UNUSED, std::slice::from_ref(name));
                continue;
            }
            let values = encode(&change.inputs[name], slots.len())?;
            ensure!(values.len() == slots.len(), "changed input width");
            for (slot, value) in slots.into_iter().zip(values) {
                ensure!(slot.width == 1, "changed input width");
                assignment = assignment.with(slot, value);
            }
        }
        Ok(assignment)
    }

    fn change(&mut self, change: &Change) -> Result<()> {
        let plan = self.subject.plan;
        let state = change.state.iter().map(|field| format!("starting {field}"));
        let name: Vec<_> = state.chain(change.names.iter().cloned()).collect();
        let state = replay_state(plan, &change.before)?;
        let assignment = self.with_inputs(change)?;
        let source = prepare(
            plan,
            &change.inputs,
            &state,
            offline_parameters(),
            Default::default(),
        )
        .ok();
        if change.refused == Some(false) {
            let call = change.source_call(&self.call.operation);
            if let Err(error) = replay(&call, plan, self.circuit) {
                self.fault(&name, &format!("differs from the source call in {error}"));
                return Ok(());
            }
        }
        let before = QueryContext::new(state, Default::default());
        if change.state.is_none() {
            let outcome = self.attempt_from(&assignment, &before)?;
            self.judge(&name, change, outcome, source.as_ref());
        }
        let adapted = self.subject.with_ledger_reads(
            self.circuit,
            &assignment,
            &self.honest.preimage,
            &before,
        )?;
        let Some(adapted) = adapted else {
            self.keep(NO_READS, &name);
            return Ok(());
        };
        let outcome = self.attempt_from(&adapted, &before)?;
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
    let subject = Subject::new(plan, circuit)?;
    let state = replay_state(plan, &call.before)?;
    let honest = prepare(
        plan,
        &call.inputs,
        &state,
        offline_parameters(),
        Default::default(),
    )?;
    let assignment = subject.assignment(circuit, &honest)?;
    let mut trial = Trial {
        subject: &subject,
        circuit,
        assignment,
        honest,
        call,
        before: QueryContext::new(state, Default::default()),
        tally,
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
    trial.tally.calls += 1;
    trial.statement()?;
    trial.reads()?;
    trial.ranges()?;
    for change in changes {
        trial.change(change)?;
    }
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
            "  {name}: {} changes to {} accepted calls, {} refused by the circuit",
            tally.tried, tally.calls, tally.refused
        );
        for (reason, values) in &tally.left {
            let values: Vec<_> = values
                .iter()
                .map(|(value, [alone, others])| match others {
                    0 => format!("{value} ({alone})"),
                    _ => format!("{value} ({alone}, with others {others})"),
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
    ensure!(faults == 0, "{faults} changed values passed a circuit");
    Ok(())
}
