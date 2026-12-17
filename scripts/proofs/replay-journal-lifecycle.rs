#[path = "../../runtime/src/lifecycle.rs"]
mod lifecycle;

use lifecycle::{Effect, Event, Lifecycle, Phase};
use std::collections::HashSet;
use std::io::{self, Read};

const HASH_LEN: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CommandKind {
    Success,
    Failure,
    Cancel,
    Bind,
    Persist,
    Submit,
    Uncertain,
    Accept,
    Partial,
    Reject,
    Commit,
    Conflict,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RevisionOverride {
    Same,
    Other,
    Bad,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Command {
    kind: CommandKind,
    other_transaction: bool,
    other_attempt: bool,
    other_base: bool,
    revision: Option<RevisionOverride>,
}

impl Command {
    fn parse(token: &str) -> Result<Self, String> {
        let mut parts = token.split('+');
        let name = parts.next().unwrap_or_default();
        let kind = match name {
            "success" => CommandKind::Success,
            "failure" => CommandKind::Failure,
            "cancel" => CommandKind::Cancel,
            "bind" => CommandKind::Bind,
            "persist" => CommandKind::Persist,
            "submit" => CommandKind::Submit,
            "uncertain" => CommandKind::Uncertain,
            "accept" => CommandKind::Accept,
            "partial" => CommandKind::Partial,
            "reject" => CommandKind::Reject,
            "commit" => CommandKind::Commit,
            "conflict" => CommandKind::Conflict,
            _ => return Err(format!("unknown lifecycle command {name:?}")),
        };

        let suffix = parts.next();
        if parts.next().is_some() {
            return Err(format!("unsupported combined suffixes in {token:?}"));
        }
        let mut command = Self {
            kind,
            other_transaction: false,
            other_attempt: false,
            other_base: false,
            revision: None,
        };
        if let Some(suffix) = suffix {
            match suffix {
                "tx" if matches!(
                    kind,
                    CommandKind::Bind
                        | CommandKind::Persist
                        | CommandKind::Submit
                        | CommandKind::Uncertain
                        | CommandKind::Accept
                        | CommandKind::Partial
                        | CommandKind::Reject
                        | CommandKind::Commit
                        | CommandKind::Conflict
                ) =>
                {
                    command.other_transaction = true
                }
                "attempt"
                    if matches!(
                        kind,
                        CommandKind::Persist
                            | CommandKind::Submit
                            | CommandKind::Uncertain
                            | CommandKind::Accept
                            | CommandKind::Partial
                            | CommandKind::Reject
                            | CommandKind::Commit
                            | CommandKind::Conflict
                    ) =>
                {
                    command.other_attempt = true
                }
                "base" if matches!(kind, CommandKind::Commit | CommandKind::Conflict) => {
                    command.other_base = true
                }
                "same" if matches!(kind, CommandKind::Commit | CommandKind::Conflict) => {
                    command.set_revision(RevisionOverride::Same)?
                }
                "other" if matches!(kind, CommandKind::Commit | CommandKind::Conflict) => {
                    command.set_revision(RevisionOverride::Other)?
                }
                "bad" if matches!(kind, CommandKind::Commit | CommandKind::Conflict) => {
                    command.set_revision(RevisionOverride::Bad)?
                }
                _ => return Err(format!("unknown lifecycle suffix {suffix:?}")),
            }
        }
        Ok(command)
    }

    fn set_revision(&mut self, revision: RevisionOverride) -> Result<(), String> {
        if self.revision.replace(revision).is_some() {
            return Err("choose at most one revision suffix".to_owned());
        }
        Ok(())
    }

    fn transaction_id(self) -> String {
        repeated_hash(if self.other_transaction { 'd' } else { 'b' })
    }

    fn attempt_id(self) -> String {
        repeated_hash(if self.other_attempt { 'e' } else { 'a' })
    }

    fn base_revision(self) -> String {
        if self.other_base { "r2" } else { "r0" }.to_owned()
    }

    fn revision(self) -> String {
        match self.revision {
            None => "r1".to_owned(),
            Some(RevisionOverride::Same) => "r0".to_owned(),
            Some(RevisionOverride::Other) => "r2".to_owned(),
            Some(RevisionOverride::Bad) => "bad value".to_owned(),
        }
    }

    fn event(self) -> Event {
        let transaction_id = self.transaction_id();
        let attempt_id = self.attempt_id();
        match self.kind {
            CommandKind::Success => Event::ExecutionSucceeded,
            CommandKind::Failure => Event::ExecutionFailed,
            CommandKind::Cancel => Event::Cancel,
            CommandKind::Bind => Event::Bind { transaction_id },
            CommandKind::Persist => Event::Persisted {
                transaction_id,
                attempt_id,
            },
            CommandKind::Submit => Event::Submitted {
                transaction_id,
                attempt_id,
            },
            CommandKind::Uncertain => Event::Uncertain {
                transaction_id,
                attempt_id,
            },
            CommandKind::Accept => Event::Accepted {
                transaction_id,
                attempt_id,
            },
            CommandKind::Partial => Event::PartiallyAccepted {
                transaction_id,
                attempt_id,
            },
            CommandKind::Reject => Event::Rejected {
                transaction_id,
                attempt_id,
            },
            CommandKind::Commit => Event::CasCommitted {
                transaction_id,
                attempt_id,
                base_revision: self.base_revision(),
                revision: self.revision(),
            },
            CommandKind::Conflict => Event::CasConflict {
                transaction_id,
                attempt_id,
                base_revision: self.base_revision(),
                revision: self.revision(),
            },
        }
    }

    fn commit_revision(self) -> Option<String> {
        (self.kind == CommandKind::Commit).then(|| self.revision())
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Snapshot {
    phase: Phase,
    attempt_id: String,
    base_revision: String,
    transaction_id: Option<String>,
    persisted: bool,
    accepted_host_evidence: bool,
    committed_revision: Option<String>,
    invariant: bool,
}

impl Snapshot {
    fn of(model: &Lifecycle) -> Self {
        Self {
            phase: model.phase(),
            attempt_id: model.attempt_id().to_owned(),
            base_revision: model.base_revision().to_owned(),
            transaction_id: model.transaction_id().map(str::to_owned),
            persisted: model.persisted(),
            accepted_host_evidence: model.accepted_host_evidence(),
            committed_revision: model.committed_revision().map(str::to_owned),
            invariant: model.invariant(),
        }
    }
}

struct Trace {
    prefix: Vec<Command>,
    probe: Command,
    effect: String,
    phase: String,
    bound: bool,
    persisted: bool,
    accepted: bool,
}

impl Trace {
    fn parse(line: &str) -> Result<Self, String> {
        let fields: Vec<_> = line.split_whitespace().collect();
        if fields.len() != 7 {
            return Err(format!("expected 7 fields, got {}", fields.len()));
        }
        let prefix = if fields[0] == "-" {
            Vec::new()
        } else {
            if fields[0].is_empty() {
                return Err("prefix must be '-' or a nonempty command list".to_owned());
            }
            fields[0]
                .split(',')
                .map(|token| {
                    if token.is_empty() {
                        Err("prefix contains an empty command".to_owned())
                    } else {
                        Command::parse(token)
                    }
                })
                .collect::<Result<Vec<_>, _>>()?
        };
        let probe = Command::parse(fields[1])?;
        let effect = fields[2].to_owned();
        if !matches!(
            effect.as_str(),
            "None" | "DropJournal" | "RequestCas" | "Invalid"
        ) {
            return Err(format!("unknown expected effect {effect:?}"));
        }
        let phase = fields[3].to_owned();
        let bound = parse_bool(fields[4], "bound")?;
        let persisted = parse_bool(fields[5], "persisted")?;
        let accepted = parse_bool(fields[6], "accepted")?;
        Ok(Self {
            prefix,
            probe,
            effect,
            phase,
            bound,
            persisted,
            accepted,
        })
    }
}

fn parse_bool(value: &str, name: &str) -> Result<bool, String> {
    match value {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => Err(format!(
            "{name} must be lowercase true or false, got {value:?}"
        )),
    }
}

fn repeated_hash(character: char) -> String {
    std::iter::repeat(character).take(HASH_LEN).collect()
}

fn effect_name(result: &Result<Effect, lifecycle::Error>) -> &'static str {
    match result {
        Ok(Effect::None) => "None",
        Ok(Effect::DropJournal) => "DropJournal",
        Ok(Effect::RequestCas) => "RequestCas",
        Err(_) => "Invalid",
    }
}

fn apply_step(
    model: &mut Lifecycle,
    command: Command,
    line_number: usize,
) -> Result<&'static str, String> {
    if !model.invariant() {
        return Err(format!(
            "line {line_number}: invariant failed before step {command:?}"
        ));
    }
    let before = Snapshot::of(model);
    let result = model.apply(command.event());
    let effect = effect_name(&result);
    if effect == "Invalid" && Snapshot::of(model) != before {
        return Err(format!(
            "line {line_number}: invalid step {command:?} mutated lifecycle state"
        ));
    }
    if !model.invariant() {
        return Err(format!(
            "line {line_number}: invariant failed after step {command:?}"
        ));
    }
    if result.is_ok() {
        if command.kind == CommandKind::Bind {
            let expected_transaction = command.transaction_id();
            if model.transaction_id() != Some(expected_transaction.as_str()) {
                return Err(format!(
                    "line {line_number}: successful bind recorded {:?}, expected {:?}",
                    model.transaction_id(),
                    expected_transaction
                ));
            }
        }
        if let Some(revision) = command.commit_revision() {
            if model.committed_revision() != Some(revision.as_str()) {
                return Err(format!(
                    "line {line_number}: successful commit recorded {:?}, expected {:?}",
                    model.committed_revision(),
                    revision
                ));
            }
        }
    }
    Ok(effect)
}

fn check_trace(trace: Trace, line_number: usize) -> Result<(), String> {
    let mut model = Lifecycle::new(repeated_hash('a'), "r0".to_owned())
        .map_err(|error| format!("line {line_number}: lifecycle initialization failed: {error}"))?;
    if !model.invariant() {
        return Err(format!("line {line_number}: initial invariant failed"));
    }

    for command in trace.prefix {
        let effect = apply_step(&mut model, command, line_number)?;
        if effect == "Invalid" {
            return Err(format!(
                "line {line_number}: prefix command {command:?} was rejected"
            ));
        }
    }

    let effect = apply_step(&mut model, trace.probe, line_number)?;
    let phase = format!("{:?}", model.phase());
    let bound = model.transaction_id().is_some();
    let persisted = model.persisted();
    let accepted = model.accepted_host_evidence();
    if effect != trace.effect
        || phase != trace.phase
        || bound != trace.bound
        || persisted != trace.persisted
        || accepted != trace.accepted
    {
        return Err(format!(
            "line {line_number}: expected {} {} {} {} {}, got {} {} {} {} {}",
            trace.effect,
            trace.phase,
            trace.bound,
            trace.persisted,
            trace.accepted,
            effect,
            phase,
            bound,
            persisted,
            accepted
        ));
    }
    Ok(())
}

fn run() -> Result<usize, String> {
    let mut input = String::new();
    io::stdin()
        .read_to_string(&mut input)
        .map_err(|error| format!("read lifecycle cases: {error}"))?;
    if input.trim().is_empty() {
        return Err("lifecycle case input is empty".to_owned());
    }

    let mut seen = HashSet::new();
    let mut count = 0;
    for (index, line) in input.lines().enumerate() {
        let line_number = index + 1;
        if line.trim().is_empty() {
            return Err(format!("line {line_number}: blank input line"));
        }
        let trace = Trace::parse(line).map_err(|error| format!("line {line_number}: {error}"))?;
        let prefix = line
            .split_whitespace()
            .next()
            .unwrap_or_default()
            .to_owned();
        let probe = line
            .split_whitespace()
            .nth(1)
            .unwrap_or_default()
            .to_owned();
        if !seen.insert((prefix, probe)) {
            return Err(format!("line {line_number}: duplicate prefix/probe case"));
        }
        check_trace(trace, line_number)?;
        count += 1;
    }
    if count == 0 {
        return Err("lifecycle case input contains no cases".to_owned());
    }
    Ok(count)
}

fn main() {
    match run() {
        Ok(count) => println!("ok {count}"),
        Err(error) => {
            eprintln!("{error}");
            std::process::exit(1);
        }
    }
}
