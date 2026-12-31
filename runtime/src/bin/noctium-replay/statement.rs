use base_crypto::fab::{
    AlignedValue, Alignment, AlignmentAtom, AlignmentSegment, Value as FabValue, ValueAtom,
};
use noctium_runtime::{Db, Program};
use onchain_runtime::{
    context::QueryContext,
    ops::{Key, Op},
    result_mode::{GatherEvent, ResultModeGather, ResultModeVerify},
    state::StateValue,
};
use serde_json::Value as Json;
use std::collections::BTreeMap;
use storage::arena::Sp;
use transient_crypto::{
    curve::Fr,
    fab::{AlignedValueExt, AlignmentExt},
    merkle_tree::MerkleTree,
    repr::FieldRepr,
};

pub(super) enum Unread {
    Malformed,
    Unsupported,
}

pub(super) enum Verdict {
    Accepted(Box<QueryContext<Db>>),
    Refused,
    Unsupported,
}

type Read<T> = Result<T, Unread>;

#[derive(Default)]
pub(super) struct Texts(BTreeMap<Vec<u8>, ValueAtom>);

impl Texts {
    /// Returns every text in the values, and the empty text, by the field element that stands for it.
    pub(super) fn of<'a>(values: impl Iterator<Item = &'a Json>) -> Self {
        let mut texts = Self::default();
        texts.insert("");
        for value in values {
            texts.collect(value);
        }
        texts
    }

    fn collect(&mut self, value: &Json) {
        match value {
            Json::Object(fields) => {
                let text = fields.get("value").and_then(Json::as_str);
                match text.filter(|_| fields.get("kind") == Some(&"opaqueString".into())) {
                    Some(text) => self.insert(text),
                    None => fields.values().for_each(|field| self.collect(field)),
                }
            }
            Json::Array(items) => items.iter().for_each(|item| self.collect(item)),
            Json::Null | Json::Bool(_) | Json::Number(_) | Json::String(_) => (),
        }
    }

    fn insert(&mut self, text: &str) {
        let atom = ValueAtom(text.as_bytes().to_vec());
        let stored = AlignedValue {
            value: FabValue(vec![atom.clone()]),
            alignment: Alignment::singleton(AlignmentAtom::Compress),
        };
        let mut fields = Vec::new();
        stored.value_only_field_repr(&mut fields);
        for field in fields {
            self.0.insert(field.as_le_bytes(), atom.clone());
        }
    }

    fn get(&self, field: Fr) -> Read<ValueAtom> {
        let atom = self.0.get(&field.as_le_bytes());
        atom.cloned().ok_or(Unread::Unsupported)
    }
}

struct Fields<'a>(&'a [Fr], &'a Texts);

impl Fields<'_> {
    fn next(&mut self) -> Read<Fr> {
        let (first, rest) = self.0.split_first().ok_or(Unread::Malformed)?;
        self.0 = rest;
        Ok(*first)
    }

    fn number(&mut self) -> Read<u32> {
        self.next()?.try_into().map_err(|_| Unread::Malformed)
    }

    fn aligned(&mut self) -> Read<AlignedValue> {
        let segments = self.number()? as usize;
        if segments > self.0.len() {
            return Err(Unread::Malformed);
        }
        let mut alignment = Vec::new();
        for _ in 0..segments {
            let tag = self.next()?;
            alignment.push(AlignmentSegment::Atom(if tag == (-2).into() {
                AlignmentAtom::Field
            } else if tag == (-1).into() {
                AlignmentAtom::Compress
            } else if tag == (-3).into() {
                return Err(Unread::Unsupported);
            } else {
                AlignmentAtom::Bytes {
                    length: tag.try_into().map_err(|_| Unread::Malformed)?,
                }
            }));
        }
        let alignment = Alignment(alignment);
        let width = alignment.field_len();
        if width > self.0.len() {
            return Err(Unread::Malformed);
        }
        let mut atoms = Vec::new();
        for segment in &alignment.0 {
            if *segment == AlignmentSegment::Atom(AlignmentAtom::Compress) {
                atoms.push(self.1.get(self.next()?)?);
                continue;
            }
            let part = Alignment(vec![segment.clone()]);
            let (value, rest) = self.0.split_at(part.field_len());
            self.0 = rest;
            let parsed = part.parse_field_repr(value).ok_or(Unread::Malformed)?;
            atoms.extend(parsed.value.0.into_iter().map(ValueAtom::normalize));
        }
        Ok(AlignedValue {
            value: FabValue(atoms),
            alignment,
        })
    }

    fn state(&mut self) -> Read<StateValue<Db>> {
        let tag = self.number()?;
        match (tag & 15, tag >> 4) {
            (0, 0) => Ok(StateValue::Null),
            (1, 0) => Ok(StateValue::Cell(Sp::new(self.aligned()?))),
            (2, 0) => Ok(StateValue::Map(storage::storage::HashMap::new())),
            (2, 1) => {
                let key = self.aligned()?;
                if self.number()? != 0 {
                    return Err(Unread::Unsupported);
                }
                Ok(StateValue::Map(
                    [(key, StateValue::Null)].into_iter().collect(),
                ))
            }
            (4, height @ 2..=32) => Ok(StateValue::BoundedMerkleTree(MerkleTree::blank(
                height as u8,
            ))),
            (3, length) if length <= 16 => {
                let mut items = Vec::new();
                for _ in 0..length {
                    items.push(self.state()?);
                }
                Ok(StateValue::Array(items.into()))
            }
            (2 | 4, _) => Err(Unread::Unsupported),
            _ => Err(Unread::Malformed),
        }
    }

    fn op(&mut self) -> Read<Op<ResultModeVerify, Db>> {
        let code: u8 = self.next()?.try_into().map_err(|_| Unread::Malformed)?;
        let low = code & 15;
        Ok(match code {
            0x01 => Op::Lt,
            0x02 => Op::Eq,
            0x03 => Op::Type,
            0x04 => Op::Size,
            0x05 => Op::New,
            0x06 => Op::And,
            0x07 => Op::Or,
            0x08 => Op::Neg,
            0x09 => Op::Log,
            0x0a => Op::Root,
            0x0b => Op::Pop,
            0x0c | 0x0d => Op::Popeq {
                cached: code == 0x0d,
                result: self.aligned()?,
            },
            0x0e => Op::Addi {
                immediate: self.number()?,
            },
            0x0f => Op::Subi {
                immediate: self.number()?,
            },
            0x10 | 0x11 => Op::Push {
                storage: code == 0x11,
                value: self
                    .state()?
                    .try_into_checked()
                    .map_err(|_| Unread::Malformed)?,
            },
            0x12 => Op::Branch {
                skip: self.number()?,
            },
            0x13 => Op::Jmp {
                skip: self.number()?,
            },
            0x14 => Op::Add,
            0x15 => Op::Sub,
            0x16 | 0x17 => Op::Concat {
                cached: code == 0x17,
                n: self.number()?,
            },
            0x18 => Op::Member,
            0x19 | 0x1a => Op::Rem {
                cached: code == 0x1a,
            },
            0x30..=0x3f => Op::Dup { n: low },
            0x40..=0x4f => Op::Swap { n: low },
            0x50..=0x8f => {
                let mut path = Vec::new();
                for _ in 0..=low {
                    path.push(self.key()?);
                }
                Op::Idx {
                    cached: matches!(code >> 4, 6 | 8),
                    push_path: code >= 0x70,
                    path: path.into_iter().collect(),
                }
            }
            0x90..=0xaf => Op::Ins {
                cached: code >= 0xa0,
                n: low,
            },
            0xff => Op::Ckpt,
            _ => return Err(Unread::Unsupported),
        })
    }

    fn key(&mut self) -> Read<Key> {
        if self.0.first() == Some(&(-1).into()) {
            self.next()?;
            return Ok(Key::Stack);
        }
        let value = self.aligned()?;
        Ok(Key::Value(value.try_into().map_err(|_| Unread::Malformed)?))
    }
}

pub(super) fn program(statement: &[Fr], texts: &Texts) -> Read<Program> {
    let mut fields = Fields(statement, texts);
    let mut program = Program::new();
    while !fields.0.is_empty() {
        program.push(fields.op()?);
    }
    let mut written = Vec::new();
    for op in &program {
        op.field_repr(&mut written);
    }
    if written == statement {
        Ok(program)
    } else {
        Err(Unread::Malformed)
    }
}

pub(super) fn run(statement: &[Fr], texts: &Texts, before: &QueryContext<Db>) -> Verdict {
    let program = match program(statement, texts) {
        Ok(program) => program,
        Err(Unread::Malformed) => return Verdict::Refused,
        Err(Unread::Unsupported) => return Verdict::Unsupported,
    };
    let cost = &crate::offline_parameters().cost_model.runtime_cost_model;
    match before.query(&program, None, cost) {
        Ok(result) => Verdict::Accepted(Box::new(result.context)),
        Err(_) => Verdict::Refused,
    }
}

pub(super) fn reads(statement: &[Fr], texts: &Texts, before: &QueryContext<Db>) -> Option<Vec<Fr>> {
    let program = program(statement, texts).ok()?;
    let mut length = program.len();
    let cost = &crate::offline_parameters().cost_model.runtime_cost_model;
    loop {
        let gather: Vec<_> = program[..length]
            .iter()
            .cloned()
            .map(|op| op.translate::<ResultModeGather, _>(|_| ()))
            .collect();
        if let Ok(result) = before.query(&gather, None, cost) {
            let mut fields = vec![];
            for event in result.events {
                if let GatherEvent::Read(value) = event {
                    value.value_only_field_repr(&mut fields);
                }
            }
            return Some(fields);
        }
        length = program[..length - 1]
            .iter()
            .rposition(|op| matches!(op, Op::Popeq { .. }))?
            + 1;
    }
}

#[cfg(test)]
#[path = "statement_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "statement_changes_tests.rs"]
mod changes;

#[cfg(test)]
#[path = "state_layout_limits_tests.rs"]
mod state_layout_limits;
