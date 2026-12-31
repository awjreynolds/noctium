use super::*;
use base_crypto::fab::{Value, ValueAtom};
use base_crypto::{hash::HashOutput, time::Timestamp};
use coin_structure::{
    coin::{
        Commitment, Info, Nonce, Nullifier, PublicAddress, PublicKey, ShieldedTokenType, TokenType,
        UnshieldedTokenType, UserAddress,
    },
    contract::ContractAddress,
    transfer::{Recipient, SenderEvidence},
};
use onchain_runtime::{
    context::{ClaimedContractCallsValue, ClaimedUnshieldedSpendsKey, Effects},
    ops::LogEventType,
    state::ChargedState,
    vm_value::VmValue,
};
use serde::Deserialize;
use std::collections::HashSet;

type Instruction = Op<ResultModeVerify, Db>;

#[derive(Deserialize)]
struct Verdicts {
    instruction: Option<String>,
    complete: Vec<usize>,
    projected: Vec<usize>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Constants {
    event_version: u64,
    events: Vec<(u64, u64)>,
    effects: Vec<usize>,
    context: Vec<usize>,
    cells: Vec<String>,
    digests: Vec<String>,
}

#[derive(Deserialize)]
struct Fixture {
    meaning: Constants,
    ledger: Vec<Vec<String>>,
    refused: Vec<Vec<String>>,
    verdicts: Vec<Verdicts>,
}

fn numbers(groups: &[Vec<String>]) -> Vec<Vec<Fr>> {
    groups
        .iter()
        .map(|group| {
            group
                .iter()
                .map(|word| super::super::field(&super::super::decimal(word).unwrap()).unwrap())
                .collect()
        })
        .collect()
}

fn fixture() -> Fixture {
    serde_json::from_str(include_str!(
        "../../../tests/fixtures/ledger-instruction-changes.json"
    ))
    .unwrap()
}

fn atoms(alignments: &[AlignmentAtom]) -> AlignedValue {
    let filled = |atom: &AlignmentAtom| match atom {
        AlignmentAtom::Bytes { length } => ValueAtom(vec![7; *length as usize]),
        AlignmentAtom::Field | AlignmentAtom::Compress => ValueAtom(vec![9]),
    };
    AlignedValue {
        value: Value(alignments.iter().map(filled).collect()),
        alignment: Alignment(
            alignments
                .iter()
                .copied()
                .map(AlignmentSegment::Atom)
                .collect(),
        ),
    }
}

fn cells() -> Vec<AlignedValue> {
    use AlignmentAtom::{Compress, Field};
    let bytes = |length| AlignmentAtom::Bytes { length };
    vec![
        atoms(&[]),
        atoms(&[bytes(0)]),
        atoms(&[bytes(31)]),
        atoms(&[bytes(63)]),
        atoms(&[Compress]),
        atoms(&[bytes(32), Field, Compress, bytes(1)]),
    ]
}

fn states() -> Vec<StateValue<Db>> {
    let empty = || StateValue::Map(storage::storage::HashMap::new());
    let entry = |key| StateValue::Map([(key, StateValue::Null)].into_iter().collect());
    let tree = |height| StateValue::BoundedMerkleTree(MerkleTree::blank(height));
    let array = |items: Vec<StateValue<Db>>| StateValue::Array(items.into());
    let cell = |value| StateValue::Cell(Sp::new(value));
    let mut states: Vec<_> = cells().into_iter().map(cell).collect();
    states.extend(cells().into_iter().map(entry));
    states.extend([StateValue::Null, empty(), tree(2), tree(32)]);
    states.extend([array(vec![]), array(vec![StateValue::Null; 16])]);
    let inner = array(vec![empty(), entry(1u8.into()), array(vec![tree(3)])]);
    states.push(array(vec![cell(2u8.into()), inner, StateValue::Null]));
    states
}

fn joined(items: impl IntoIterator<Item = String>) -> String {
    items.into_iter().collect::<Vec<_>>().join(",")
}

fn cell_text(cell: &AlignedValue) -> String {
    let tag = |segment: &AlignmentSegment| match segment {
        AlignmentSegment::Atom(AlignmentAtom::Bytes { length }) => length.to_string(),
        AlignmentSegment::Atom(AlignmentAtom::Field) => "field".into(),
        AlignmentSegment::Atom(AlignmentAtom::Compress) => "compress".into(),
        AlignmentSegment::Option(_) => panic!("no group has an optional segment"),
    };
    let mut words = vec![];
    cell.value_only_field_repr(&mut words);
    let words = words.into_iter().map(noctium_runtime::field_decimal);
    format!(
        "({}|{})",
        joined(cell.alignment.0.iter().map(tag)),
        joined(words)
    )
}

fn state_text(state: &StateValue<Db>) -> String {
    match state {
        StateValue::Null => "null".into(),
        StateValue::Cell(value) => format!("cell{}", cell_text(value)),
        StateValue::Map(map) => {
            let keys = map.iter().map(|entry| cell_text(&entry.0));
            format!("map{}", joined(keys))
        }
        StateValue::BoundedMerkleTree(tree) => format!("tree {}", tree.height()),
        StateValue::Array(items) => {
            format!("[{}]", joined(items.iter().map(|item| state_text(&item))))
        }
        _ => panic!("no group has another state"),
    }
}

fn key_text(key: &Key) -> String {
    match key {
        Key::Stack => "stack".into(),
        Key::Value(value) => cell_text(&value.clone().into()),
    }
}

fn text(op: &Instruction) -> String {
    match op {
        Op::Lt => "lt".into(),
        Op::Eq => "eq".into(),
        Op::Type => "type".into(),
        Op::Size => "size".into(),
        Op::New => "new".into(),
        Op::And => "and".into(),
        Op::Or => "or".into(),
        Op::Neg => "neg".into(),
        Op::Log => "log".into(),
        Op::Root => "root".into(),
        Op::Pop => "pop".into(),
        Op::Popeq { cached, result } => format!("popeq {cached} {}", cell_text(result)),
        Op::Addi { immediate } => format!("addi {immediate}"),
        Op::Subi { immediate } => format!("subi {immediate}"),
        Op::Push { storage, value } => {
            format!("push {storage} {}", state_text(&value.clone().into()))
        }
        Op::Branch { skip } => format!("branch {skip}"),
        Op::Jmp { skip } => format!("jmp {skip}"),
        Op::Add => "add".into(),
        Op::Sub => "sub".into(),
        Op::Concat { cached, n } => format!("concat {cached} {n}"),
        Op::Member => "member".into(),
        Op::Rem { cached } => format!("rem {cached}"),
        Op::Dup { n } => format!("dup {n}"),
        Op::Swap { n } => format!("swap {n}"),
        Op::Idx {
            cached,
            push_path,
            path,
        } => {
            let path = path.iter().map(|key| key_text(&key));
            format!("idx {cached} {push_path} {}", joined(path))
        }
        Op::Ins { cached, n } => format!("ins {cached} {n}"),
        Op::Ckpt => "checkpoint".into(),
        _ => panic!("no group has another instruction"),
    }
}

fn plain() -> Vec<Instruction> {
    let mut ops = vec![
        Op::Lt,
        Op::Eq,
        Op::Type,
        Op::Size,
        Op::New,
        Op::And,
        Op::Or,
        Op::Neg,
        Op::Log,
        Op::Root,
        Op::Pop,
        Op::Add,
        Op::Sub,
        Op::Member,
        Op::Ckpt,
        Op::Dup { n: 15 },
        Op::Swap { n: 15 },
    ];
    for n in [0, u32::MAX] {
        ops.extend([
            Op::Addi { immediate: n },
            Op::Subi { immediate: n },
            Op::Branch { skip: n },
            Op::Jmp { skip: n },
            Op::Concat { cached: false, n },
            Op::Concat { cached: true, n },
        ]);
    }
    for cached in [false, true] {
        ops.extend([Op::Rem { cached }, Op::Ins { cached, n: 15 }]);
    }
    ops
}

fn instructions() -> Vec<Instruction> {
    let mut ops = plain();
    let value = |cell: AlignedValue| Key::Value(cell.try_into().unwrap());
    for cached in [false, true] {
        for result in cells() {
            ops.push(Op::Popeq { cached, result });
        }
        for state in states() {
            ops.push(Op::Push {
                storage: cached,
                value: state.try_into_checked().unwrap(),
            });
        }
        for push_path in [false, true] {
            let [_, blank, .., projected, record] = &cells()[..] else {
                panic!("the cells changed");
            };
            let path = [
                value(record.clone()),
                Key::Stack,
                value(blank.clone()),
                value(projected.clone()),
            ];
            for path in [vec![Key::Stack], vec![value(1u8.into())], path.to_vec()] {
                ops.push(Op::Idx {
                    cached,
                    push_path,
                    path: path.into_iter().collect(),
                });
            }
        }
    }
    ops
}

#[test]
fn the_lean_groups_come_from_the_ledger_encoder() {
    let written: Vec<_> = instructions().iter().map(FieldRepr::field_vec).collect();
    let listed = numbers(&fixture().ledger);
    if written != listed {
        let decimal = |word: &Fr| noctium_runtime::field_decimal(*word);
        let groups: Vec<Vec<_>> = written
            .iter()
            .map(|group| group.iter().map(decimal).collect())
            .collect();
        panic!("ledger groups: {}", serde_json::to_string(&groups).unwrap());
    }
}

#[test]
fn lean_reads_each_group_as_the_instruction_of_the_ledger() {
    let fixture = fixture();
    let written = instructions()
        .iter()
        .map(|op| (op.field_vec(), text(op)))
        .collect::<Vec<_>>();
    let groups = groups(&fixture);
    assert_eq!(groups.len(), fixture.verdicts.len());
    for (words, listed) in groups.iter().zip(&fixture.verdicts) {
        let ledger = written.iter().find(|(group, _)| group == words);
        let expected = match ledger {
            Some((_, text)) => Some(text.clone()),
            None => program(words, &Texts::default()).ok().map(|ops| {
                assert_eq!(ops.len(), 1);
                text(&ops[0])
            }),
        };
        assert_eq!(listed.instruction, expected, "{words:?}");
    }
}

fn groups(fixture: &Fixture) -> Vec<Vec<Fr>> {
    let encoder: Vec<Vec<String>> = serde_json::from_str(include_str!(
        "../../../tests/fixtures/impact-vm-groups.json"
    ))
    .unwrap();
    let mut seen = HashSet::new();
    let groups: Vec<_> = [&encoder, &fixture.ledger, &fixture.refused]
        .into_iter()
        .flatten()
        .filter(|group| seen.insert(*group))
        .cloned()
        .collect();
    numbers(&groups)
}

fn changes(words: &[Fr]) -> Vec<Vec<Fr>> {
    let large =
        |bytes: usize| super::super::field(&(num_bigint::BigUint::from(1u8) << (8 * bytes)));
    let edge = large(31).unwrap();
    let mut fixed: Vec<Fr> = [0u64, 1, 2, 3, 4, 5, 16, 17, 18, 19, 20, 32, 255, 256]
        .map(Fr::from)
        .to_vec();
    fixed.extend([Fr::from(u32::MAX), Fr::from(1u64 << 32)]);
    fixed.extend([edge - 1.into(), edge]);
    fixed.extend([-3, -2, -1].map(Fr::from));
    let set = |index: usize, word: Fr| {
        let mut changed = words.to_vec();
        changed[index] = word;
        changed
    };
    let mut changed = vec![words.to_vec()];
    for (index, word) in words.iter().enumerate() {
        let near = [1, -1, 16, -16].map(|step| *word + Fr::from(step));
        changed.extend(near.iter().chain(&fixed).map(|word| set(index, *word)));
    }
    for index in 0..words.len() {
        changed.push([&words[..index], &words[index + 1..]].concat());
    }
    for index in 0..=words.len() {
        for word in [0, 1, -2, -1] {
            changed.push([&words[..index], &[word.into()], &words[index..]].concat());
        }
    }
    changed.extend((0..words.len()).map(|length| words[..length].to_vec()));
    changed.extend((0..=256u64).map(|code| set(0, code.into())));
    changed
}

fn is_instruction(words: &[Fr]) -> bool {
    program(words, &Texts::default()).is_ok_and(|ops| ops.len() == 1)
}

struct Marks<'a> {
    words: &'a [Fr],
    at: usize,
    projections: Vec<usize>,
}

impl Marks<'_> {
    fn number(&mut self) -> Option<u32> {
        let word = *self.words.get(self.at)?;
        self.at += 1;
        word.try_into().ok()
    }

    fn cell(&mut self) -> Option<()> {
        let mut width = 0;
        for _ in 0..self.number()? {
            let tag = *self.words.get(self.at)?;
            if tag == (-1).into() {
                self.projections.push(self.at);
            }
            if tag == (-1).into() || tag == (-2).into() {
                self.at += 1;
                width += 1;
            } else {
                width += self.number()?.div_ceil(31) as usize;
            }
        }
        self.at += width;
        Some(())
    }

    fn state(&mut self) -> Option<()> {
        let tag = self.number()?;
        match (tag & 15, tag >> 4) {
            (1, 0) => self.cell(),
            (2, 1) => {
                self.cell()?;
                self.number().map(|_| ())
            }
            (3, length) => (0..length).try_for_each(|_| self.state()),
            _ => Some(()),
        }
    }

    fn instruction(&mut self) -> Option<()> {
        let code = self.number()?;
        match code {
            0x0c | 0x0d => self.cell(),
            0x10 | 0x11 => self.state(),
            0x50..=0x8f => (0..=code & 15).try_for_each(|_| {
                if self.words.get(self.at) == Some(&(-1).into()) {
                    self.at += 1;
                    Some(())
                } else {
                    self.cell()
                }
            }),
            _ => Some(()),
        }
    }
}

fn is_projected_instruction(words: &[Fr]) -> bool {
    let mut marks = Marks {
        words,
        at: 0,
        projections: vec![],
    };
    if marks.instruction().is_none() || marks.projections.is_empty() {
        return false;
    }
    let mut fields = words.to_vec();
    for index in marks.projections {
        fields[index] = (-2).into();
    }
    matches!(program(words, &Texts::default()), Err(Unread::Unsupported)) && is_instruction(&fields)
}

#[test]
fn a_projection_must_be_present_and_the_last_word() {
    let words: Vec<Fr> = [12, 1, -1, 9].map(Fr::from).to_vec();
    assert!(is_projected_instruction(&words));
    assert!(!is_projected_instruction(&words[..3]));
    assert!(!is_projected_instruction(
        &[&words[..], &[0.into()]].concat()
    ));
}

#[test]
fn every_change_gets_the_verdict_of_the_lean_decoder() {
    let fixture = fixture();
    let groups = groups(&fixture);
    assert_eq!(groups.len(), fixture.verdicts.len());
    for (group, listed) in groups.iter().zip(&fixture.verdicts) {
        let changes = changes(group);
        assert!(
            listed
                .complete
                .iter()
                .chain(&listed.projected)
                .all(|index| *index < changes.len())
        );
        for (index, words) in changes.iter().enumerate() {
            assert_eq!(
                is_instruction(words),
                listed.complete.contains(&index),
                "{words:?}"
            );
            assert_eq!(
                is_projected_instruction(words),
                listed.projected.contains(&index),
                "{words:?}"
            );
        }
    }
}

fn entries(value: VmValue<Db>) -> Vec<StateValue<Db>> {
    let StateValue::Array(ref entries) = value.value else {
        panic!("the ledger changed the layout");
    };
    entries.iter_deref().cloned().collect()
}

fn changed_slots(empty: VmValue<Db>, filled: VmValue<Db>) -> Vec<usize> {
    let (empty, filled) = (entries(empty), entries(filled));
    assert_eq!(empty.len(), filled.len());
    (0..empty.len())
        .filter(|slot| empty[*slot] != filled[*slot])
        .collect()
}

#[test]
fn the_meaning_table_names_the_slots_of_the_ledger() {
    let constants = fixture().meaning;
    let digest = HashOutput([1; 32]);
    let address = ContractAddress(digest);
    let token = TokenType::Unshielded(UnshieldedTokenType(digest));
    let spend = ClaimedUnshieldedSpendsKey(token, PublicAddress::Contract(address));
    let call = ClaimedContractCallsValue(0, address, digest, Fr::from(1u64));
    let mut effects: [Effects<Db>; 9] = Default::default();
    effects[0].claimed_nullifiers = [Nullifier(digest)].into_iter().collect();
    effects[1].claimed_shielded_receives = [Commitment(digest)].into_iter().collect();
    effects[2].claimed_shielded_spends = [Commitment(digest)].into_iter().collect();
    effects[3].claimed_contract_calls = [call].into_iter().collect();
    effects[4].shielded_mints = [(digest, 1)].into_iter().collect();
    effects[5].unshielded_mints = [(digest, 1)].into_iter().collect();
    effects[6].unshielded_inputs = [(token, 1)].into_iter().collect();
    effects[7].unshielded_outputs = [(token, 1)].into_iter().collect();
    effects[8].claimed_unshielded_spends = [(spend, 1)].into_iter().collect();
    let slots: Vec<_> = effects
        .iter()
        .flat_map(|filled| changed_slots((&Effects::default()).into(), filled.into()))
        .collect();
    assert_eq!(constants.effects, slots);
    let empty = QueryContext::<Db>::new(ChargedState::new(StateValue::Null), Default::default());
    let mut contexts = [empty.clone(), empty.clone(), empty.clone(), empty.clone()];
    contexts[0].address = address;
    contexts[1].call_context.tblock = Timestamp::from_secs(7);
    contexts[2].call_context.balance = [(token, 1)].into_iter().collect();
    contexts[3].call_context.caller = Some(PublicAddress::Contract(address));
    let slots: Vec<_> = contexts
        .iter()
        .flat_map(|filled| changed_slots((&empty).into(), filled.into()))
        .collect();
    assert_eq!(constants.context, slots);
}

#[test]
fn the_meaning_table_writes_the_cells_and_digests_of_the_ledger() {
    let constants = fixture().meaning;
    let filled = |byte| HashOutput([byte; 32]);
    let unshielded = TokenType::Unshielded(UnshieldedTokenType(filled(1)));
    let shielded = TokenType::Shielded(ShieldedTokenType(filled(1)));
    let contract = PublicAddress::Contract(ContractAddress(filled(2)));
    let user = PublicAddress::User(UserAddress(filled(2)));
    let cells: [AlignedValue; 5] = [
        unshielded.into(),
        shielded.into(),
        ClaimedUnshieldedSpendsKey(unshielded, contract).into(),
        ClaimedUnshieldedSpendsKey(unshielded, user).into(),
        contract.into(),
    ];
    assert_eq!(constants.cells, cells.each_ref().map(cell_text));
    let coin = Info {
        nonce: Nonce(filled(3)),
        type_: ShieldedTokenType(filled(4)),
        value: (1 << 127) + 5,
    };
    let own = ContractAddress(filled(5));
    let to_contract = coin.commitment(&Recipient::Contract(own)).0;
    let to_user = coin.commitment(&Recipient::User(PublicKey(filled(5)))).0;
    let spent = coin.nullifier(&SenderEvidence::Contract(own)).0;
    let digests = [
        to_contract,
        spent,
        to_contract,
        to_user,
        to_contract,
        to_user,
    ]
    .map(|digest| joined(digest.0.iter().map(u8::to_string)));
    assert_eq!(constants.digests, digests);
}

#[test]
fn the_meaning_table_lists_the_events_of_the_ledger_and_compact() {
    let constants = fixture().meaning;
    let compact: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../tests/standard-event-catalog-compact.json"
    ))
    .unwrap();
    let recorded = compact["events"].as_array().unwrap();
    assert_eq!(constants.events.len(), recorded.len());
    let ledger = [
        LogEventType::ShieldedSpend,
        LogEventType::ShieldedReceive,
        LogEventType::ShieldedMint,
        LogEventType::ShieldedBurn,
        LogEventType::UnshieldedSpend,
        LogEventType::UnshieldedReceive,
        LogEventType::UnshieldedMint,
        LogEventType::UnshieldedBurn,
        LogEventType::Paused,
        LogEventType::Unpaused,
        LogEventType::Misc,
    ];
    for (((tag, size), kind), event) in constants.events.iter().zip(ledger).zip(recorded) {
        assert_eq!(*tag, kind as u64);
        assert_eq!(event["tag"], *tag);
        assert_eq!(event["payloadLength"], *size);
        assert_eq!(event["version"], constants.event_version);
    }
}
