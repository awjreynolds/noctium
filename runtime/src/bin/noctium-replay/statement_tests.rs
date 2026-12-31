use super::*;
use serialize::{Deserializable, Serializable};

type Instruction = Op<ResultModeVerify, Db>;

fn one(words: &[Fr]) -> Option<Instruction> {
    let mut ops = program(words, &Texts::default()).ok()?;
    (ops.len() == 1).then(|| ops.pop().unwrap())
}

fn ledger(bytes: &[u8]) -> Option<Instruction> {
    let mut rest = bytes;
    let op = Instruction::deserialize(&mut rest, 0).ok()?;
    rest.is_empty().then_some(op)
}

fn compare(op: Instruction) {
    let mut bytes = Vec::new();
    op.serialize(&mut bytes).unwrap();
    let decoded = ledger(&bytes).unwrap();
    assert_eq!(decoded, op);
    let words = decoded.field_vec();
    assert_eq!(words.len(), decoded.field_size());
    assert_eq!(one(&words), Some(decoded.clone()), "{words:?}");
    assert!(ledger(&bytes[..bytes.len() - 1]).is_none());
    bytes.push(0);
    assert!(ledger(&bytes).is_none());
    assert!(one(&words[..words.len() - 1]).is_none(), "{op:?}");
    let mut extra = words.clone();
    extra.push(0xff.into());
    assert!(one(&extra).is_none());
    assert_eq!(
        program(&extra, &Texts::default()).ok(),
        Some(vec![decoded.clone(), Op::Ckpt])
    );
    let mut wide = words.clone();
    wide[0] = wide[0] + Fr::from(256u64);
    assert!(matches!(
        Fields(&wide, &Texts::default()).op(),
        Err(Unread::Malformed)
    ));
    for i in 0..words.len() {
        let mut changed = words.clone();
        changed[i] = changed[i] + Fr::from(1u64);
        assert_ne!(one(&changed), Some(decoded.clone()));
        let mut short = words.clone();
        short.remove(i);
        assert_ne!(one(&short), Some(decoded.clone()));
        let mut long = words.clone();
        long.insert(i, Fr::from(0u64));
        assert_ne!(one(&long), Some(decoded.clone()));
    }
}

#[test]
fn every_encoder_group_is_one_ledger_instruction() {
    let groups: Vec<Vec<String>> = serde_json::from_str(include_str!(
        "../../../tests/fixtures/impact-vm-groups.json"
    ))
    .unwrap();
    for (index, group) in groups.iter().enumerate() {
        let words: Vec<_> = group
            .iter()
            .map(|word| super::super::field(&super::super::decimal(word).unwrap()).unwrap())
            .collect();
        let op = one(&words).unwrap_or_else(|| panic!("group {index}: {group:?}"));
        compare(op);
    }
}

#[test]
fn immediate_width_and_cache_bit_match_ledger() {
    compare(Op::Log);
    for n in [0, 1, 255, 256, 65536, u32::MAX] {
        for op in [
            Op::Addi { immediate: n },
            Op::Subi { immediate: n },
            Op::Branch { skip: n },
            Op::Jmp { skip: n },
            Op::Concat { cached: false, n },
            Op::Concat { cached: true, n },
        ] {
            let mut wide = op.field_vec();
            wide[1] = Fr::from(1u64 << 32);
            assert!(matches!(
                Fields(&wide, &Texts::default()).op(),
                Err(Unread::Malformed)
            ));
            let mut bytes = Vec::new();
            op.serialize(&mut bytes).unwrap();
            let mut suffix = Vec::new();
            n.serialize(&mut suffix).unwrap();
            assert!(bytes.ends_with(&suffix));
            bytes.truncate(bytes.len() - suffix.len());
            (1u64 << 32).serialize(&mut bytes).unwrap();
            assert!(ledger(&bytes).is_none());
            compare(op);
        }
    }
}

#[test]
fn all_operands_and_paths_match_ledger() {
    for n in 0..16 {
        compare(Op::Dup { n });
        compare(Op::Swap { n });
        for cached in [false, true] {
            compare(Op::Ins { cached, n });
            for push_path in [false, true] {
                let path = (0..=n)
                    .map(|i| {
                        if i % 2 == 0 {
                            Key::Value(AlignedValue::from(i).try_into().unwrap())
                        } else {
                            Key::Stack
                        }
                    })
                    .collect();
                compare(Op::Idx {
                    cached,
                    push_path,
                    path,
                });
            }
        }
    }
}

#[test]
fn aligned_payload_widths_match_ledger() {
    for cached in [false, true] {
        let result = AlignedValue::from(255u8);
        compare(Op::Popeq {
            cached,
            result: result.clone(),
        });
        compare(Op::Push {
            storage: cached,
            value: StateValue::Cell(Sp::new(result))
                .try_into_checked()
                .unwrap(),
        });
    }
    for prefix in [
        vec![0x0c],
        vec![0x0d],
        vec![0x10, 1],
        vec![0x11, 1],
        vec![0x50],
    ] {
        let mut words: Vec<Fr> = prefix.into_iter().map(Fr::from).collect();
        words.extend([1, 1, 256].map(Fr::from));
        assert!(one(&words).is_none());
        assert!(matches!(
            program(
                &[&words[..words.len() - 2], &[(-1).into(), 0.into()]].concat(),
                &Texts::default()
            ),
            Err(Unread::Unsupported)
        ));
    }
}

#[test]
fn standard_events_keep_push_and_log_separate() {
    use base_crypto::fab::{Value, ValueAtom};
    let cell = |v| StateValue::Cell(Sp::new(v));
    let mut expected = Program::new();
    for (tag, size) in [(8u8, 0), (0, 32), (1, 578), (9, 0)] {
        let payload = vec![7u8; size];
        let data = AlignedValue {
            value: Value(vec![ValueAtom::from(payload.as_slice())]),
            alignment: Alignment::singleton(AlignmentAtom::Bytes {
                length: size as u32,
            }),
        };
        let value = StateValue::Array(vec![cell(1u32.into()), cell(tag.into()), cell(data)].into());
        let push = Op::Push {
            storage: false,
            value: value.try_into_checked().unwrap(),
        };
        compare(push.clone());
        expected.extend([push, Op::Log]);
    }
    let words: Vec<_> = expected.iter().flat_map(FieldRepr::field_vec).collect();
    assert_eq!(program(&words, &Texts::default()).ok(), Some(expected));
}

fn text_cell(text: &str) -> AlignedValue {
    AlignedValue {
        value: FabValue(vec![ValueAtom(text.as_bytes().to_vec())]),
        alignment: Alignment::singleton(AlignmentAtom::Compress),
    }
}

#[test]
fn a_text_is_read_back_only_when_the_call_names_it() {
    let stored = |text| Instruction::Popeq {
        cached: false,
        result: text_cell(text),
    };
    let named = serde_json::json!([[{"kind": "opaqueString", "value": "Zo\u{eb}"}, "other"]]);
    let texts = Texts::of([&named].into_iter());
    for text in ["Zo\u{eb}", ""] {
        let decoded = program(&stored(text).field_vec(), &texts);
        assert_eq!(decoded.ok(), Some(vec![stored(text)]), "{text:?}");
    }
    for text in ["other", "Zoe\u{308}"] {
        assert!(
            matches!(
                program(&stored(text).field_vec(), &texts),
                Err(Unread::Unsupported)
            ),
            "{text:?}"
        );
    }
}
