use base_crypto::fab::{
    AlignedValue, Alignment, AlignmentAtom, AlignmentSegment, Value, ValueAtom,
};
use noctium_runtime::{field_decimal, field_value};
use num_bigint::BigUint;
use onchain_runtime::{
    cost_model::INITIAL_COST_MODEL,
    ops::{Key, Op},
    result_mode::ResultModeVerify,
    state::StateValue,
    vm::{MAX_STACK_HEIGHT, run_program},
    vm_error::OnchainProgramError,
    vm_value::{ValueStrength, VmValue},
};
use rand::{Rng, SeedableRng, rngs::StdRng};
use serialize::Serializable;
use storage::{arena::Sp, db::InMemoryDB};
use transient_crypto::{curve::Fr, repr::FieldRepr};

type Instruction = Op<ResultModeVerify, InMemoryDB>;
type Node = StateValue<InMemoryDB>;

fn fields(value: &impl FieldRepr) -> String {
    let mut words = Vec::new();
    value.field_repr(&mut words);
    words
        .into_iter()
        .map(field_decimal)
        .collect::<Vec<_>>()
        .join(",")
}

fn show(node: &Node) -> String {
    match node {
        Node::Null => "n".into(),
        Node::Cell(c) => format!("c({})", fields(&**c)),
        Node::Array(a) => format!(
            "a[{}]",
            a.iter().map(|x| show(&x)).collect::<Vec<_>>().join("|")
        ),
        Node::Map(m) => {
            let mut entries = m
                .iter()
                .map(|e| format!("{}={}", fields(&*e.0), show(&e.1)))
                .collect::<Vec<_>>();
            entries.sort();
            format!("m[{}]", entries.join("|"))
        }
        _ => panic!("outside the machine"),
    }
}

fn cell(x: impl Into<AlignedValue>) -> Node {
    Node::Cell(Sp::new(x.into()))
}

fn bytes(length: u32) -> Node {
    cell(AlignedValue {
        value: Value(vec![ValueAtom::from(vec![7u8; length as usize].as_slice())]),
        alignment: Alignment::singleton(AlignmentAtom::Bytes { length }),
    })
}

fn push(value: Node, storage: bool) -> Instruction {
    Op::Push {
        storage,
        value: value.try_into_checked().unwrap(),
    }
}

fn record(data: Node) -> Node {
    Node::Array(vec![cell(1u32), cell(1u8), data].into())
}

fn limits() {
    let value = |value| VmValue {
        strength: ValueStrength::Strong,
        value,
    };
    assert!(matches!(
        run_program(
            &[value(Node::Null)],
            &[Instruction::Pop],
            Some(Default::default()),
            &INITIAL_COST_MODEL
        ),
        Err(OnchainProgramError::OutOfGas)
    ));
    assert!(matches!(
        run_program(
            &vec![value(Node::Null); MAX_STACK_HEIGHT as usize],
            &[Instruction::Dup { n: 0 }],
            None,
            &INITIAL_COST_MODEL
        ),
        Err(OnchainProgramError::StackOverflow)
    ));
    assert!(
        matches!(run_program(&[value(bytes(80))], &[Instruction::Log], None, &INITIAL_COST_MODEL), Ok(r) if r.events.len() == 1)
    );
    assert!(matches!(
        run_program(
            &[value(Node::Array(
                vec![bytes(300000), bytes(300001)].into()
            ))],
            &[Instruction::Log],
            None,
            &INITIAL_COST_MODEL
        ),
        Err(OnchainProgramError::LogBoundExceeded)
    ));
    assert!(matches!(
        run_program(
            &[value(bytes(80)), value(bytes(80))],
            &[Instruction::Eq],
            None,
            &INITIAL_COST_MODEL
        ),
        Err(OnchainProgramError::TooLongForEqual)
    ));
    for size in [578, 2048] {
        let r = run_program(
            &[value(record(bytes(size)))],
            &[Instruction::Log],
            None,
            &INITIAL_COST_MODEL,
        )
        .unwrap();
        assert!(r.stack.is_empty());
        assert_eq!(r.events.len(), usize::from(size == 578));
        eprintln!(
            "log payload={size} stack={} events={}",
            r.stack.len(),
            r.events.len()
        );
    }
    eprintln!("refused: gas, height, log input, two large equality operands");
}

fn outcome(entering: &[VmValue<InMemoryDB>], ops: &[Instruction]) -> String {
    let Ok(r) = run_program(entering, ops, None, &INITIAL_COST_MODEL) else {
        return "refused".into();
    };
    let stack = r
        .stack
        .iter()
        .rev()
        .map(|v| {
            format!(
                "{}{}",
                u8::from(v.strength == ValueStrength::Strong),
                show(&v.value)
            )
        })
        .collect::<Vec<_>>();
    let events = r
        .events
        .iter()
        .map(|e| {
            show(&Node::Array(
                vec![cell(e.version), cell(e.event_type as u8), e.data.clone()].into(),
            ))
        })
        .collect::<Vec<_>>();
    format!("{}#{}", stack.join("/"), events.join("/"))
}

fn emit(label: &str, ops: Vec<Instruction>) {
    let program = ops.iter().map(fields).collect::<Vec<_>>().join(";");
    println!("{label}\t{program}\t{}", outcome(&[], &ops));
}

fn modulus() -> BigUint {
    BigUint::from_bytes_le(&Fr::from(-1).as_le_bytes()) + 1u8
}

fn field_atom(n: &BigUint) -> AlignedValue {
    AlignedValue::new(
        Value(vec![ValueAtom(n.to_bytes_le()).normalize()]),
        Alignment::singleton(AlignmentAtom::Field),
    )
    .unwrap()
}

fn unreduced(value: &AlignedValue) -> String {
    let mut words = fields(value)
        .split(',')
        .map(str::to_owned)
        .collect::<Vec<_>>();
    let mut at = 1 + value.alignment.0.len();
    for (segment, atom) in value.alignment.0.iter().zip(&value.value.0) {
        at += match segment {
            AlignmentSegment::Atom(AlignmentAtom::Field) => {
                let number = BigUint::from_bytes_le(&atom.0);
                assert_eq!((&number % modulus()).to_string(), words[at]);
                words[at] = number.to_string();
                1
            }
            AlignmentSegment::Atom(AlignmentAtom::Bytes { length }) => length.div_ceil(31) as usize,
            _ => panic!("an entering value holds Field and Bytes atoms"),
        };
    }
    assert_eq!(at, words.len());
    words.join(",")
}

fn emit_entering(label: &str, entering: &[AlignedValue], ops: Vec<Instruction>) {
    let stack = entering
        .iter()
        .map(|value| VmValue {
            strength: ValueStrength::Strong,
            value: cell(value.clone()),
        })
        .collect::<Vec<_>>();
    let pushes = entering.iter().map(|v| format!("17,1,{}", unreduced(v)));
    let program = ops.iter().map(|op| match op {
        Op::Popeq { cached, result } => {
            format!("{},{}", 12 + u8::from(*cached), unreduced(result))
        }
        _ => fields(op),
    });
    let rows = pushes.chain(program).collect::<Vec<_>>().join(";");
    println!("{label}\t{rows}\t{}", outcome(&stack, &ops));
}

fn field_forms() {
    let popeq = |result: &AlignedValue| Op::Popeq {
        cached: false,
        result: result.clone(),
    };
    for (small, prefix) in [(0u8, "zero"), (5, "five")] {
        let short = field_atom(&BigUint::from(small));
        let long = field_atom(&(modulus() + small));
        let case = |name: &str| format!("{prefix}-{name}");
        emit_entering(
            &case("short-short"),
            std::slice::from_ref(&short),
            vec![popeq(&short)],
        );
        emit_entering(
            &case("short-long"),
            std::slice::from_ref(&short),
            vec![popeq(&long)],
        );
        emit_entering(
            &case("long-short"),
            std::slice::from_ref(&long),
            vec![popeq(&short)],
        );
        emit_entering(
            &format!("outside-{prefix}-long-long"),
            std::slice::from_ref(&long),
            vec![popeq(&long)],
        );
        for (form, value) in [("short", &short), ("long", &long)] {
            let run = |name: &str, ops| {
                emit_entering(
                    &case(&format!("{form}-{name}")),
                    std::slice::from_ref(value),
                    ops,
                );
            };
            run("addi", vec![Op::Addi { immediate: 1 }]);
            run("subi", vec![Op::Subi { immediate: 0 }]);
            run("lt-left", vec![push(cell(9u64), true), Op::Lt]);
            run(
                "lt-right",
                vec![push(cell(9u64), true), Op::Swap { n: 0 }, Op::Lt],
            );
            run("new", vec![Op::New]);
        }
        for (label, value) in [
            (case("short"), &short),
            (format!("outside-{prefix}-long"), &long),
        ] {
            let run = |name: &str, ops| {
                emit_entering(&format!("{label}-{name}"), std::slice::from_ref(value), ops);
            };
            run(
                "branch",
                vec![Op::Branch { skip: 1 }, push(cell(1u8), true)],
            );
            run("eq", vec![push(cell(short.clone()), true), Op::Eq]);
            run(
                "member",
                vec![
                    push(cell(2u8), false),
                    Op::New,
                    push(cell(short.clone()), false),
                    push(Node::Null, true),
                    Op::Ins {
                        cached: false,
                        n: 1,
                    },
                    Op::Swap { n: 0 },
                    Op::Member,
                ],
            );
        }
    }
}

fn compound_forms() {
    let around =
        |n: BigUint| AlignedValue::concat([&[7u8; 32].into(), &field_atom(&n), &9u8.into()]);
    for (small, prefix) in [(0u8, "zero"), (5, "five")] {
        let (short, long) = (around(small.into()), around(modulus() + small));
        for (label, stored, expected) in [
            ("short-short", &short, &short),
            ("short-long", &short, &long),
            ("long-short", &long, &short),
        ] {
            let read = Op::Popeq {
                cached: false,
                result: expected.clone(),
            };
            emit_entering(
                &format!("compound-{prefix}-{label}"),
                std::slice::from_ref(stored),
                vec![read],
            );
        }
    }
}

fn alignment_forms() {
    let option = Alignment(vec![AlignmentSegment::Option(vec![Alignment::singleton(
        AlignmentAtom::Bytes { length: 1 },
    )])]);
    for (label, alignment, atoms) in [
        (
            "field-empty",
            Alignment::singleton(AlignmentAtom::Field),
            vec![vec![]],
        ),
        (
            "bytes-empty",
            Alignment::singleton(AlignmentAtom::Bytes { length: 1 }),
            vec![vec![]],
        ),
        (
            "outside-compress-empty",
            Alignment::singleton(AlignmentAtom::Compress),
            vec![vec![]],
        ),
        (
            "outside-compress-used",
            Alignment::singleton(AlignmentAtom::Compress),
            vec![vec![7]],
        ),
        ("outside-option", option, vec![vec![], vec![7]]),
    ] {
        let value = AlignedValue::new(Value(atoms.into_iter().map(ValueAtom).collect()), alignment)
            .unwrap();
        emit(
            label,
            vec![
                push(cell(value.clone()), true),
                Op::Popeq {
                    cached: false,
                    result: value,
                },
            ],
        );
    }
    let compressed = AlignedValue::new(
        Value(vec![ValueAtom(vec![7])]),
        Alignment::singleton(AlignmentAtom::Compress),
    )
    .unwrap();
    emit(
        "outside-compress-addi",
        vec![push(cell(compressed), true), Op::Addi { immediate: 1 }],
    );
}

fn sizes() {
    let mut rng = StdRng::seed_from_u64(197);
    let mut cases = vec![
        cell(()),
        cell(0u8),
        cell(31u8),
        cell(32u8),
        cell(u64::MAX),
        cell(field_value(Fr::from(42))),
    ];
    for n in [
        0, 1, 2, 30, 31, 32, 33, 60, 61, 62, 63, 64, 65, 578, 950, 951, 952, 953, 954, 955, 956,
        957, 958, 959, 960, 1024, 2048, 4095, 4096,
    ] {
        cases.push(bytes(n));
    }
    for _ in 0..256 {
        let length = rng.gen_range(1..=1152);
        let mut data = vec![0; length];
        let used = rng.gen_range(0..=length);
        rng.fill(&mut data[..used]);
        cases.push(cell(AlignedValue {
            value: Value(vec![ValueAtom::from(data.as_slice())]),
            alignment: Alignment::singleton(AlignmentAtom::Bytes {
                length: length as u32,
            }),
        }));
        cases.push(cell((rng.r#gen::<u64>(), rng.r#gen::<u8>())));
    }
    for node in cases {
        let Node::Cell(c) = &node else { unreachable!() };
        let list = Sp::<_, InMemoryDB>::new(node.clone()).serialize_to_node_list();
        let size = list.nodes.iter().map(|n| 32 + n.data.len()).sum::<usize>();
        let wrapped = Sp::<_, InMemoryDB>::new(record(node.clone())).serialize_to_node_list();
        let total = wrapped
            .nodes
            .iter()
            .map(|n| 32 + n.data.len())
            .sum::<usize>();
        println!(
            "{}\t{}\t{}\t{}",
            fields(&**c),
            Serializable::serialized_size(&**c),
            size,
            total
        );
    }
}

fn shapes() {
    emit("bare", vec![push(bytes(80), false), Op::Log]);
    emit("null-log", vec![push(Node::Null, true), Op::Log]);
    for kind in [10u8, 11, 32] {
        for n in [3, 700] {
            let item = Node::Array(vec![cell(1u32), cell(kind), bytes(n)].into());
            emit("header", vec![push(item, true), Op::Log]);
        }
    }
    for (a, b) in [
        (cell(11u8), cell(11u8)),
        (cell(1u64), cell(3u64)),
        (cell(1u64 << 32), cell(1u8)),
        (cell(()), cell(1u8)),
    ] {
        for length in [3, 619, 620, 680, 686, 687] {
            let item = Node::Array(vec![a.clone(), b.clone(), bytes(length)].into());
            emit("header-shape", vec![push(item, false), Op::Log]);
        }
    }
    let mut cases = vec![AlignedValue::from(())];
    for width in [0, 1, 2, 9, 32, 63] {
        for value in [0u128, 1, 256, 1 << 64] {
            if width < 16 && value >= 1 << (width * 8) {
                continue;
            }
            let mut data = value.to_le_bytes().to_vec();
            data.resize(width, 0);
            let atom = AlignedValue {
                alignment: Alignment::singleton(AlignmentAtom::Bytes {
                    length: width as u32,
                }),
                value: Value(vec![ValueAtom::from(data.as_slice())]),
            };
            let empty = AlignedValue::from([0u8; 0]);
            cases.extend([
                atom.clone(),
                AlignedValue::concat([&empty, &atom]),
                AlignedValue::concat([&atom, &empty, &empty]),
            ]);
        }
    }
    for c in cases {
        let arg = || push(cell(c.clone()), false);
        let array = || push(Node::Array(vec![cell(5u8), cell(6u8)].into()), true);
        emit("numeric-new", vec![arg(), Op::New]);
        emit("numeric-add", vec![arg(), Op::Addi { immediate: 1 }]);
        emit("numeric-sub", vec![arg(), Op::Subi { immediate: 0 }]);
        emit("numeric-lt", vec![arg(), push(cell(2u64), false), Op::Lt]);
        emit(
            "numeric-idx",
            vec![
                array(),
                Op::Idx {
                    cached: false,
                    push_path: false,
                    path: vec![Key::Value(c.clone().try_into().unwrap())].into(),
                },
            ],
        );
        emit(
            "numeric-ins",
            vec![
                array(),
                arg(),
                push(cell(7u8), false),
                Op::Ins {
                    cached: false,
                    n: 1,
                },
            ],
        );
    }
}

fn boundaries() {
    shapes();
    emit("size-null", vec![push(Node::Null, false), Op::Size]);
    emit("branch-empty", vec![Op::Branch { skip: 0 }]);
    emit(
        "branch-taken",
        vec![push(cell(()), false), Op::Branch { skip: 1 }, Op::Pop],
    );
    emit(
        "branch-zero",
        vec![push(bytes(0), true), Op::Branch { skip: 1 }, Op::Pop],
    );
    for tag in [0u8, 1, 2, 3, 5, 9, 10, 11, 131, 139, 255] {
        emit("new-tag", vec![push(cell(tag), true), Op::New]);
    }
    for (a, b) in [(60, 60), (60, 61), (61, 60), (61, 61), (80, 80)] {
        emit(
            "eq-bound",
            vec![push(bytes(a), false), push(bytes(b), true), Op::Eq],
        );
    }
    for n in [955, 956, 523881, 523882] {
        emit("log-bound", vec![push(record(bytes(n)), false), Op::Log]);
    }
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("--sizes") => return sizes(),
        Some("--boundaries") => return boundaries(),
        Some("--forms") => {
            field_forms();
            compound_forms();
            return alignment_forms();
        }
        None => (),
        _ => panic!("unknown corpus"),
    }
    limits();
    let mut rng = StdRng::seed_from_u64(197);
    for _ in 0..20000 {
        let a = rng.r#gen::<u64>();
        let b = rng.r#gen::<u64>();
        let k = rng.gen_range(0..3u8);
        let strong = rng.r#gen();
        let p = |x| push(cell(x), strong);
        let key = |x: u8| push(cell(x), false);
        let index = |path: &[u8], push_path| Op::Idx {
            cached: false,
            push_path,
            path: path
                .iter()
                .map(|x| Key::Value((*x).into()))
                .collect::<Vec<_>>()
                .into(),
        };
        let tag = |x: u64| push(cell(field_value(Fr::from(x))), false);
        let array = || push(Node::Array(vec![cell(a), Node::Null].into()), strong);
        let ins = |n| Op::Ins { cached: false, n };
        let map = || vec![tag(2), Op::New, key(k), array(), ins(1)];
        let amount = rng.r#gen::<u32>();
        emit(
            "stack",
            vec![p(a), p(b), Op::Dup { n: k }, Op::Swap { n: 0 }, Op::Pop],
        );
        emit("lt", vec![p(a), p(b), Op::Lt]);
        emit("eq", vec![p(a), p(if strong { a } else { b }), Op::Eq]);
        emit(
            "popeq",
            vec![
                p(a),
                Op::Popeq {
                    cached: strong,
                    result: if k == 0 { b } else { a }.into(),
                },
            ],
        );
        emit(
            "add",
            vec![
                p(if k == 0 { u64::MAX } else { a }),
                Op::Addi { immediate: amount },
            ],
        );
        emit(
            "sub",
            vec![
                p(if k == 0 { 0 } else { b }),
                Op::Subi { immediate: amount },
            ],
        );
        emit(
            "branch",
            vec![
                key(k),
                Op::Branch {
                    skip: rng.gen_range(0..3),
                },
                p(a),
            ],
        );
        emit(
            "log",
            vec![
                push(record(cell(a)), false),
                Op::Log,
                push(record(cell(b)), true),
                Op::Log,
            ],
        );
        emit("type", vec![array(), Op::Type]);
        emit("null", vec![tag(1), Op::New, Op::Type]);
        emit(
            "member",
            [map(), vec![key(if strong { k } else { 3 }), Op::Member]].concat(),
        );
        emit(
            "remove",
            [
                map(),
                vec![
                    key(if strong { k } else { 3 }),
                    Op::Rem { cached: false },
                    Op::Size,
                ],
            ]
            .concat(),
        );
        emit("single", vec![array(), index(&[k], false)]);
        emit("read", [map(), vec![index(&[k, k], false)]].concat());
        emit(
            "write",
            [map(), vec![index(&[k, k], true), Op::Pop, p(b), ins(2)]].concat(),
        );
        let ops = [
            Op::Pop,
            Op::Type,
            Op::Member,
            Op::Rem { cached: false },
            Op::Lt,
            Op::Eq,
            Op::Dup { n: k },
            Op::Swap { n: 0 },
            ins(k),
            index(&[k], strong),
            Op::Addi { immediate: amount },
            Op::Subi { immediate: amount },
            Op::Popeq {
                cached: strong,
                result: a.into(),
            },
            Op::Branch { skip: 1 },
        ];
        let mut bad = if strong {
            vec![push(Node::Null, false)]
        } else {
            vec![]
        };
        bad.push(ops[rng.gen_range(0..ops.len())].clone());
        emit("invalid", bad);
        let mut program = match rng.gen_range(0..4) {
            0 => map(),
            1 => vec![array()],
            2 => vec![p(a), p(b)],
            _ => vec![],
        };
        for _ in 0..rng.gen_range(1..=12) {
            program.push(match rng.gen_range(0..10) {
                0 => p(rng.r#gen()),
                1 => array(),
                2 => key(k),
                3 => Op::Dup {
                    n: rng.gen_range(0..16),
                },
                4 => Op::Pop,
                5 => Op::Swap { n: 0 },
                _ => ops[rng.gen_range(0..ops.len())].clone(),
            });
        }
        emit("random", program);
        let word = cell([k; 32]);
        emit(
            "bytes32",
            vec![
                push(word, strong),
                Op::Popeq {
                    cached: strong,
                    result: [k; 32].into(),
                },
            ],
        );
    }
    emit(
        "largest-event",
        vec![push(record(bytes(578)), false), Op::Log],
    );
    emit(
        "size-array",
        vec![push(Node::Array(vec![Node::Null].into()), true), Op::Size],
    );
    emit("new-cell", vec![push(cell(0u8), false), Op::New]);
    emit(
        "branch-unit",
        vec![push(cell(()), false), Op::Branch { skip: 0 }],
    );
    emit(
        "long-eq",
        vec![push(bytes(80), true), Op::Dup { n: 0 }, Op::Eq],
    );
    emit(
        "dropped-event",
        vec![push(record(bytes(2048)), false), Op::Log],
    );
}
