#![cfg(feature = "zkir-321")]

use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Plan, Value, artifacts, check,
    collection_ffi::noctium_ledger_collection_page,
    create_state, field_decimal,
    merkle::merkle_tree_at,
    native_ffi::{INVALID_ARGUMENT, OK, noctium_native_result_free},
    prepare,
    zkir::IrSource,
};
use onchain_runtime::state::{ChargedState, ContractState};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
};

fn state_bytes(state: &ChargedState<Db>) -> Vec<u8> {
    let mut contract = ContractState::<Db>::default();
    contract.data = state.clone();
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

type Inputs = BTreeMap<String, Json>;

fn bytes(byte: u8) -> Json {
    json!({"kind":"bytes", "values":vec![byte; 32]})
}

struct Fixture {
    plan_bytes: Vec<u8>,
    plan: Plan,
    circuit: IrSource,
}

impl Fixture {
    fn load(contract: &str, entry: &str) -> Self {
        let directory =
            PathBuf::from(std::env::var_os("NOCTIUM_TREE_WRITE_DIR").unwrap()).join(contract);
        let stem = format!("{contract}.{entry}");
        let plan_bytes = fs::read(directory.join(format!("{stem}.impact.json"))).unwrap();
        let plan = serde_json::from_slice(&plan_bytes).unwrap();
        let circuit =
            IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap())
                .unwrap();
        Self {
            plan_bytes,
            plan,
            circuit,
        }
    }

    fn run(&self, state: &ChargedState<Db>, inputs: Inputs) -> ChargedState<Db> {
        let execution = prepare(
            &self.plan,
            &inputs,
            state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
        .unwrap();
        assert_eq!(
            check(&execution, &self.circuit).unwrap(),
            execution.activity_schedule
        );
        execution.after.state
    }

    fn reject(&self, state: &ChargedState<Db>, inputs: Inputs, diagnostic: &str) {
        let before = state_bytes(state);
        let Err(error) = prepare(
            &self.plan,
            &inputs,
            state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        ) else {
            panic!("{} unexpectedly succeeded", self.plan.entrypoint);
        };
        assert!(error.to_string().contains(diagnostic), "{error}");
        assert_eq!(state_bytes(state), before);
    }
}

#[test]
#[ignore = "requires OrdinaryIndexedReset and HistoricIndexedReset under NOCTIUM_TREE_WRITE_DIR"]
fn sparse_prehashed_replacements_keep_the_high_water_mark_and_reject_invalid_writes() {
    for (contract, name, seed, leaf) in [
        (
            "OrdinaryIndexedReset",
            "ordinary",
            "seedAdjacent",
            json!("9"),
        ),
        (
            "HistoricIndexedReset",
            "archives",
            "seedSibling",
            json!(true),
        ),
    ] {
        let historic = name == "archives";
        let setup = Fixture::load(contract, "setup");
        let append = Fixture::load(contract, seed);
        let hash = Fixture::load(contract, "sparseHash");
        let typed = Fixture::load(contract, "overwrite");
        let default_index = Fixture::load(contract, "defaultIndex");
        let owner = |byte| Inputs::from([("owner".into(), bytes(byte))]);
        let append_inputs = |byte| {
            let mut inputs = owner(byte);
            if !historic {
                inputs.insert("leaf".into(), leaf.clone());
            }
            inputs
        };
        let view = |state: &ChargedState<Db>, byte| {
            let tree = merkle_tree_at(
                &setup.plan.state,
                state,
                name,
                &[Value::Bytes(vec![byte; 32])],
            )
            .unwrap();
            let view = tree.view().unwrap();
            let history: BTreeSet<String> = if historic {
                tree.historic_roots()
                    .unwrap()
                    .map(|root| field_decimal(root.unwrap()))
                    .collect()
            } else {
                BTreeSet::new()
            };
            (field_decimal(view.root), view.first_free, history)
        };
        let mut state =
            create_state(&setup.plan, &Inputs::from([(name.into(), json!([]))])).unwrap();
        for byte in [7, 8] {
            state = setup.run(&state, owner(byte));
        }
        state = append.run(&state, append_inputs(8));
        let sibling = view(&state, 8);
        assert_eq!(sibling.1, 1);
        let mut roots = BTreeSet::from(["0".to_owned()]);
        assert_eq!(view(&state, 7).1, 0);

        // Index 0 stays empty. Fill index 1 below the cursor, then replace its hash.
        for (position, digest) in [(2, 1), (1, 2), (1, 3)] {
            let mut inputs = owner(7);
            inputs.insert("position".into(), json!(position.to_string()));
            inputs.insert("leafHash".into(), bytes(digest));
            state = hash.run(&state, inputs);
            let (root, cursor, history) = view(&state, 7);
            assert!(roots.insert(root));
            assert_eq!(cursor, 3);
            if historic {
                assert_eq!(history, roots);
            }
            assert_eq!(view(&state, 8), sibling);
        }

        state = append.run(&state, append_inputs(7));
        let selected = view(&state, 7);
        assert_eq!(selected.1, 4);
        assert!(roots.insert(selected.0.clone()));
        if historic {
            assert_eq!(selected.2, roots);
        }
        assert_eq!(view(&state, 8), sibling);

        // Replacing the last leaf with its typed default must not release capacity.
        let mut last = owner(7);
        last.insert("position".into(), json!("3"));
        state = default_index.run(&state, last);
        let selected = view(&state, 7);
        assert_eq!(selected.1, 4);
        assert!(roots.insert(selected.0.clone()));
        if historic {
            assert_eq!(selected.2, roots);
        }
        assert_eq!(view(&state, 8), sibling);

        let mut bad_index = owner(7);
        bad_index.insert("position".into(), json!("4"));
        let range_error = "MerkleTree insertion index exceeds its capacity";
        default_index.reject(&state, bad_index.clone(), range_error);
        bad_index.insert("leaf".into(), leaf.clone());
        typed.reject(&state, bad_index, range_error);
        append.reject(&state, append_inputs(7), "MerkleTree is full");
        assert_eq!(view(&state, 7), selected);
        assert_eq!(view(&state, 8), sibling);
    }
}

#[test]
#[ignore = "requires GuardedNestedHistory under NOCTIUM_TREE_WRITE_DIR"]
fn history_page_rejects_the_digest_from_before_a_guarded_clear() {
    let fixture = |entry| Fixture::load("GuardedNestedHistory", entry);
    let setup = fixture("setup");
    let append = fixture("append");
    let clear = fixture("guardedClear");
    let path = Inputs::from([("owner".into(), bytes(7)), ("bucket".into(), json!("1"))]);
    let state = create_state(&setup.plan, &Inputs::from([("archives".into(), json!([]))])).unwrap();
    let state = setup.run(&state, path.clone());
    let mut inputs = path.clone();
    inputs.insert("leaf".into(), json!("1"));
    let state = append.run(&state, inputs);
    let stale = artifacts::digest(&state_bytes(&state));
    let mut inputs = path;
    inputs.insert("enabled".into(), json!(true));
    let state = clear.run(&state, inputs);
    let current = state_bytes(&state);
    let digest = artifacts::digest(&current);
    assert_ne!(digest, stale);

    let plan = &setup.plan_bytes;
    for (trusted, status) in [(digest, OK), (stale, INVALID_ARGUMENT)] {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1, "planSha256": artifacts::digest(plan), "stateSha256": trusted,
            "name":"archives", "keys":[
                {"type":"Bytes<32>", "value":bytes(7)},
                {"type":"Native", "value":"1"}
            ], "offset": 0, "limit": 1
        }))
        .unwrap();
        let mut token = 99u64;
        let result = unsafe {
            noctium_ledger_collection_page(
                request.as_ptr(),
                request.len(),
                plan.as_ptr(),
                plan.len(),
                current.as_ptr(),
                current.len(),
                &mut token,
            )
        };
        assert_eq!(result, status);
        if status == OK {
            assert_ne!(token, 0);
            assert_eq!(noctium_native_result_free(token), OK);
        } else {
            assert_eq!(token, 0);
        }
        assert_eq!(current, state_bytes(&state));
    }
}
