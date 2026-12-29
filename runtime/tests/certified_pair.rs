//! Every way in which a deployed pair can differ from the certified pair.
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Db, Plan,
    certified_pair::{CertifiedContract, CertifiedPair, Refusal, Side},
    create_state,
};
use onchain_runtime::state::{
    ChargedState, ContractOperation, ContractState, EntryPointBuf, IrBuf,
};
use serde_json::{Value as Json, json};
use serialize::{Deserializable, Serializable};
use std::collections::BTreeMap;
use storage::arena::Sp;
use transient_crypto::proofs::VerifierKey;

const SOLD: u64 = 3;
const LEFT: u64 = 42;

fn plan(entrypoint: &str, state: Json) -> Plan {
    serde_json::from_value(json!({
        "schemaVersion": 2,
        "entrypoint": entrypoint,
        "circuit": {"sharedBindings":[],"name": "inputs", "inputs": [], "outputs": [], "constraints": []},
        "state": state,
        "operations": [],
        "reads": [],
    }))
    .unwrap()
}

/// The admission check compares keys and never verifies with them, so any bytes do.
fn key(byte: u8) -> VerifierKey {
    let mut bytes = Vec::new();
    vec![byte; 8].serialize(&mut bytes).unwrap();
    VerifierKey::deserialize(&mut bytes.as_slice(), 0).unwrap()
}

fn address(byte: u8) -> ContractAddress {
    ContractAddress(base_crypto::hash::HashOutput([byte; 32]))
}

fn total(name: &str, value: u64) -> BTreeMap<String, Json> {
    BTreeMap::from([(name.into(), json!(value.to_string()))])
}

fn deployed(data: ChargedState<Db>, operations: &[(&str, VerifierKey)]) -> ContractState<Db> {
    let mut state = ContractState::<Db> {
        data,
        ..Default::default()
    };
    for (name, key) in operations {
        state.operations = state.operations.insert(
            EntryPointBuf(name.as_bytes().to_vec()),
            ContractOperation::new(Some(key.clone()), None),
        );
    }
    state
}

struct Fixture {
    booth: Plan,
    quota: Plan,
    keys: (VerifierKey, VerifierKey),
}

impl Fixture {
    fn new() -> Self {
        let count = "UIntRange<4294967296>";
        Self {
            booth: plan(
                "sell",
                json!([{"name": "quota", "kind": {"cell": "Bytes<32>"}},
                    {"name": "sold", "kind": {"cell": count}}]),
            ),
            quota: plan("take", json!([{"name": "left", "kind": {"cell": count}}])),
            keys: (key(1), key(2)),
        }
    }

    fn pair(&self) -> CertifiedPair<'_> {
        CertifiedPair {
            caller: CertifiedContract {
                plan: &self.booth,
                verifier: &self.keys.0,
                values: total("sold", SOLD),
            },
            callee: CertifiedContract {
                plan: &self.quota,
                verifier: &self.keys.1,
                values: total("left", LEFT),
            },
            callee_cell: "quota",
        }
    }

    fn booth_data(&self, quota: ContractAddress, sold: u64) -> ChargedState<Db> {
        let mut values = total("sold", sold);
        values.insert(
            "quota".into(),
            json!({"kind": "bytes", "values": quota.0.0}),
        );
        create_state(&self.booth, &values).unwrap()
    }

    fn quota_data(&self, left: u64) -> ChargedState<Db> {
        create_state(&self.quota, &total("left", left)).unwrap()
    }

    fn booth(&self) -> ContractState<Db> {
        let data = self.booth_data(address(7), SOLD);
        deployed(data, &[("sell", self.keys.0.clone())])
    }

    fn quota(&self) -> ContractState<Db> {
        deployed(self.quota_data(LEFT), &[("take", self.keys.1.clone())])
    }
}

fn check(booth: &ContractState<Db>, quota: &ContractState<Db>) -> Result<(), Refusal> {
    Fixture::new().pair().admit(booth, &address(7), quota)
}

#[test]
fn admits_the_certified_pair() {
    let fixture = Fixture::new();
    assert_eq!(check(&fixture.booth(), &fixture.quota()), Ok(()));
}

#[test]
fn refuses_other_operation_names() {
    let fixture = Fixture::new();
    let (sell, take) = fixture.keys.clone();
    let booth = |operations: &[_]| deployed(fixture.booth_data(address(7), SOLD), operations);
    let quota = |operations: &[_]| deployed(fixture.quota_data(LEFT), operations);
    for booth in [
        booth(&[]),
        booth(&[("sale", sell.clone())]),
        booth(&[("sell", sell.clone()), ("refund", sell)]),
    ] {
        let refusal = Err(Refusal::OperationNames(Side::Caller));
        assert_eq!(check(&booth, &fixture.quota()), refusal);
    }
    for quota in [
        quota(&[]),
        quota(&[("give", take.clone())]),
        quota(&[("take", take.clone()), ("give", take)]),
    ] {
        let refusal = Err(Refusal::OperationNames(Side::Callee));
        assert_eq!(check(&fixture.booth(), &quota), refusal);
    }
}

#[test]
fn refuses_other_verifier_keys() {
    let fixture = Fixture::new();
    let booth = deployed(fixture.booth_data(address(7), SOLD), &[("sell", key(3))]);
    let quota = deployed(fixture.quota_data(LEFT), &[("take", key(3))]);
    assert_eq!(
        check(&booth, &fixture.quota()),
        Err(Refusal::VerifierKey(Side::Caller))
    );
    assert_eq!(
        check(&fixture.booth(), &quota),
        Err(Refusal::VerifierKey(Side::Callee))
    );

    let mut keyless = fixture.quota();
    keyless.operations = keyless.operations.insert(
        EntryPointBuf(b"take".to_vec()),
        ContractOperation::new(None, None),
    );
    assert_eq!(
        check(&fixture.booth(), &keyless),
        Err(Refusal::VerifierKey(Side::Callee))
    );
}

/// The ledger also accepts proofs for an older key kept beside the current one, and a
/// certificate says nothing about an attached circuit.
#[test]
fn refuses_an_older_key_or_a_circuit_beside_the_certified_key() {
    let fixture = Fixture::new();
    let key_bytes = || {
        let mut bytes = Vec::new();
        vec![3u8; 8].serialize(&mut bytes).unwrap();
        bytes
    };
    let first = |operation: &mut ContractOperation| {
        let key = Deserializable::deserialize(&mut key_bytes().as_slice(), 0).unwrap();
        operation.v2 = Some(key); // old ledger form, refused
    };
    let ledger_9 = |operation: &mut ContractOperation| {
        let key = Deserializable::deserialize(&mut key_bytes().as_slice(), 0).unwrap();
        operation.v3 = Some(key); // old ledger form, refused
    };
    let circuit = |operation: &mut ContractOperation| {
        operation.ir = Some(Sp::new(IrBuf(vec![1, 2, 3])));
    };
    for (side, name) in [(Side::Caller, "sell"), (Side::Callee, "take")] {
        for edit in [
            &first as &dyn Fn(&mut ContractOperation),
            &ledger_9,
            &circuit,
        ] {
            let (mut booth, mut quota) = (fixture.booth(), fixture.quota());
            let found = match side {
                Side::Caller => &mut booth,
                Side::Callee => &mut quota,
            };
            let name = EntryPointBuf(name.as_bytes().to_vec());
            let mut operation = (*found.operations.get(&name).unwrap()).clone();
            edit(&mut operation);
            assert_eq!(
                operation.latest(),
                found.operations.get(&name).unwrap().latest()
            );
            found.operations = found.operations.insert(name, operation);
            assert_eq!(check(&booth, &quota), Err(Refusal::VerifierKey(side)));
        }
    }
}

#[test]
fn refuses_another_callee_address() {
    let fixture = Fixture::new();
    // The caller stores another address, or the host found the callee at another address.
    let stray = deployed(
        fixture.booth_data(address(8), SOLD),
        &[("sell", fixture.keys.0.clone())],
    );
    assert_eq!(check(&stray, &fixture.quota()), Err(Refusal::CalleeAddress));
    assert_eq!(
        fixture
            .pair()
            .admit(&fixture.booth(), &address(8), &fixture.quota()),
        Err(Refusal::CalleeAddress)
    );
}

#[test]
fn tells_another_callee_address_from_another_state_in_a_wide_caller() {
    const FIELDS: usize = 17;
    for callee_field in [0, 1, 5, 16] {
        let mut fixture = Fixture::new();
        let state = (0..FIELDS).map(|index| {
            let cell = if index == callee_field {
                "Bytes<32>"
            } else {
                "UIntRange<256>"
            };
            json!({"name": format!("f{index}"), "kind": {"cell": cell}})
        });
        fixture.booth = plan("sell", state.collect());
        let callee_cell = format!("f{callee_field}");
        let numbers = |changed: Option<usize>| -> BTreeMap<String, Json> {
            (0..FIELDS)
                .filter(|index| *index != callee_field)
                .map(|index| {
                    let value = if changed == Some(index) { "1" } else { "0" };
                    (format!("f{index}"), json!(value))
                })
                .collect()
        };
        let caller = |byte: u8, changed: Option<usize>| {
            let mut values = numbers(changed);
            let stored = json!({"kind": "bytes", "values": address(byte).0.0});
            values.insert(callee_cell.clone(), stored);
            let data = create_state(&fixture.booth, &values).unwrap();
            deployed(data, &[("sell", fixture.keys.0.clone())])
        };
        let admit = |caller: &ContractState<Db>| {
            let mut pair = fixture.pair();
            pair.caller.values = numbers(None);
            pair.callee_cell = &callee_cell;
            pair.admit(caller, &address(7), &fixture.quota())
        };
        assert_eq!(admit(&caller(7, None)), Ok(()));
        let place = format!("callee address in field {callee_field}");
        assert_eq!(
            admit(&caller(8, None)),
            Err(Refusal::CalleeAddress),
            "{place}"
        );
        for changed in (0..FIELDS).filter(|index| *index != callee_field) {
            assert_eq!(
                admit(&caller(7, Some(changed))),
                Err(Refusal::State(Side::Caller)),
                "{place}, field {changed} changed"
            );
        }
    }
}

#[test]
fn refuses_other_states() {
    let fixture = Fixture::new();
    let sell = [("sell", fixture.keys.0.clone())];
    let sold = deployed(fixture.booth_data(address(7), SOLD + 1), &sell);
    let empty = deployed(ContractState::<Db>::default().data, &sell);
    for booth in [sold, empty] {
        assert_eq!(
            check(&booth, &fixture.quota()),
            Err(Refusal::State(Side::Caller))
        );
    }
    let quota = deployed(
        fixture.quota_data(LEFT - 1),
        &[("take", fixture.keys.1.clone())],
    );
    assert_eq!(
        check(&fixture.booth(), &quota),
        Err(Refusal::State(Side::Callee))
    );
}

#[test]
fn refuses_a_maintenance_authority_or_a_balance() {
    let fixture = Fixture::new();
    for side in [Side::Caller, Side::Callee] {
        let change = |edit: fn(&mut ContractState<Db>)| {
            let (mut booth, mut quota) = (fixture.booth(), fixture.quota());
            edit(match side {
                Side::Caller => &mut booth,
                Side::Callee => &mut quota,
            });
            check(&booth, &quota)
        };
        assert_eq!(
            change(|state| state.maintenance_authority.counter += 1),
            Err(Refusal::MaintenanceAuthority(side))
        );
        assert_eq!(
            change(|state| {
                let token = coin_structure::coin::TokenType::Dust;
                state.balance = state.balance.insert(token, 1);
            }),
            Err(Refusal::Balance(side))
        );
    }
}

#[test]
fn refuses_values_which_do_not_fit_the_certified_plan() {
    let fixture = Fixture::new();
    let refuse = |change: fn(&mut CertifiedPair<'_>), side: Side| {
        let mut pair = fixture.pair();
        change(&mut pair);
        let refusal = pair
            .admit(&fixture.booth(), &address(7), &fixture.quota())
            .unwrap_err();
        assert!(
            matches!(&refusal, Refusal::Certificate(found, _) if *found == side),
            "{refusal}"
        );
    };
    refuse(|pair| pair.callee_cell = "route", Side::Caller);
    refuse(|pair| pair.caller.values.clear(), Side::Caller);
    refuse(|pair| pair.callee.values.clear(), Side::Callee);
    refuse(
        |pair| {
            let stored = json!({"kind": "bytes", "values": vec![7; 32]});
            pair.caller.values.insert("quota".into(), stored);
        },
        Side::Caller,
    );
}

#[test]
fn names_the_contract_and_the_difference() {
    let text = |refusal: Refusal| refusal.to_string();
    assert_eq!(
        text(Refusal::VerifierKey(Side::Callee)),
        "callee differs from the certified pair: verifier key"
    );
    assert_eq!(
        text(Refusal::CalleeAddress),
        "caller differs from the certified pair: stored callee address"
    );
}
