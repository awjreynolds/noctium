use crate::refusal::refused;
use crate::{Db, Plan, create_state, prepare_with_context, profile, shielded};
use base_crypto::fab::AlignedValue;
use base_crypto::hash::HashOutput;
use coin_structure::coin::{Commitment, Nullifier};
use coin_structure::contract::ContractAddress;
use onchain_runtime::context::QueryContext;
use onchain_runtime::ops::Op;
use onchain_runtime::result_mode::ResultModeVerify;
use serde_json::Value as Json;
use serde_json::json;
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;
use transient_crypto::fab::AlignedValueExt;
use transient_crypto::repr::FieldRepr;

const ADDRESS: [u8; 32] = [0; 32];

fn bytes_json(value: &[u8; 32]) -> Json {
    json!({"kind":"bytes", "values":value.iter().copied().map(u64::from).collect::<Vec<_>>()})
}

fn reference(name: &str) -> Json {
    json!({"tag":"reference", "name":name})
}

fn raw_shielded_claim_plan(kind: &str, guarded: bool, duplicate: bool) -> Plan {
    let mut inputs = vec![json!({
        "name":"digest", "type":"Bytes<32>", "visibility":"private"
    })];
    if guarded {
        inputs.push(json!({
            "name":"enabled", "type":"Bool", "visibility":"private"
        }));
    }
    let raw_operation = json!({
        "op":"claimShielded", "kind":kind, "digest":reference("digest")
    });
    let operation = if guarded {
        json!({"op":"guarded", "guard":reference("enabled"), "operation":raw_operation})
    } else {
        raw_operation
    };
    let operations = if duplicate {
        vec![operation.clone(), operation]
    } else {
        vec![operation]
    };
    let mut plan: Plan = serde_json::from_value(json!({
        "schemaVersion":2,
        "entrypoint":"rawClaim",
        "circuit":{
            "sharedBindings":[],
            "inputs":inputs,
            "outputs":[]
        },
        "state":[],
        "operations":operations,
        "reads":[]
    }))
    .unwrap();
    plan.target = Some(profile::NAME.into());
    plan.target_profile = Some(profile::target_json());
    plan
}

#[test]
fn raw_shielded_claims_use_the_words_of_the_circuit() {
    for (kind, digest_byte) in [("nullifier", 6), ("receive", 7), ("spend", 8)] {
        let plan = raw_shielded_claim_plan(kind, false, false);
        let state = create_state(&plan, &BTreeMap::new()).unwrap();
        let context = QueryContext::new(state, ContractAddress(HashOutput(ADDRESS)));
        let digest = [digest_byte; 32];
        let inputs = BTreeMap::from([("digest".into(), bytes_json(&digest))]);
        let execution = prepare_with_context(
            &plan,
            &inputs,
            context,
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .unwrap();

        let next = prepare_with_context(
            &plan,
            &inputs,
            QueryContext::new(
                execution.after.state.clone(),
                ContractAddress(HashOutput(ADDRESS)),
            ),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .unwrap();
        assert_eq!(next.after.effects, execution.after.effects);

        // `tests/RawShieldedClaims.lean` pins the same words for the circuit.
        let slot = match kind {
            "nullifier" => 0,
            "receive" => 1,
            "spend" => 2,
            _ => unreachable!(),
        };
        let mut digest_words = vec![];
        AlignedValue::from(HashOutput(digest)).value_only_field_repr(&mut digest_words);
        let word = |value: u64| Fr::from(value);
        let mut expected = [0x40, 0x80, 1, 1, slot, 0x10, 1, 1, 32].map(word).to_vec();
        expected.extend(digest_words);
        expected.extend([0x10, 0x13, 0, 0x32, 0x32, 0x18, 0x60].map(word));
        expected.push(-word(1));
        expected.extend([0xa2, 0x40].map(word));
        let words = |operation: &Op<ResultModeVerify, Db>| {
            let mut words = vec![];
            operation.field_repr(&mut words);
            words
        };
        let groups: Vec<_> = execution.program.iter().map(words).collect();
        assert!(groups.concat().ends_with(&expected), "{kind}");
        let claim = &groups[groups.len() - shielded::CLAIM_FIELD_COUNTS.len()..];
        assert!(
            claim.iter().map(Vec::len).eq(shielded::CLAIM_FIELD_COUNTS),
            "{kind}"
        );

        match kind {
            "nullifier" => assert!(
                execution
                    .after
                    .effects
                    .claimed_nullifiers
                    .member(&Nullifier(HashOutput(digest)))
            ),
            "receive" => assert!(
                execution
                    .after
                    .effects
                    .claimed_shielded_receives
                    .member(&Commitment(HashOutput(digest)))
            ),
            "spend" => assert!(
                execution
                    .after
                    .effects
                    .claimed_shielded_spends
                    .member(&Commitment(HashOutput(digest)))
            ),
            _ => unreachable!(),
        }
    }
}

#[test]
fn raw_shielded_claims_honor_guards_and_refuse_repeated_digests() {
    for (kind, digest_byte) in [("nullifier", 6), ("receive", 7), ("spend", 8)] {
        for (repeated, enabled) in [(false, false), (false, true), (true, false), (true, true)] {
            let plan = raw_shielded_claim_plan(kind, true, repeated);
            let state = create_state(&plan, &BTreeMap::new()).unwrap();
            let context = QueryContext::new(state, ContractAddress(HashOutput(ADDRESS)));
            let digest = [digest_byte; 32];
            let inputs = BTreeMap::from([
                ("digest".into(), bytes_json(&digest)),
                ("enabled".into(), json!(enabled)),
            ]);
            let result = prepare_with_context(
                &plan,
                &inputs,
                context,
                &ledger::structure::INITIAL_PARAMETERS,
            );
            if repeated && enabled {
                refused(
                    result,
                    "native state transcript rejected (spent nullifier or state mismatch)",
                );
                continue;
            }

            let execution = result.unwrap();
            if !enabled {
                // The circuit skips the fields of each group of a claim that does not run.
                let skipped = shielded::CLAIM_FIELD_COUNTS.map(Some);
                let schedule = &execution.activity_schedule;
                assert!(schedule.ends_with(&skipped), "{kind}: {schedule:?}");
            }
            let effects = execution.after.effects;
            let claims = match kind {
                "nullifier" => effects.claimed_nullifiers.size(),
                "receive" => effects.claimed_shielded_receives.size(),
                "spend" => effects.claimed_shielded_spends.size(),
                _ => unreachable!(),
            };
            assert_eq!(claims, usize::from(enabled));
        }
    }
}
