use crate::Db;
use anyhow::{Result, anyhow};
use coin_structure::coin::NIGHT;
use ledger::{
    construct::{
        PreTranscript, TransactionShape, TranscriptPair, partition_transcripts_with_tx_shape,
    },
    structure::{LedgerParameters, Signature, UnshieldedOffer},
};

pub(crate) type UserOffer = UnshieldedOffer<Signature, Db>;

pub(crate) fn split_calls(
    calls: &[PreTranscript<Db>],
    user_offer: Option<&UserOffer>,
    parameters: &LedgerParameters,
) -> Result<Vec<TranscriptPair<Db>>> {
    let mut shape = TransactionShape::for_calls(calls, parameters).map_err(|error| {
        anyhow!("{error}").context("a call failed while its transaction was sized")
    })?;
    count_relayed_coins(&mut shape);
    if let Some(offer) = user_offer {
        count_offer(&mut shape, offer);
    }
    partition_transcripts_with_tx_shape(calls, parameters, &shape)
        .map_err(|error| anyhow!("{error}").context("the ledger could not split the calls"))
}

fn count_relayed_coins(shape: &mut TransactionShape) {
    let relayed = shape.zswap_inputs.min(shape.zswap_outputs);
    shape.zswap_inputs -= relayed;
    shape.zswap_outputs -= relayed;
    shape.zswap_transients += relayed;
}

fn count_offer(shape: &mut TransactionShape, offer: &UserOffer) {
    shape.night_spends = offer
        .inputs
        .iter()
        .filter(|spend| spend.type_ == NIGHT)
        .count();
    shape.non_night_unshielded_spends = offer.inputs.len() - shape.night_spends;
    shape.night_outputs = offer
        .outputs
        .iter()
        .filter(|output| output.type_ == NIGHT)
        .count();
    shape.non_night_unshielded_outputs = offer.outputs.len() - shape.night_outputs;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        Plan,
        assembly::{prepare_call_for_ready_state, prepare_operation_map_deployment_target},
        funding::{CONTRACT_SEGMENT, FUNDING_SEGMENT, SealedTransaction, one_intent},
        unshielded_caller::{
            SnapshotUnshieldedSpendScope, check_snapshot_spend, tests::snapshot_with,
        },
        zkir::IrSource,
    };
    use base_crypto::{
        cost_model::CostDuration, fab::AlignedValue, hash::HashOutput, time::Timestamp,
    };
    use coin_structure::{
        coin::{UnshieldedTokenType, UserAddress},
        contract::ContractAddress,
    };
    use ledger::{
        dust::{DUST_SPEND_PROOF_SIZE, DustActions, DustCommitment, DustNullifier, DustSpend},
        error::FeeCalculationError,
        structure::{
            ContractAction, ContractCall, INITIAL_PARAMETERS, Intent, IntentHash, ProofVersioned,
            SignatureVerifyingKey, UtxoOutput, UtxoSpend,
        },
    };
    use onchain_runtime::{
        context::QueryContext,
        ops::Op,
        state::{ChargedState, ContractOperation, EntryPointBuf, StateValue},
    };
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use serde_json::json;
    use std::{
        collections::BTreeMap,
        fs,
        path::{Path, PathBuf},
    };
    use storage::arena::Sp;
    use transient_crypto::{curve::Fr, proofs::Proof};

    const SMALLEST_CALL_PROOF: usize = 2_912;
    const OTHER_TOKEN: UnshieldedTokenType = UnshieldedTokenType(HashOutput([7; 32]));

    fn call_with_writes(writes: usize) -> [PreTranscript<Db>; 1] {
        [call_of(ContractAddress::default(), writes)]
    }

    fn call_of(address: ContractAddress, writes: usize) -> PreTranscript<Db> {
        let cell = |value: u8| StateValue::from(AlignedValue::from(value));
        let state = ChargedState::new(StateValue::Array(vec![cell(0)].into()));
        let program = (0..=u8::MAX)
            .cycle()
            .take(writes)
            .flat_map(|value| {
                [
                    Op::Push {
                        storage: false,
                        value: cell(0).try_into_checked().unwrap(),
                    },
                    Op::Push {
                        storage: true,
                        value: cell(value).try_into_checked().unwrap(),
                    },
                    Op::Ins {
                        cached: false,
                        n: 1,
                    },
                ]
            })
            .collect();
        PreTranscript {
            context: QueryContext::new(state, address),
            program,
            comm_comm: Some(Fr::from(1u64)),
        }
    }

    fn returned_spends(tokens: &[UnshieldedTokenType]) -> UserOffer {
        let mut inputs: Vec<_> = (1u8..)
            .zip(tokens)
            .map(|(number, token)| UtxoSpend {
                value: 1_000,
                owner: SignatureVerifyingKey::default(),
                type_: *token,
                intent_hash: IntentHash(HashOutput([number; 32])),
                output_no: 0,
            })
            .collect();
        inputs.sort();
        let outputs: Vec<_> = inputs
            .iter()
            .map(|spend| UtxoOutput {
                value: spend.value,
                owner: UserAddress::from(spend.owner.clone()),
                type_: spend.type_,
            })
            .collect();
        UnshieldedOffer {
            inputs: inputs.into(),
            outputs: outputs.into(),
            signatures: vec![Signature::default(); tokens.len()].into(),
        }
    }

    fn finished(splits: Vec<TranscriptPair<Db>>, offer: &UserOffer) -> SealedTransaction {
        let mut rng = StdRng::seed_from_u64(3);
        let ttl = Timestamp::from_secs(2_000_000_000);
        let calls: Vec<_> = (0u8..)
            .zip(splits)
            .map(|(number, (guaranteed, fallible))| {
                ContractAction::Call(Sp::new(ContractCall {
                    address: ContractAddress(HashOutput([number; 32])),
                    entry_point: EntryPointBuf(b"observe".to_vec()),
                    guaranteed_transcript: guaranteed.map(Sp::new),
                    fallible_transcript: fallible.map(Sp::new),
                    communication_commitment: Fr::from(1u64),
                    proof: ProofVersioned::V4(Proof::from_bytes(vec![0; SMALLEST_CALL_PROOF])),
                }))
            })
            .collect();
        let contract = Intent {
            actions: calls.into(),
            guaranteed_unshielded_offer: (!offer.inputs.is_empty()).then(|| Sp::new(offer.clone())),
            fallible_unshielded_offer: None,
            dust_actions: None,
            binding_commitment: rng.r#gen(),
            ttl,
        };
        let spend = DustSpend {
            v_fee: 1,
            old_nullifier: DustNullifier(Fr::from(1u64)),
            new_commitment: DustCommitment(Fr::from(2u64)),
            proof: Proof::from_bytes(vec![0; DUST_SPEND_PROOF_SIZE]),
        };
        let fee = Intent {
            actions: vec![].into(),
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            dust_actions: Some(Sp::new(DustActions {
                spends: vec![spend].into(),
                registrations: vec![].into(),
                ctime: ttl,
            })),
            binding_commitment: rng.r#gen(),
            ttl,
        };
        one_intent("undeployed", CONTRACT_SEGMENT, contract)
            .merge(&one_intent("undeployed", FUNDING_SEGMENT, fee))
            .unwrap()
            .seal(rng)
    }

    fn time_over_the_limit(
        transaction: &SealedTransaction,
        parameters: &LedgerParameters,
    ) -> Option<CostDuration> {
        match transaction.cost(parameters, true) {
            Ok(_) => None,
            Err(FeeCalculationError::OutsideTimeToDismiss {
                time_to_dismiss, ..
            }) => Some(time_to_dismiss),
            Err(error) => panic!("the ledger could not price the transaction: {error}"),
        }
    }

    fn passes_the_cost_check(transaction: &SealedTransaction) -> bool {
        time_over_the_limit(transaction, &INITIAL_PARAMETERS).is_none()
    }

    fn parameters_with_limit(limit: CostDuration) -> LedgerParameters {
        let mut parameters = INITIAL_PARAMETERS;
        parameters.limits.time_to_dismiss_per_byte = CostDuration::ZERO;
        parameters.limits.min_time_to_dismiss = limit;
        parameters
    }

    fn only(mut splits: Vec<TranscriptPair<Db>>) -> TranscriptPair<Db> {
        assert_eq!(splits.len(), 1);
        splits.remove(0)
    }

    #[test]
    fn a_call_that_a_user_pays_for_never_costs_more_than_the_ledger_allows() {
        let offer = returned_spends(&[NIGHT]);
        let mut refused_without_the_offer = false;
        for writes in 1..=40 {
            let calls = call_with_writes(writes);
            let counted = only(split_calls(&calls, Some(&offer), &INITIAL_PARAMETERS).unwrap());
            assert!(
                passes_the_cost_check(&finished(vec![counted], &offer)),
                "{writes} writes"
            );
            let left_out = only(split_calls(&calls, None, &INITIAL_PARAMETERS).unwrap());
            refused_without_the_offer |= !passes_the_cost_check(&finished(vec![left_out], &offer));
        }
        assert!(
            refused_without_the_offer,
            "the offer never needed to be counted"
        );
    }

    #[test]
    fn a_second_night_input_costs_more_than_the_ledger_allows() {
        let offer = returned_spends(&[NIGHT, NIGHT]);
        let split =
            only(split_calls(&call_with_writes(1), Some(&offer), &INITIAL_PARAMETERS).unwrap());
        assert!(
            split.0.is_none(),
            "nothing more can leave the guaranteed part"
        );
        assert!(!passes_the_cost_check(&finished(vec![split], &offer)));
    }

    #[test]
    fn a_call_that_fits_stays_in_the_guaranteed_part() {
        let offer = returned_spends(&[NIGHT]);
        let (guaranteed, fallible) =
            only(split_calls(&call_with_writes(1), Some(&offer), &INITIAL_PARAMETERS).unwrap());
        assert!(guaranteed.is_some() && fallible.is_none());
    }

    fn sources_that_name(text: &str, folder: &Path) -> Vec<PathBuf> {
        let mut found = Vec::new();
        for entry in fs::read_dir(folder).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                found.extend(sources_that_name(text, &path));
            } else if fs::read_to_string(&path).unwrap().contains(text) {
                found.push(path);
            }
        }
        found
    }

    #[test]
    fn every_other_source_splits_calls_through_this_module() {
        let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        assert_eq!(
            sources_that_name("partition_transcripts", &sources),
            [sources.join("transaction_shape.rs")]
        );
    }

    #[test]
    fn night_and_other_tokens_are_counted_apart() {
        let calls = call_with_writes(1);
        let mut shape = TransactionShape::for_calls(&calls, &INITIAL_PARAMETERS).unwrap();
        count_offer(
            &mut shape,
            &returned_spends(&[NIGHT, OTHER_TOKEN, NIGHT, OTHER_TOKEN, OTHER_TOKEN]),
        );
        assert_eq!((shape.night_spends, shape.night_outputs), (2, 2));
        assert_eq!(
            (
                shape.non_night_unshielded_spends,
                shape.non_night_unshielded_outputs
            ),
            (3, 3)
        );
        assert_eq!((shape.intents, shape.dust_spends), (2, 1));
    }

    fn prepare_observe_paid_by(
        scope: &SnapshotUnshieldedSpendScope<'_>,
        parameters: &LedgerParameters,
    ) -> (TranscriptPair<Db>, TranscriptPair<Db>) {
        let plan: Plan = serde_json::from_slice(include_bytes!(
            "../tests/fixtures/user-caller/NativeUserCaller.observe.impact.json"
        ))
        .unwrap();
        let circuit = IrSource::load(
            &include_bytes!("../tests/fixtures/user-caller/NativeUserCaller.observe.zkir")[..],
        )
        .unwrap();
        let state = BTreeMap::from([(
            "observedUser".into(),
            json!({"kind": "bytes", "values": vec![0u8; 32]}),
        )]);
        let operation = ContractOperation::new(None, None);
        let ttl = 2_000_000_000;
        let mut rng = StdRng::seed_from_u64(5);
        let target = prepare_operation_map_deployment_target(
            &plan,
            "NativeUserCaller",
            &state,
            &["observe".into()],
            vec![("observe".into(), operation.clone())],
            ttl,
            &mut rng,
        )
        .unwrap();
        let ready = target.ready_state().unwrap();
        let config = serde_json::from_value(json!({"inputs": {}, "state": state})).unwrap();
        let (intent, _, execution) = prepare_call_for_ready_state(
            &plan,
            "NativeUserCaller",
            "observe",
            &config,
            parameters,
            operation,
            &circuit,
            ttl,
            &target,
            &ready,
            &ready,
            None,
            Some(scope),
            &mut rng,
        )
        .unwrap();
        let Some(ContractAction::Call(call)) = intent.actions.get(0) else {
            panic!("the intent holds no call");
        };
        let built = (
            call.guaranteed_transcript.as_deref().cloned(),
            call.fallible_transcript.as_deref().cloned(),
        );
        (built, (execution.guaranteed, execution.fallible))
    }

    #[test]
    fn a_prepared_user_call_counts_its_coin_wherever_it_is_split() {
        let spend = returned_spends(&[NIGHT]).inputs.get(0).unwrap().clone();
        let snapshot = snapshot_with(std::slice::from_ref(&spend));
        let scope = check_snapshot_spend(&snapshot, &spend).unwrap();
        let offer = scope.guaranteed_offer();

        let (built, executed) = prepare_observe_paid_by(&scope, &INITIAL_PARAMETERS);
        assert!(built.0.is_some() && built.1.is_none());
        assert_eq!(built, executed);
        let before_the_fee = finished(vec![built], &offer);
        assert!(passes_the_cost_check(&before_the_fee));

        let time = time_over_the_limit(&before_the_fee, &parameters_with_limit(CostDuration::ZERO))
            .unwrap();
        let too_low = parameters_with_limit(time - CostDuration::from_picoseconds(1));
        assert_eq!(time_over_the_limit(&before_the_fee, &too_low), Some(time));

        let (built, executed) = prepare_observe_paid_by(&scope, &too_low);
        assert!(built.0.is_none() && built.1.is_some(), "the built call");
        assert!(
            executed.0.is_none() && executed.1.is_some(),
            "the executed call"
        );
        assert_eq!(
            time_over_the_limit(&finished(vec![built], &offer), &too_low),
            None
        );
    }

    #[cfg(feature = "localnet")]
    mod shielded_coins {
        use super::*;
        use crate::{
            ShieldedClaimKind::{self, Nullifier as Spent, Receive, Spend},
            shielded::claim_ops,
        };
        use coin_structure::coin::{Commitment, Nullifier};
        use ledger::structure::Transaction;
        use std::sync::Arc;
        use transient_crypto::commitment::Pedersen;
        use zswap::{INPUT_PROOF_SIZE, Input, OUTPUT_PROOF_SIZE, Offer, Output, Transient};

        #[derive(Clone, Copy, Debug)]
        struct Shape {
            calls: u8,
            relayed: u8,
            inputs: u8,
            outputs: u8,
        }

        const fn one_call(relayed: u8, inputs: u8, outputs: u8) -> Shape {
            Shape {
                calls: 1,
                relayed,
                inputs,
                outputs,
            }
        }

        const TWO_CALLS_RELAY: Shape = Shape {
            calls: 2,
            ..one_call(1, 0, 1)
        };
        const MINT_WITH_CHANGE: Shape = one_call(1, 0, 2);
        const MINT_AND_MERGE: Shape = one_call(1, 1, 1);
        const SPEND_AND_PAY: Shape = one_call(0, 1, 1);
        const SPEND_WITH_CHANGE: Shape = one_call(0, 1, 2);
        const SHAPES: [Shape; 9] = [
            one_call(1, 0, 0),
            one_call(2, 0, 0),
            one_call(3, 0, 1),
            one_call(4, 0, 0),
            TWO_CALLS_RELAY,
            MINT_WITH_CHANGE,
            MINT_AND_MERGE,
            SPEND_AND_PAY,
            SPEND_WITH_CHANGE,
        ];

        impl Shape {
            fn calls_that_claim_the_coins(self, writes: usize) -> Vec<PreTranscript<Db>> {
                let mut calls: Vec<_> = (0..self.calls)
                    .map(|number| call_of(ContractAddress(HashOutput([number; 32])), writes))
                    .collect();
                let first = 0;
                let last = calls.len() - 1;
                let mut claim = |call: usize, kind: ShieldedClaimKind, coin: u8| {
                    calls[call]
                        .program
                        .extend(claim_ops(kind, HashOutput([coin; 32])));
                };
                for coin in 0..self.relayed {
                    claim(first, Spend, coin);
                    claim(last, Receive, coin);
                    claim(last, Spent, coin);
                }
                for coin in self.relayed..self.relayed + self.inputs {
                    claim(last, Spent, coin);
                }
                for coin in self.relayed..self.relayed + self.outputs {
                    claim(last, Spend, coin);
                }
                calls
            }

            fn split(self, writes: usize) -> Vec<TranscriptPair<Db>> {
                let calls = self.calls_that_claim_the_coins(writes);
                split_calls(&calls, None, &INITIAL_PARAMETERS).unwrap()
            }

            fn split_with_the_counts_written_out(self, writes: usize) -> Vec<TranscriptPair<Db>> {
                let calls = self.calls_that_claim_the_coins(writes);
                let mut shape = TransactionShape::for_calls(&calls, &INITIAL_PARAMETERS).unwrap();
                shape.zswap_transients = self.relayed.into();
                shape.zswap_inputs = self.inputs.into();
                shape.zswap_outputs = self.outputs.into();
                partition_transcripts_with_tx_shape(&calls, &INITIAL_PARAMETERS, &shape).unwrap()
            }

            fn most_guaranteed_writes(
                self,
                split: fn(Self, usize) -> Vec<TranscriptPair<Db>>,
            ) -> usize {
                let stays_guaranteed = |writes| {
                    let splits = split(self, writes);
                    splits.iter().all(|(guaranteed, _)| guaranteed.is_some())
                };
                let (mut fits, mut too_many) = (1, 800);
                assert!(stays_guaranteed(fits) && !stays_guaranteed(too_many));
                while too_many - fits > 1 {
                    let middle = usize::midpoint(fits, too_many);
                    if stays_guaranteed(middle) {
                        fits = middle;
                    } else {
                        too_many = middle;
                    }
                }
                fits
            }

            fn offer(self) -> Offer<Proof, Db> {
                let input_proof = Arc::new(Proof::from_bytes(vec![0; INPUT_PROOF_SIZE]));
                let output_proof = Arc::new(Proof::from_bytes(vec![0; OUTPUT_PROOF_SIZE]));
                let owner = Some(Sp::new(ContractAddress::default()));
                let relayed: Vec<_> = (0..self.relayed)
                    .map(|number| Transient {
                        nullifier: Nullifier(HashOutput([number; 32])),
                        coin_com: Commitment(HashOutput([number; 32])),
                        value_commitment_input: Pedersen::default(),
                        value_commitment_output: Pedersen::default(),
                        contract_address: owner.clone(),
                        ciphertext: None,
                        proof_input: input_proof.clone(),
                        proof_output: output_proof.clone(),
                    })
                    .collect();
                let inputs: Vec<_> = (0..self.inputs)
                    .map(|number| Input {
                        nullifier: Nullifier(HashOutput([self.relayed + number; 32])),
                        value_commitment: Pedersen::default(),
                        contract_address: owner.clone(),
                        merkle_tree_root: Default::default(),
                        proof: input_proof.clone(),
                    })
                    .collect();
                let outputs: Vec<_> = (0..self.outputs)
                    .map(|number| Output {
                        coin_com: Commitment(HashOutput([self.relayed + number; 32])),
                        value_commitment: Pedersen::default(),
                        contract_address: None,
                        ciphertext: None,
                        proof: output_proof.clone(),
                    })
                    .collect();
                Offer {
                    inputs: inputs.into(),
                    outputs: outputs.into(),
                    transient: relayed.into(),
                    deltas: vec![].into(),
                }
            }

            fn passes_the_cost_check(self, splits: Vec<TranscriptPair<Db>>) -> bool {
                let transaction = finished(splits, &returned_spends(&[]));
                let Transaction::Standard(mut standard) = transaction else {
                    panic!("a call needs a standard transaction");
                };
                standard.guaranteed_coins = Some(Sp::new(self.offer()));
                passes_the_cost_check(&Transaction::Standard(standard))
            }
        }

        #[test]
        fn the_cost_check_allows_the_largest_calls_that_the_count_keeps_before_the_fee() {
            for shape in SHAPES {
                let most = shape.most_guaranteed_writes(Shape::split);
                assert!(
                    shape.passes_the_cost_check(shape.split(most)),
                    "{shape:?} at {most} writes"
                );
            }
        }

        #[test]
        fn a_relayed_coin_leaves_as_much_room_as_one_transient() {
            for shape in SHAPES.into_iter().filter(|shape| shape.inputs == 0) {
                assert_eq!(
                    shape.most_guaranteed_writes(Shape::split),
                    shape.most_guaranteed_writes(Shape::split_with_the_counts_written_out),
                    "{shape:?}"
                );
            }
        }

        #[test]
        fn a_separate_input_and_output_count_as_one_relayed_coin_and_leave_no_more_room() {
            let limits = [MINT_AND_MERGE, SPEND_AND_PAY, SPEND_WITH_CHANGE].map(|shape| {
                (
                    shape.most_guaranteed_writes(Shape::split),
                    shape.most_guaranteed_writes(Shape::split_with_the_counts_written_out),
                )
            });
            assert_eq!(limits, [(351, 351), (220, 221), (293, 293)]);
            for (counted_as_relayed, counted_apart) in limits {
                assert!(counted_as_relayed <= counted_apart);
            }
        }

        #[test]
        fn the_cost_check_refuses_calls_that_are_split_for_an_output_too_many() {
            for shape in SHAPES {
                let larger = Shape {
                    outputs: shape.outputs + 1,
                    ..shape
                };
                let most = larger.most_guaranteed_writes(Shape::split);
                assert!(
                    !shape.passes_the_cost_check(larger.split(most)),
                    "{shape:?} at {most} writes"
                );
            }
        }
    }
}
