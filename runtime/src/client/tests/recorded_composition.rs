use super::*;
use serde_json::Value as Json;
use std::{path::Path, sync::LazyLock};

pub(super) static COMPOSITION: LazyLock<RecordedComposition> =
    LazyLock::new(RecordedComposition::read);

/// The composed call of a finished run on the development chain. Every value that a test takes
/// from it agrees with what the node itself reported for the two contracts.
pub(super) struct RecordedComposition {
    pub transaction: Vec<u8>,
    pub caller: String,
    pub callee: String,
    pub receipt: FinalizedReceipt,
}

impl RecordedComposition {
    fn read() -> Self {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../docs/development/independent-composition-receipt.json");
        let record: Json = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        let states = record["secondaryStatesHex"].as_object().unwrap();
        let recorded = Self {
            transaction: decoded(&record["transactionHex"]),
            caller: text(&record["caller"]["address"]),
            callee: text(&record["callee"]["address"]),
            receipt: FinalizedReceipt {
                chain: serde_json::from_value(record["chain"].clone()).unwrap(),
                block_hash: text(&record["blockHash"]),
                height: record["height"].as_u64().unwrap(),
                finalized_hash: text(&record["finalizedHash"]),
                finalized_height: record["finalizedHeight"].as_u64().unwrap(),
                extrinsic_hash: text(&record["extrinsicHash"]),
                extrinsic_index: serde_json::from_value(record["extrinsicIndex"].clone()).unwrap(),
                transaction_id: text(&record["transactionId"]),
                intent_id: text(&record["intentId"]),
                contract_address: text(&record["contractAddress"]),
                event: serde_json::from_value(record["event"].clone()).unwrap(),
                contract_state: decoded(&record["contractStateHex"]),
                secondary_states: states
                    .iter()
                    .map(|(address, state)| (address.clone(), decoded(state)))
                    .collect(),
            },
        };
        recorded.check_against_the_node(&record);
        let height = recorded.receipt.height;
        recorded
            .reference(recorded.policy(), height - 1)
            .unwrap()
            .check_receipt(&recorded.receipt)
            .unwrap();
        recorded
    }

    fn check_against_the_node(&self, record: &Json) {
        let receipt = &self.receipt;
        assert_eq!(receipt.chain.profile, crate::profile::NAME);
        assert_eq!(receipt.chain.genesis, record["network"]["genesis"]);
        assert_eq!(receipt.contract_address, self.caller);
        if receipt.finalized_height == receipt.height {
            assert_eq!(receipt.finalized_hash, receipt.block_hash);
        }
        let calls: Vec<_> = record["transactions"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|transaction| transaction["event"] == "ContractCall")
            .collect();
        assert_eq!(calls.len(), 2);
        for (call, (role, address, state)) in calls.into_iter().zip([
            ("caller", &self.caller, &receipt.contract_state),
            (
                "callee",
                &self.callee,
                &receipt.secondary_states[&self.callee],
            ),
        ]) {
            let expected = serde_json::json!({
                "event": "ContractCall",
                "outcome": "TxApplied",
                "height": receipt.height,
                "blockHash": receipt.block_hash,
                "extrinsicIndex": receipt.extrinsic_index,
                "extrinsicHash": receipt.extrinsic_hash,
                "transactionId": receipt.transaction_id,
                "contractAddress": address,
                "stateBytes": state.len(),
                "stateSha256": hash(state),
            });
            assert_eq!(*call, expected, "{role}");
            assert_eq!(record[role]["stateSha256"], expected["stateSha256"]);
        }
    }

    pub fn policy(&self) -> NetworkPolicy {
        let chain = self.receipt.chain.clone();
        NetworkPolicy {
            network_id: chain.network_id,
            genesis: chain.genesis,
            spec_version: chain.spec_version,
            transaction_version: chain.transaction_version,
            profile: chain.profile,
            max_dust: 10u128.pow(18),
        }
    }

    pub fn reference(
        &self,
        policy: NetworkPolicy,
        after: u64,
    ) -> Result<PublicTransactionReference> {
        let [caller, callee] = [&self.caller, &self.callee].map(|text| hex::decode(text).unwrap());
        PublicTransactionReference::from_composed_calls(
            policy,
            &self.transaction,
            after,
            [
                (&caller, b"claim", &self.receipt.contract_state),
                (
                    &callee,
                    b"advance",
                    &self.receipt.secondary_states[&self.callee],
                ),
            ],
        )
    }
}

fn text(value: &Json) -> String {
    value.as_str().unwrap().into()
}

fn decoded(value: &Json) -> Vec<u8> {
    hex::decode(text(value)).unwrap()
}
