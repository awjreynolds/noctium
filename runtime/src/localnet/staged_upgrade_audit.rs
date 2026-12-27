mod staged_upgrade_audit {
    use super::super::{
        DEVELOPMENT_GENESIS, Json, NetworkPolicy, Node, ReplayTransaction, hash_text, hex_bytes,
        json, native_decode,
    };
    use crate::{
        artifacts,
        client::{ContractEvent, PublicTransactionReference},
        funding::SealedTransaction,
    };
    use anyhow::{Context, ensure};
    use blake2::{Blake2b, Digest, digest::consts::U32};
    use ledger::structure::{ContractAction, Transaction};
    use std::time::Duration;

    #[derive(Debug, Eq, PartialEq)]
    struct MaintenanceInclusion {
        height: u64,
        index: usize,
        transaction_id: String,
        extrinsic_hash: String,
    }

    fn check_inventory(
        found: &[MaintenanceInclusion],
        expected: &[MaintenanceInclusion],
    ) -> anyhow::Result<()> {
        ensure!(
            found == expected,
            "maintenance inclusions differ from the two staged receipts: expected {expected:?}, found {found:?}"
        );
        Ok(())
    }

    fn block_hash(node: &Node, height: u64) -> anyhow::Result<String> {
        Ok(hash_text(
            &node.rpc.call("chain_getBlockHash", json!([height]))?,
        )?)
    }

    fn header_height(header: &Json) -> anyhow::Result<u64> {
        let number = header["number"].as_str().context("block number")?;
        Ok(u64::from_str_radix(
            number.strip_prefix("0x").context("block number prefix")?,
            16,
        )?)
    }

    fn inventory(
        node: &Node,
        address: &str,
        start_height: u64,
        tip_height: u64,
        tip_hash: &str,
    ) -> anyhow::Result<Vec<MaintenanceInclusion>> {
        let mut found = Vec::new();
        let mut previous = block_hash(node, start_height)?;
        for height in (start_height + 1)..=tip_height {
            let hash = block_hash(node, height)?;
            let data = node
                .rpc
                .call("chain_getBlock", json!([format!("0x{hash}")]))?;
            let block = &data["block"];
            ensure!(
                header_height(&block["header"])? == height
                    && hash_text(&block["header"]["parentHash"])? == previous,
                "maintenance inventory crossed noncanonical history"
            );
            let extrinsics = block["extrinsics"].as_array().context("block extrinsics")?;
            for (index, raw) in extrinsics.iter().enumerate() {
                let (_, transactions) =
                    node.transactions(std::slice::from_ref(raw), None, false)?;
                let [ReplayTransaction::Native(native)] = transactions.as_slice() else {
                    continue;
                };
                let native: SealedTransaction = native_decode(native)?;
                let Transaction::Standard(standard) = &native else {
                    continue;
                };
                for intent in standard.intents.iter() {
                    for action in intent.1.actions.iter_deref() {
                        if let ContractAction::Maintain(update) = action
                            && hex::encode(update.address.0.0) == address
                        {
                            found.push(MaintenanceInclusion {
                                height,
                                index,
                                transaction_id: hex::encode(native.transaction_hash().0.0),
                                extrinsic_hash: hex::encode(Blake2b::<U32>::digest(hex_bytes(
                                    raw,
                                )?)),
                            });
                        }
                    }
                }
            }
            previous = hash;
        }
        ensure!(
            previous == tip_hash,
            "maintenance inventory missed the finalized head"
        );
        Ok(found)
    }

    pub(super) fn audit_staged_upgrade(
        endpoint: &str,
        start_height: u64,
        rows: &[Json],
        stages: &[ContractEvent],
    ) -> anyhow::Result<()> {
        ensure!(rows.len() == stages.len(), "unexpected staged receipt count");
        let address = rows[0]["contractAddress"]
            .as_str()
            .context("contract address")?;
        let node = Node::connect(
            endpoint,
            NetworkPolicy {
                network_id: "undeployed".into(),
                genesis: DEVELOPMENT_GENESIS.into(),
                spec_version: 3_000_000,
                transaction_version: 4,
                profile: crate::profile::NAME.into(),
                max_dust: 10u128.pow(22),
            },
            Duration::from_secs(30),
            64 << 20,
            100_000,
        )?;
        let tip = hash_text(&node.rpc.call("chain_getFinalizedHead", json!([]))?)?;
        let header = node
            .rpc
            .call("chain_getHeader", json!([format!("0x{tip}")]))?;
        let tip_height = header_height(&header)?;
        ensure!(
            start_height < tip_height && tip_height - start_height <= node.max_replay_blocks,
            "invalid staged audit window"
        );

        let mut previous = start_height;
        let mut expected = Vec::new();
        for (row, &event) in rows.iter().zip(stages) {
            let height = row["height"]
                .as_str()
                .context("inclusion height")?
                .parse::<u64>()?;
            let finalized = row["finalizedHeight"]
                .as_str()
                .context("finalized height")?
                .parse::<u64>()?;
            ensure!(
                previous < height && height <= finalized && finalized <= tip_height,
                "staged receipt order"
            );
            previous = finalized;
            let hash = block_hash(&node, height)?;
            ensure!(
                row["blockHash"] == hash && row["finalizedHash"] == block_hash(&node, finalized)?,
                "staged receipt blocks differ from the canonical chain"
            );
            let index =
                usize::try_from(row["extrinsicIndex"].as_u64().context("extrinsic index")?)?;
            let data = node
                .rpc
                .call("chain_getBlock", json!([format!("0x{hash}")]))?;
            let raw = data["block"]["extrinsics"]
                .get(index)
                .context("missing staged extrinsic")?;
            let (_, transactions) = node.transactions(std::slice::from_ref(raw), None, false)?;
            let [ReplayTransaction::Native(native)] = transactions.as_slice() else {
                anyhow::bail!("expected one staged native transaction");
            };
            ensure!(
                node.metadata.extrinsic(native)? == hex_bytes(raw)?,
                "noncanonical staged extrinsic"
            );
            let state = hex_bytes(&row["contractStateHex"])?;
            ensure!(
                row["contractStateBytes"] == state.len()
                    && row["contractStateSha256"] == artifacts::digest(&state),
                "inconsistent staged contract state"
            );
            // Use the start of the entire run so the observer also rejects a copy in an earlier block.
            let reference = PublicTransactionReference::from_bytes(
                node.policy.clone(),
                native,
                start_height,
                &state,
            )?;
            let seen = node
                .observe_public_reference(&reference)?
                .context("staged transaction missing from finalized history")?;
            ensure!(
                seen.event == event
                    && row["event"] == json!(event)
                    && seen.contract_address == address
                    && row["contractAddress"] == address
                    && row["transactionId"] == seen.transaction_id
                    && row["extrinsicHash"] == seen.extrinsic_hash
                    && seen.height == height
                    && seen.block_hash == hash
                    && seen.extrinsic_index as usize == index
                    && seen.finalized_height >= tip_height,
                "staged receipt differs from cold observation"
            );
            if event == ContractEvent::Maintain {
                expected.push(MaintenanceInclusion {
                    height,
                    index,
                    transaction_id: seen.transaction_id,
                    extrinsic_hash: seen.extrinsic_hash,
                });
            }
        }
        let found = inventory(&node, address, start_height, tip_height, &tip)?;
        check_inventory(&found, &expected)
    }

    #[cfg(test)]
    mod tests {
        use crate::refusal::refused;
        use super::{MaintenanceInclusion, check_inventory};

        fn staged_inclusions() -> [MaintenanceInclusion; 2] {
            [
                MaintenanceInclusion {
                    height: 7,
                    index: 2,
                    transaction_id: "first transaction".into(),
                    extrinsic_hash: "first extrinsic".into(),
                },
                MaintenanceInclusion {
                    height: 12,
                    index: 3,
                    transaction_id: "second transaction".into(),
                    extrinsic_hash: "second extrinsic".into(),
                },
            ]
        }

        #[test]
        fn accepts_exact_maintenance_inventory() {
            check_inventory(&staged_inclusions(), &staged_inclusions()).unwrap();
        }

        #[test]
        fn rejects_extra_maintenance_inclusion() {
            let [first, second] = staged_inclusions();
            let extra = MaintenanceInclusion {
                height: 15,
                index: 2,
                transaction_id: "extra transaction".into(),
                extrinsic_hash: "extra extrinsic".into(),
            };
            refused(
                check_inventory(&[first, second, extra], &staged_inclusions()),
                "maintenance inclusions differ from the two staged receipts",
            );
        }

        #[test]
        fn rejects_duplicate_maintenance_inclusion() {
            let [first, second] = staged_inclusions();
            let [duplicate, _] = staged_inclusions();
            refused(
                check_inventory(&[first, duplicate, second], &staged_inclusions()),
                "maintenance inclusions differ from the two staged receipts",
            );
        }

        #[test]
        fn rejects_missing_maintenance_inclusion() {
            let [first, _] = staged_inclusions();
            refused(
                check_inventory(&[first], &staged_inclusions()),
                "maintenance inclusions differ from the two staged receipts",
            );
        }

        #[test]
        fn rejects_changed_maintenance_extrinsic_index() {
            let mut found = staged_inclusions();
            found[1].index += 1;
            refused(
                check_inventory(&found, &staged_inclusions()),
                "maintenance inclusions differ from the two staged receipts",
            );
        }

        #[test]
        fn rejects_reordered_maintenance_inclusions() {
            let [first, second] = staged_inclusions();
            refused(
                check_inventory(&[second, first], &staged_inclusions()),
                "maintenance inclusions differ from the two staged receipts",
            );
        }
    }
}
