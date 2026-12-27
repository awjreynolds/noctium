//! Bounded browser host replies. The native driver owns transaction and receipt validation.
use crate::{
    client::{
        self, Absence, BoundTransaction, CasReceipt, ChainIdentity, FinalizedReceipt, Inclusion,
        JournalIdentity, NetworkPolicy, Observation, ObservationReport, OutcomeEvidence,
        PartialReceipt, PublicTransactionReference, Snapshot, StoreAcknowledgement, StoredRecord,
        Submission,
    },
    witness_execution::{Error, Result, WitnessClientReply},
};
use serde::{Deserialize, Serialize};
use serialize::{Deserializable, Serializable, Tagged, tagged_deserialize, tagged_serialize};
use std::collections::BTreeMap;
use zeroize::Zeroizing;

const MAX_TRANSACTION: usize = 4 * 1024 * 1024;
const MAX_CONTRACT_STATE: usize = crate::native_ffi::MAX_CONTRACT_STATE_BYTES;
const MAX_LEDGER_STATE: usize = 32 * 1024 * 1024;
const MAX_BLOCK_CONTEXT: usize = 4096;
const MAX_BOOTSTRAP_KEY: usize = 1024;
const MAX_RECORD: usize = 32 * 1024 * 1024;
pub const MAX_REPLY_BYTES: usize = 2 * MAX_RECORD + 1024 * 1024;

fn invalid() -> Error {
    Error::Client(client::Error::InvalidTransaction)
}

fn decimal(input: &str) -> Result<u64> {
    input
        .parse::<u64>()
        .ok()
        .filter(|value| value.to_string() == input)
        .ok_or_else(invalid)
}

fn hex_bytes(input: &str, max: usize) -> Result<Zeroizing<Vec<u8>>> {
    if input.len() > max * 2 {
        return Err(Error::ResourceLimit);
    }
    if input.is_empty()
        || !input
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return Err(invalid());
    }
    hex::decode(input)
        .map(Zeroizing::new)
        .map_err(|_| invalid())
}

fn read_tagged<T: Deserializable + Tagged>(input: &str, max: usize) -> Result<T> {
    let bytes = hex_bytes(input, max)?;
    let mut remaining = bytes.as_slice();
    let value = tagged_deserialize(&mut remaining).map_err(|_| invalid())?;
    if !remaining.is_empty() {
        return Err(invalid());
    }
    Ok(value)
}

fn write_tagged<T: Serializable + Tagged>(value: &T, max: usize) -> Result<String> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes).map_err(|_| invalid())?;
    if bytes.len() > max {
        return Err(Error::ResourceLimit);
    }
    Ok(hex::encode(bytes))
}

/// Read the public key fixed at staged deployment, as canonical lowercase hex of its
/// tagged encoding.
pub fn decode_bootstrap_key(key_hex: &str) -> Result<base_crypto::schnorr::VerifyingKey> {
    read_tagged(key_hex, MAX_BOOTSTRAP_KEY)
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SnapshotWire {
    chain: ChainIdentity,
    finalized_hash: String,
    height: String,
    state: String,
    block: String,
}

pub fn encode_snapshot(snapshot: &Snapshot) -> Result<SnapshotWire> {
    Ok(SnapshotWire {
        chain: snapshot.chain.clone(),
        finalized_hash: snapshot.finalized_hash.clone(),
        height: snapshot.height.to_string(),
        state: write_tagged(&snapshot.state, MAX_LEDGER_STATE)?,
        block: write_tagged(&snapshot.block, MAX_BLOCK_CONTEXT)?,
    })
}

impl SnapshotWire {
    fn into_snapshot(self) -> Result<Snapshot> {
        Ok(Snapshot {
            chain: self.chain,
            finalized_hash: self.finalized_hash,
            height: decimal(&self.height)?,
            state: read_tagged(&self.state, MAX_LEDGER_STATE)?,
            block: read_tagged(&self.block, MAX_BLOCK_CONTEXT)?,
        })
    }
}

/// Read-only transport binding. Broadcast requires a separately authorized provider.
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TransactionRequest {
    transaction: String,
    after_height: String,
    expected_state: String,
}

pub fn transaction_request(transaction: &BoundTransaction) -> TransactionRequest {
    TransactionRequest {
        transaction: hex::encode(transaction.bytes()),
        after_height: transaction.after_height().to_string(),
        expected_state: hex::encode(transaction.expected_state()),
    }
}

impl TransactionRequest {
    pub fn reference(&self, policy: &NetworkPolicy) -> Result<PublicTransactionReference> {
        PublicTransactionReference::from_bytes(
            policy.clone(),
            &self.bytes()?,
            decimal(&self.after_height)?,
            &hex_bytes(&self.expected_state, MAX_CONTRACT_STATE)?,
        )
        .map_err(Error::Client)
    }

    pub fn bytes(&self) -> Result<Zeroizing<Vec<u8>>> {
        hex_bytes(&self.transaction, MAX_TRANSACTION)
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum SubmissionStatus {
    Broadcast,
    Rejected,
    Uncertain,
}

/// Every status except `pending` needs exactly its own evidence.
#[derive(Deserialize)]
#[serde(
    tag = "status",
    rename_all = "camelCase",
    rename_all_fields = "camelCase",
    deny_unknown_fields
)]
enum Observed {
    Pending {},
    Finalized {
        receipt: FinalizedReceipt,
    },
    Partial {
        receipt: FinalizedReceipt,
        segments: BTreeMap<String, bool>,
        entrypoint: String,
    },
    Expired {
        absence: Absence,
    },
    Merged {
        transaction: String,
        inclusion: Inclusion,
    },
    Superseded {
        receipt: FinalizedReceipt,
    },
    FailedInPart {
        receipt: FinalizedReceipt,
    },
}

#[derive(Deserialize)]
#[serde(
    tag = "kind",
    rename_all = "camelCase",
    rename_all_fields = "camelCase",
    deny_unknown_fields
)]
enum Reply {
    Snapshot {
        snapshot: SnapshotWire,
    },
    Funded {
        transaction: String,
    },
    Signed {
        transaction: String,
    },
    Submitted {
        status: SubmissionStatus,
    },
    Observed(Observed),
    Loaded {
        revision: String,
        record: String,
    },
    Absent,
    Persisted {
        identity: JournalIdentity,
        record_sha256: String,
        revision: String,
    },
    Cas {
        identity: JournalIdentity,
        revision: String,
        committed: bool,
    },
    Failure,
}

/// The tagged reply reads map keys as text, so the segment numbers need a canonical check.
fn decode_segments(segments: BTreeMap<String, bool>) -> Result<BTreeMap<u16, bool>> {
    let mut decoded = BTreeMap::new();
    for (segment, succeeded) in segments {
        let number = u16::try_from(decimal(&segment)?).map_err(|_| invalid())?;
        decoded.insert(number, succeeded);
    }
    Ok(decoded)
}

fn decode_observed(observed: Observed, host_time: u64) -> Result<WitnessClientReply> {
    let evidence = match observed {
        Observed::Pending {} => return Ok(WitnessClientReply::Observed(Observation::Pending)),
        Observed::Finalized { receipt } => {
            return Ok(WitnessClientReply::Observed(Observation::Finalized(
                receipt,
            )));
        }
        Observed::Partial {
            receipt,
            segments,
            entrypoint,
        } => {
            return Ok(WitnessClientReply::Observed(Observation::Partial(
                PartialReceipt {
                    receipt,
                    segments: decode_segments(segments)?,
                    entrypoint: entrypoint.into_bytes(),
                },
            )));
        }
        Observed::Expired { absence } => OutcomeEvidence::Expired { absence },
        Observed::Merged {
            transaction,
            inclusion,
        } => OutcomeEvidence::Merged {
            transaction,
            inclusion,
        },
        Observed::Superseded { receipt } => OutcomeEvidence::Superseded { receipt },
        Observed::FailedInPart { receipt } => OutcomeEvidence::FailedInPart {
            receipt,
            checkpoint: None,
        },
    };
    Ok(WitnessClientReply::Outcome {
        evidence,
        host_time,
    })
}

/// The `chain.observe.v1` reply of a relay that observed a public transaction. A checkpoint result
/// has no wire form, because its reader cannot check the replay behind it.
pub fn encode_observation(report: &ObservationReport) -> Result<serde_json::Value> {
    use serde_json::json;
    let mut reply = match report {
        ObservationReport::Pending => json!({"status": "pending"}),
        ObservationReport::Finalized(receipt) => {
            json!({"status": "finalized", "receipt": receipt})
        }
        ObservationReport::Outcome(OutcomeEvidence::FailedInPart {
            checkpoint: Some(_),
            ..
        })
        | ObservationReport::Partial(_) => return Err(invalid()),
        ObservationReport::Outcome(evidence) => {
            serde_json::to_value(evidence).map_err(|_| invalid())?
        }
    };
    reply["kind"] = json!("observed");
    Ok(reply)
}

/// Read one host reply. `host_time` is the host clock in whole seconds. It limits the block time
/// that a relay can report for an expired attempt.
pub fn decode_reply(input: &[u8], host_time: u64) -> Result<WitnessClientReply> {
    if input.len() > MAX_REPLY_BYTES {
        return Err(Error::ResourceLimit);
    }
    let reply: Reply = serde_json::from_slice(input).map_err(|_| invalid())?;
    Ok(match reply {
        Reply::Snapshot { snapshot } => WitnessClientReply::Snapshot(snapshot.into_snapshot()?),
        Reply::Funded { transaction } => {
            WitnessClientReply::Funded(read_tagged(&Zeroizing::new(transaction), MAX_TRANSACTION)?)
        }
        Reply::Signed { transaction } => {
            WitnessClientReply::Signed(read_tagged(&transaction, MAX_TRANSACTION)?)
        }
        Reply::Submitted { status } => WitnessClientReply::Submitted(match status {
            SubmissionStatus::Broadcast => Submission::Broadcast,
            // A relay can report a refusal after it already broadcast the same bytes. Only a
            // correlated observation can end a browser attempt.
            SubmissionStatus::Rejected | SubmissionStatus::Uncertain => Submission::Uncertain,
        }),
        Reply::Observed(observed) => decode_observed(observed, host_time)?,
        Reply::Loaded { revision, record } => WitnessClientReply::Loaded(StoredRecord {
            private_bytes: hex_bytes(&Zeroizing::new(record), MAX_RECORD)?,
            revision: decimal(&revision)?,
        }),
        Reply::Absent => WitnessClientReply::Absent,
        Reply::Persisted {
            identity,
            record_sha256,
            revision,
        } => WitnessClientReply::Persisted(StoreAcknowledgement {
            identity,
            record_sha256,
            revision: decimal(&revision)?,
        }),
        Reply::Cas {
            identity,
            revision,
            committed,
        } => WitnessClientReply::Cas(CasReceipt {
            identity,
            revision,
            committed,
        }),
        Reply::Failure => WitnessClientReply::Failure,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::refusal::{refused, refused_in};
    use rand::{SeedableRng, rngs::StdRng};
    use serde_json::json;

    fn decode(value: serde_json::Value) -> Result<WitnessClientReply> {
        decode_reply(&serde_json::to_vec(&value).unwrap(), 7)
    }

    #[test]
    fn a_relay_refusal_is_no_evidence_against_a_broadcast() {
        for (status, expected) in [
            ("broadcast", Submission::Broadcast),
            ("rejected", Submission::Uncertain),
            ("uncertain", Submission::Uncertain),
        ] {
            let reply = decode(json!({"kind": "submitted", "status": status})).unwrap();
            assert!(
                matches!(reply, WitnessClientReply::Submitted(value) if value == expected),
                "{status}"
            );
        }
    }

    #[test]
    fn every_final_observation_needs_exactly_its_own_evidence() {
        let chain = json!({"networkId": "undeployed", "genesis": "1".repeat(64),
            "specVersion": 1, "transactionVersion": 4, "profile": crate::profile::NAME});
        let absence = json!({"chain": chain, "afterHeight": 20, "finalizedHash": "3".repeat(64),
            "finalizedHeight": 22, "blockTime": 5});
        let inclusion = json!({"chain": chain, "blockHash": "2".repeat(64), "height": 21,
            "finalizedHash": "3".repeat(64), "finalizedHeight": 22});
        let receipt = json!({"chain": chain, "blockHash": "2".repeat(64), "height": 21,
            "finalizedHash": "3".repeat(64), "finalizedHeight": 22,
            "extrinsicHash": "4".repeat(64), "extrinsicIndex": 2,
            "transactionId": "5".repeat(64), "intentId": "6".repeat(64),
            "contractAddress": "7".repeat(64), "event": "Call", "contractState": [1, 2]});
        for (status, evidence) in [
            ("expired", json!({"absence": absence})),
            (
                "merged",
                json!({"transaction": "00", "inclusion": inclusion}),
            ),
            ("superseded", json!({"receipt": receipt})),
            ("failedInPart", json!({"receipt": receipt})),
        ] {
            let mut reply = evidence.clone();
            reply["kind"] = json!("observed");
            reply["status"] = json!(status);
            let Ok(WitnessClientReply::Outcome {
                evidence: outcome,
                host_time: 7,
            }) = decode(reply.clone())
            else {
                panic!("{status}")
            };
            let report = ObservationReport::Outcome(outcome);
            assert_eq!(encode_observation(&report).unwrap(), reply);
            for name in evidence.as_object().unwrap().keys() {
                let mut incomplete = reply.clone();
                incomplete.as_object_mut().unwrap().remove(name);
                crate::refusal::refused_in(
                    format_args!("{status} without {name}"),
                    decode(incomplete),
                    "noctium_client_InvalidTransaction",
                );
            }
            for extra in ["segments", "entrypoint", "checkpoint", "reason"] {
                let mut crossed = reply.clone();
                crossed[extra] = json!({});
                crate::refusal::refused_in(
                    format_args!("{status} with {extra}"),
                    decode(crossed),
                    "noctium_client_InvalidTransaction",
                );
            }
        }
        // A relay has no word that ends an attempt.
        let bare = json!({"kind": "observed", "status": "rejected"});
        let mut supported = bare.clone();
        supported["absence"] = absence.clone();
        crate::refusal::refused(decode(bare), "noctium_client_InvalidTransaction");
        crate::refusal::refused(decode(supported), "noctium_client_InvalidTransaction");
        let pending = json!({"kind": "observed", "status": "pending"});
        assert!(matches!(
            decode(pending.clone()),
            Ok(WitnessClientReply::Observed(Observation::Pending))
        ));
        assert_eq!(
            encode_observation(&ObservationReport::Pending).unwrap(),
            pending
        );
        let crossed = json!({"kind": "observed", "status": "pending", "receipt": receipt});
        crate::refusal::refused(decode(crossed), "noctium_client_InvalidTransaction");
    }

    #[test]
    fn a_partial_receipt_needs_its_segments_and_entrypoint() {
        let receipt = json!({
            "chain": {"networkId": "undeployed", "genesis": "1".repeat(64), "specVersion": 1,
                "transactionVersion": 4, "profile": crate::profile::NAME},
            "blockHash": "2".repeat(64), "height": 21, "finalizedHash": "3".repeat(64),
            "finalizedHeight": 22, "extrinsicHash": "4".repeat(64), "extrinsicIndex": 2,
            "transactionId": "5".repeat(64), "intentId": "6".repeat(64),
            "contractAddress": "7".repeat(64), "event": "Call", "contractState": [1, 2]
        });
        let partial = json!({"kind": "observed", "status": "partial", "receipt": receipt,
            "segments": {"0": true, "1": false}, "entrypoint": "claim"});
        let Ok(WitnessClientReply::Observed(Observation::Partial(decoded))) =
            decode(partial.clone())
        else {
            panic!("expected a partial receipt")
        };
        assert_eq!(decoded.segments, [(0, true), (1, false)].into());
        assert_eq!(decoded.entrypoint, b"claim");
        assert_eq!(decoded.receipt.height, 21);
        for missing in ["receipt", "segments", "entrypoint"] {
            let mut incomplete = partial.clone();
            incomplete.as_object_mut().unwrap().remove(missing);
            refused_in(
                format_args!("{missing}"),
                decode(incomplete),
                "InvalidTransaction",
            );
        }
        for segment in ["01", "65536", "-1", "x"] {
            let mut malformed = partial.clone();
            malformed["segments"] = json!({segment: true});
            refused_in(
                format_args!("{segment}"),
                decode(malformed),
                "InvalidTransaction",
            );
        }
        let mut crossed = partial;
        crossed["status"] = json!("finalized");
        refused(decode(crossed), "InvalidTransaction");
    }

    #[test]
    fn browser_staged_restore_requires_a_canonical_tagged_bootstrap_key() {
        let key = base_crypto::schnorr::SigningKey::sample(&mut StdRng::seed_from_u64(1));
        let key = key.verifying_key();
        let mut tagged = Vec::new();
        serialize::tagged_serialize(&key, &mut tagged).unwrap();
        let encoded = hex::encode(&tagged);
        assert!(decode_bootstrap_key(&encoded).unwrap() == key);
        for (label, refused) in [
            ("uppercase", encoded.to_ascii_uppercase()),
            ("trailing byte", format!("{encoded}00")),
            ("truncated", encoded[..encoded.len() - 2].to_owned()),
            ("untagged", hex::encode(&tagged[tagged.len() - 32..])),
            ("empty", String::new()),
            ("oversized", "0".repeat(4096)),
        ] {
            crate::refusal::refused_in(
                label,
                decode_bootstrap_key(&refused),
                if label == "oversized" {
                    "noctium_witness_execution_limit"
                } else {
                    "noctium_client_InvalidTransaction"
                },
            );
        }
    }
}
