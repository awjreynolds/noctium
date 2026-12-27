//! Exercise the same completed-invocation handoff as witness proof preparation.
//! The target is a local fixture and transaction notices are synthetic.
use super::*;
use crate::refusal::refused;
use std::path::Path;

struct Fixture {
    plan: Json,
    bytes: Vec<u8>,
    binding: Vec<u8>,
    relation: Json,
    address: String,
    attempt: String,
    transaction: String,
}

impl Fixture {
    fn load(root: &Path) -> anyhow::Result<Self> {
        let read =
            |suffix: &str| std::fs::read(root.join(format!("GuardedWitness.claim.{suffix}")));
        let bytes = read("witness.control.json")?;
        let plan: Json = serde_json::from_slice(&bytes)?;
        let binding = read("witness.json")?;
        let relation = serde_json::from_slice(&read("zkir")?)?;
        let tx = crate::client::tests::synthetic_public_call_reference();
        Ok(Self {
            plan,
            bytes,
            binding,
            relation,
            address: tx.contract_address().into(),
            attempt: "b".repeat(64),
            transaction: tx.transaction_id().into(),
        })
    }

    fn execute(
        &self,
        choice: bool,
        expected: &str,
        amount: &str,
        tail: &str,
    ) -> anyhow::Result<Option<host::Runtime>> {
        let digest = hex::encode(Sha256::digest(&self.binding));
        let parsed = Plan::parse(&self.plan, Some(&digest))?;
        let mut context = source_context(&parsed, &self.attempt);
        context.base_revision = "r0".into();
        for grant in &mut context.capabilities {
            if matches!(grant.id.as_str(), "private" | "commit") {
                grant.key_prefix = "guarded/".into();
            }
        }
        // An exact key must not shadow a directory grant during recovery.
        if !choice {
            context.capabilities.insert(
                0,
                host::Capability {
                    id: "other".into(),
                    namespace: context.namespace.clone(),
                    key_prefix: "guarded".into(),
                    operations: vec![host::STAGE.into()],
                },
            );
        }
        let target = AuthenticatedNativeTarget {
            context_id: 17,
            contract_address: self.address.clone(),
            entrypoint: "claim".into(),
            control_plan: self.plan.clone(),
            control_plan_bytes: self.bytes.clone(),
            binding_bytes: self.binding.clone(),
            relation: self.relation.clone(),
        };
        let mut session = Session::from_authenticated_native_target(
            &self.bytes,
            BTreeMap::from([("expected".into(), json!(expected))]),
            context,
            target,
        )?;
        let mut status = session.advance()?;
        for _ in 0..4 {
            if status["status"] != "need_host" {
                break;
            }
            let req = &status["request"];
            let value = match req["name"].as_str().unwrap() {
                "flag" => json!(choice),
                "yesAmount" if choice => json!(amount),
                "noAmount" if !choice => json!(amount),
                "unit" if choice => json!({"kind":"unit"}),
                "empty" if !choice => {
                    json!({"kind":"struct","id":"GuardedWitness.Empty","fields":[]})
                }
                "tail" => json!(tail),
                other => panic!("unexpected guarded callback {other}"),
            };
            session.resume_typed(serde_json::from_value(json!({
                "protocolVersion":2,"requestId":req["requestId"],"attemptId":self.attempt,
                "outcome":"value","operation":req["operation"],"capability":req["capability"],
                "schema":req["schema"],"value":value
            }))?)?;
            status = session.advance()?;
        }
        let map = session.peek_completed_invocation(
            17,
            &self.address,
            "claim",
            &self.plan,
            &self.binding,
            &self.relation,
        );
        if amount != expected || tail != expected {
            assert_eq!(status["status"], "failed");
            refused(
                map,
                "native witness inputs require a completed bound execution",
            );
            assert!(session.host.is_none());
            assert!(session.invocation_writes.is_empty());
            return Ok(None);
        }
        assert_eq!(status["result"], expected);
        let inputs = map?;
        let mut take = || {
            session.take_completed_invocation(
                17,
                &self.plan,
                &self.binding,
                &self.relation,
                &inputs,
                &self.address,
                "claim",
            )
        };
        let completed = take()?;
        refused(
            take(),
            "native witness inputs require a completed bound execution",
        );
        Ok(Some(completed.runtime))
    }

    fn notice(&self, runtime: &mut host::Runtime, event: &str) -> host::Result<bool> {
        runtime.notify(host::Notice {
            abi_version: 1,
            event: event.into(),
            attempt_id: self.attempt.clone(),
            transaction_id: self.transaction.clone(),
        })
    }

    fn journal(&self, expected: &str) -> Json {
        // Derive the digest from expected fields without consulting the runtime's journal.
        let mut journal = json!({"protocolVersion":1,"attemptId":self.attempt,
            "transactionId":self.transaction,"namespace":"noctium","baseRevision":"r0",
            "contractAddress":self.address,"entrypoint":"claim",
            "writes":{"guarded/last":{"type":"Native","value":expected}}});
        let mut hash = Sha256::new();
        hash.update(b"noctium.private-state-journal.v1\0");
        hash.update(serde_json::to_vec(&journal).unwrap());
        journal["journalDigest"] = json!(hex::encode(hash.finalize()));
        journal
    }
}

#[test]
#[ignore = "requires fresh guarded witness compiler products"]
fn guarded_journal_retries() -> anyhow::Result<()> {
    let root = std::env::var("NOCTIUM_GUARDED_COMPARISON_DIR")?;
    for mode in ["baseline", "optimized"] {
        let fixture = Fixture::load(&Path::new(&root).join(mode))?;
        for choice in [true, false] {
            assert!(fixture.execute(choice, "7", "6", "7")?.is_none());
            assert!(fixture.execute(choice, "7", "7", "6")?.is_none());
            for expected in ["7", "0"] {
                let mut runtime = fixture
                    .execute(choice, expected, expected, expected)?
                    .unwrap();
                let journal = fixture.journal(expected);
                let tx = crate::client::tests::synthetic_public_call_reference().bound_view();
                let prepared = fixture
                    .execute(choice, expected, expected, expected)?
                    .unwrap();
                futures::executor::block_on(crate::client::tests::guarded_restart(
                    tx,
                    &fixture.attempt,
                    prepared,
                    &journal,
                ));
                assert_eq!(runtime.private_journal(), Err(host::Error::State));
                for event in ["bind", "persisted", "submitted", "uncertain", "uncertain"] {
                    assert!(!fixture.notice(&mut runtime, event)?);
                    assert_eq!(runtime.private_journal()?, journal);
                    assert_eq!(runtime.begin_cas(41), Err(host::Error::State));
                }
                assert!(fixture.notice(&mut runtime, "accepted")?);
                runtime.begin_cas(41)?;
                let pending = json!({"protocolVersion":1,"requestId":41,"journal":journal});
                assert_eq!(runtime.private_arguments()?, pending);
                assert!(fixture.notice(&mut runtime, "accepted")?);
                runtime.begin_cas(42)?;
                assert_eq!(runtime.private_arguments()?, pending);
                let reply = json!({"outcome":"committed","baseRevision":"r0","revision":"r1",
                    "attemptId":fixture.attempt,"transactionId":fixture.transaction,"journalDigest":journal["journalDigest"]});
                let finish = |r: &mut host::Runtime, id, value| {
                    r.finish_cas(
                        id,
                        Some(host::CAS),
                        Some("commit"),
                        Some(host::CAS_SCHEMA),
                        value,
                    )
                };
                assert_eq!(
                    finish(&mut runtime, 42, reply.clone()),
                    Err(host::Error::Response)
                );
                for key in [
                    "transactionId",
                    "attemptId",
                    "journalDigest",
                    "baseRevision",
                ] {
                    let mut changed = reply.clone();
                    changed[key] = json!("d".repeat(64));
                    assert_eq!(
                        finish(&mut runtime, 41, changed),
                        Err(host::Error::Response)
                    );
                    assert_eq!(runtime.private_arguments()?, pending);
                }
                finish(&mut runtime, 41, reply.clone())?;
                assert_eq!(runtime.public_status()["phase"], "committed");
                assert_eq!(runtime.private_journal(), Err(host::Error::State));
                assert_eq!(runtime.private_arguments(), Err(host::Error::State));
                assert_eq!(finish(&mut runtime, 41, reply), Err(host::Error::State));
                assert!(!fixture.notice(&mut runtime, "accepted")?);
                assert_eq!(runtime.begin_cas(43), Err(host::Error::State));
            }
        }
    }
    Ok(())
}
