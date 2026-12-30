use super::*;
use crate::artifacts::digest;

const DOCUMENTED: &str = "first, with a comment";
const LOCKED: &str =
    "Locked deployment differs from source. Use deploy --new to archive and redeploy.";
const OWNER: &str =
    "Deployment differs from source. Restore the recorded revision or use deploy --new.";

fn deployed(authority: &[&str], text: &str) -> (Project, Fixture) {
    let (p, chain) = (Project::new(), Fixture::new());
    p.run(authority, &chain).unwrap();
    fs::write(p.0.join("Contract.lean"), text).unwrap();
    (p, chain)
}

fn revisions(view: &View) -> serde_json::Value {
    serde_json::to_value(&view.deployment.revisions).unwrap()
}

#[test]
fn an_equal_text_is_noted_beside_the_unchanged_revision() {
    let (p, mut chain) = deployed(DEPLOY, DOCUMENTED);
    let recorded = revisions(&p.run(READ, &chain).unwrap());
    assert_eq!(p.run(CALL, &chain).err(), Some(LOCKED));
    chain.equal_source = Some(digest(DOCUMENTED.as_bytes()));
    chain.approve = false;
    assert_eq!(p.run(CALL, &chain).err(), Some("Dispatch refused."));
    chain.equal_source = None;
    chain.approve = true;
    let view = p.run(CALL, &chain).unwrap();
    assert_eq!(revisions(&view), recorded);
    assert_eq!(chain.inner.sent.borrow().len(), 2);

    fs::write(p.0.join("Contract.lean"), "another text").unwrap();
    assert_eq!(p.run(CALL, &chain).err(), Some(LOCKED));
    fs::write(p.0.join("Contract.lean"), DOCUMENTED).unwrap();
    let other = "e".repeat(64);
    let refused = block_on(session::run(
        &p.0,
        &p.0.join("journal"),
        &other,
        CALL,
        &chain,
    ));
    assert_eq!(refused.err(), Some(LOCKED));
    assert_eq!(chain.inner.sent.borrow().len(), 2);
}

#[test]
fn a_text_that_changed_after_its_comparison_is_refused() {
    for (authority, refusal) in [(DEPLOY, LOCKED), (OWNED, OWNER)] {
        let (p, mut chain) = deployed(authority, "edited during the build");
        let before = p.listing();
        chain.equal_source = Some(digest(DOCUMENTED.as_bytes()));
        assert_eq!(p.run(CALL, &chain).err(), Some(refusal));
        assert_eq!((p.listing(), chain.preparations.get()), (before, 1));
    }
}

#[test]
fn a_stale_bundle_is_refused_also_for_an_equal_text() {
    let (p, mut chain) = deployed(DEPLOY, DOCUMENTED);
    chain.equal_source = Some(digest(DOCUMENTED.as_bytes()));
    chain.source.set("second");
    let refused = "Contract.lean differs from the built contract. Build it again. Nothing sent.";
    assert_eq!(p.run(CALL, &chain).err(), Some(refused));
    assert_eq!(chain.preparations.get(), 1);
}

#[test]
fn an_equal_text_changes_neither_an_upgrade_nor_a_deployment() {
    let (p, mut chain) = deployed(OWNED, DOCUMENTED);
    chain.equal_source = Some(digest(DOCUMENTED.as_bytes()));
    p.run(CALL, &chain).unwrap();
    assert_eq!(p.run(OWNED, &chain).err(), Some(OWNER));
    let refused = "Contract.lean differs from the built contract. Build it again. Nothing sent.";
    assert_eq!(p.run(UPGRADE, &chain).err(), Some(refused));
}

#[test]
fn a_restart_keeps_the_note_and_cancels_an_attempt_that_was_not_sent() {
    for written in 1..=2 {
        let (p, chain) = deployed(DEPLOY, DOCUMENTED);
        let status = p
            .child(&format!("call:{written}"))
            .env("NOCTIUM_TEST_EQUAL_SOURCE", digest(DOCUMENTED.as_bytes()))
            .output()
            .unwrap()
            .status;
        assert_eq!(status.signal(), Some(libc::SIGKILL), "{written}");
        chain.height.set(24);
        if written == 2 {
            chain.preparations.set(2);
            assert_eq!(p.run(CALL, &chain).err(), Some(PENDING));
            let cancelled = "Attempt cancelled or rejected.";
            assert_eq!(p.run(READ, &chain).err(), Some(cancelled));
        }
        assert_eq!(chain.inner.sent.borrow().len(), 1);
        p.run(CALL, &chain).unwrap();
        assert_eq!(chain.inner.sent.borrow().len(), 2);
    }
}
