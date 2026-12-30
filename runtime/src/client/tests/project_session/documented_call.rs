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

impl Fixture {
    pub(super) fn equal(&self, source: &str) -> session::EqualSource {
        session::EqualSource {
            bundle: self.bundle(),
            source: source.into(),
        }
    }
}

pub(crate) fn save_session(project: &std::path::Path, bundle: PathBuf) {
    let mut chain = Fixture::new();
    chain.retention = Some(Retention::new(project, bundle));
    let text = fs::read_to_string(project.join("Contract.lean")).unwrap();
    chain.source.set(text.leak());
    let (session, bundle) = (project.join("journal"), chain.bundle());
    block_on(session::run(project, &session, &bundle, DEPLOY, &chain)).unwrap();
}

fn revisions(view: &View) -> serde_json::Value {
    serde_json::to_value(&view.deployment.revisions).unwrap()
}

#[test]
fn an_equal_text_is_noted_beside_the_unchanged_revision() {
    let (p, mut chain) = deployed(DEPLOY, DOCUMENTED);
    let recorded = revisions(&p.run(READ, &chain).unwrap());
    assert_eq!(p.run(CALL, &chain).err(), Some(LOCKED));
    chain.equal_source = Some(chain.equal(&digest(DOCUMENTED.as_bytes())));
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
        chain.equal_source = Some(chain.equal(&digest(DOCUMENTED.as_bytes())));
        assert_eq!(p.run(CALL, &chain).err(), Some(refusal));
        assert_eq!((p.listing(), chain.preparations.get()), (before, 1));
    }
}

#[test]
fn a_stale_bundle_is_refused_also_for_an_equal_text() {
    let (p, mut chain) = deployed(DEPLOY, DOCUMENTED);
    chain.equal_source = Some(chain.equal(&digest(DOCUMENTED.as_bytes())));
    chain.source.set("second");
    let refused = "Contract.lean differs from the built contract. Build it again. Nothing sent.";
    assert_eq!(p.run(CALL, &chain).err(), Some(refused));
    assert_eq!(chain.preparations.get(), 1);
}

#[test]
fn an_equal_text_changes_neither_an_upgrade_nor_a_deployment() {
    let (p, mut chain) = deployed(OWNED, DOCUMENTED);
    chain.equal_source = Some(chain.equal(&digest(DOCUMENTED.as_bytes())));
    p.run(CALL, &chain).unwrap();
    assert_eq!(p.run(OWNED, &chain).err(), Some(OWNER));
    let refused = "Contract.lean differs from the built contract. Build it again. Nothing sent.";
    assert_eq!(p.run(UPGRADE, &chain).err(), Some(refused));
}

#[test]
fn a_read_notes_an_equal_text_and_an_upgrade_ends_it() {
    let (p, mut chain) = deployed(OWNED, DOCUMENTED);
    let text = digest(DOCUMENTED.as_bytes());
    let recorded = revisions(&p.run(READ, &chain).unwrap());
    let mut other = chain.equal(&text);
    other.bundle = "e".repeat(64);
    chain.equal_source = Some(other);
    assert_eq!(p.run(READ, &chain).unwrap().equal_source, None);
    assert_eq!(p.run(CALL, &chain).err(), Some(OWNER));

    chain.equal_source = Some(chain.equal(&text));
    let view = p.run(READ, &chain).unwrap();
    assert_eq!(view.equal_source.as_ref(), Some(&text));
    assert_eq!(revisions(&view), recorded);
    let mut stale = chain.equal(&digest(b"stale"));
    stale.bundle = "e".repeat(64);
    chain.equal_source = Some(stale);
    let view = p.run(READ, &chain).unwrap();
    assert_eq!(view.equal_source.as_ref(), Some(&text));
    chain.equal_source = None;
    p.run(CALL, &chain).unwrap();
    assert_eq!(chain.quoted.take(), Some(text.clone()));
    assert_eq!(p.run(READ, &chain).unwrap().equal_source, Some(text));

    let bundles = crate::bundles::Fixture::new();
    bundles.assemble("next");
    chain.retention = Some(Retention::new(&p.0, bundles.path("next")));
    chain.source.set("second");
    fs::write(p.0.join("Contract.lean"), "second").unwrap();
    assert_eq!(p.run(UPGRADE, &chain).unwrap().equal_source, None);
    fs::write(p.0.join("Contract.lean"), DOCUMENTED).unwrap();
    assert_eq!(p.run(READ, &chain).unwrap().equal_source, None);
    assert_eq!(p.run(CALL, &chain).err(), Some(OWNER));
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

#[test]
fn a_report_accepts_only_a_known_or_equal_text_and_writes_nothing() {
    use crate::localnet::live_project::{BuiltBundle, compared_source};
    let bundles = crate::bundles::Fixture::new();
    let assembled = |folder: &str| -> BuiltBundle {
        let mut recipe = bundles.recipe();
        if folder == "other compiler" {
            recipe.compiler_digest = "d".repeat(64);
        }
        for file in &mut recipe.files {
            if file.role == crate::artifacts::Role::Source {
                file.name = "Contract.lean".into();
            }
        }
        crate::bundles::assemble(recipe, &bundles.path(folder)).unwrap();
        let manifest = fs::read(bundles.path(folder).join("manifest.json")).unwrap();
        serde_json::from_value(serde_json::json!({
            "bundle": bundles.path(folder), "manifestSha256": digest(&manifest)
        }))
        .unwrap()
    };
    let p = Project::new();
    let session = p.0.join("journal");
    let compare = |built| compared_source(&session, &p.0, built).unwrap();
    assert_eq!(compare(Vec::new()), None);
    assembled("recorded");
    let mut chain = Fixture::new();
    chain.retention = Some(Retention::new(&p.0, bundles.path("recorded")));
    p.run(DEPLOY, &chain).unwrap();
    assert_eq!(compare(Vec::new()), Some(digest(b"first")));

    let before = p.listing();
    let text = digest(DOCUMENTED.as_bytes());
    for project in [bundles.path("Contract.lean"), p.0.join("Contract.lean")] {
        fs::write(project, DOCUMENTED).unwrap();
    }
    assert_eq!(compare(Vec::new()), None);
    assert_eq!(compare(vec![assembled("documented")]), Some(text.clone()));
    let other = compared_source(&session, &p.0, vec![assembled("other compiler")]);
    assert!(other.unwrap_err().contains("comes from another compiler"));
    fs::write(bundles.path("Contract.lean"), "another text").unwrap();
    assert_eq!(compare(vec![assembled("stale")]), None);
    assert_eq!(p.listing(), before);

    fs::remove_file(session.join(chain.bundle())).unwrap();
    chain.equal_source = Some(chain.equal(&text));
    chain
        .inner
        .unaccepted
        .set(Some(|| crate::client::Observation::Pending));
    assert_eq!(p.run(CALL, &chain).err(), Some(PENDING));
    assert_eq!(compare(Vec::new()), None);
    chain.inner.unaccepted.set(None);
    p.run(READ, &chain).unwrap();
    assert_eq!(compare(Vec::new()), Some(text));
}
