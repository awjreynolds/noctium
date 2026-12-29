use super::*;

pub(super) fn maintenance(deployment: &Deployment, height: u64) -> BoundTransaction {
    use ledger::structure::{MaintenanceUpdate, Signature, SingleUpdate};
    let address = ContractAddress(HashOutput(
        hex::decode(&deployment.address)
            .unwrap()
            .try_into()
            .unwrap(),
    ));
    let mut authority = deployment
        .revisions
        .last()
        .unwrap()
        .authority
        .native()
        .unwrap();
    let counter = authority.counter;
    authority.counter += 1;
    let mut rng = StdRng::seed_from_u64(191);
    let signer = base_crypto::schnorr::SigningKey::sample(&mut rng);
    let update = MaintenanceUpdate::<Db>::new(
        address,
        vec![SingleUpdate::ReplaceAuthority(authority.clone())],
        counter,
    );
    let signature = Signature::Schnorr(signer.sign(&mut rng, &update.data_to_sign()));
    let intent =
        crate::assembly::NativeIntent::empty(&mut rng, Timestamp::from_secs(2_000_000_000))
            .add_maintenance_update(update.add_signature(0, signature));
    let proved = crate::native_client::proofless_maintenance(&intent).unwrap();
    let sealed = crate::funding::one_intent("undeployed", CONTRACT_SEGMENT, proved).seal(rng);
    let state = ContractState::<Db> {
        maintenance_authority: authority,
        ..Default::default()
    };
    PublicTransactionReference::from_bytes(
        policy(),
        &encode(&sealed).unwrap(),
        height,
        &encode(&state).unwrap(),
    )
    .unwrap()
    .bound_view()
}

#[test]
fn project_upgrade_needs_the_development_owner_and_explicit_authority() {
    for words in [
        &["upgrade"][..],
        &["upgrade", "--authority", "locked"],
        &["upgrade", "--new", "--authority", "1", "dev-owner"],
        &["upgrade", "--authority", "1", "dev-owner", "dev-owner"],
    ] {
        assert_eq!(
            Command::parse(words),
            Err(
                "Use upgrade --authority 1 dev-owner. Handovers and locking require a new deployment."
            )
        );
    }
    let p = Project::new();
    let chain = Fixture::new();
    assert_eq!(p.run(UPGRADE, &chain).err(), Some("No deployment."));
    p.run(DEPLOY, &chain).unwrap();
    assert!(p.run(UPGRADE, &chain).err().unwrap().starts_with("Locked"));
    assert_eq!(chain.preparations.get(), 1);
    let p = Project::new();
    let chain = Fixture::new();
    let signer = base_crypto::schnorr::SigningKey::sample(&mut StdRng::seed_from_u64(1));
    let mut bytes = Vec::new();
    serialize::Serializable::serialize(&signer.verifying_key(), &mut bytes).unwrap();
    p.run(
        &[
            "deploy",
            "--authority",
            "1",
            &format!("schnorr:{}", hex::encode(bytes)),
        ],
        &chain,
    )
    .unwrap();
    assert!(
        p.run(UPGRADE, &chain)
            .err()
            .unwrap()
            .contains("not the owner")
    );
    assert_eq!(chain.preparations.get(), 1);
}

#[test]
fn project_upgrade_killed_inside_dispatch_settles_once_and_advances_again() {
    let p = Project::new();
    let chain = Fixture::new();
    p.run(OWNED, &chain).unwrap();
    let status = p.child("upgrade:lost").output().unwrap().status;
    assert_eq!(status.signal(), Some(libc::SIGKILL));
    chain.height.set(24);
    assert_eq!(p.run(UPGRADE, &chain).err(), Some(PENDING));
    for _ in 0..2 {
        assert_eq!(p.run(READ, &chain).unwrap().deployment.revisions.len(), 2);
    }
    assert_eq!(chain.inner.sent.borrow().len(), 1);
    chain.source.set("second");
    fs::write(p.0.join("Contract.lean"), "second").unwrap();
    let view = p.run(UPGRADE, &chain).unwrap();
    assert_eq!(chain.inner.sent.borrow().len(), 2);
    assert_eq!(view.deployment.revisions.len(), 3);
    assert_eq!(view.deployment.revisions[2].authority.counter, 2);
    assert_eq!(
        view.deployment.revisions[2].source,
        crate::artifacts::digest(b"second")
    );
}

#[test]
fn project_upgrade_loads_each_retained_revision_before_dispatch_and_after_recovery() {
    let old = crate::bundles::Fixture::new();
    let new = crate::bundles::Fixture::new();
    old.assemble_with_conditions(&[("call", 1)]);
    new.assemble_with_conditions(&[("call", 2)]);
    for point in [
        "copy",
        "published",
        "1",
        "2",
        "3",
        "4",
        "5",
        "6",
        "7",
        "8",
        "lost",
        "0",
    ] {
        let p = Project::new();
        let mut chain = Fixture::new();
        chain.retention = Some(Retention::new(&p.0, old.path("call")));
        let first = chain.bundle();
        p.run(OWNED, &chain).unwrap();
        chain.retention = Some(Retention::new(&p.0, new.path("call")));
        let next = chain.bundle();
        assert_ne!(first, next);
        let result = p
            .child(&format!("retention:{point}"))
            .env("NOCTIUM_TEST_BUNDLE", new.path("call"))
            .output()
            .unwrap();
        if point == "0" {
            assert!(result.status.success());
        } else {
            assert_eq!(result.status.signal(), Some(libc::SIGKILL), "{point}");
        }
        let directory = p.0.join("journal");
        let sent = !matches!(point, "copy" | "published" | "1" | "2");
        assert_eq!(directory.join(&next).exists(), sent, "{point}");
        assert_eq!(
            crate::localnet::live_project::load_retained(&directory, &next).err(),
            (point == "copy").then_some(
                "The saved contract bundle is missing or changed. Restore the session directory."
            )
        );
        chain.height.set(24);
        if point == "1" {
            assert_eq!(
                p.run(READ, &chain).err(),
                Some("Attempt cancelled or rejected.")
            );
        } else if point == "2" {
            chain.inner.unaccepted.set(Some(|| Observation::Rejected));
            assert_eq!(p.run(READ, &chain).err(), Some("Transaction rejected."));
        }
        for _ in 0..2 {
            let view = p.run(READ, &chain).unwrap();
            assert_eq!(
                view.deployment.revisions.last().unwrap().bundle,
                if sent { &next } else { &first }.as_str()
            );
        }
        assert_eq!(chain.inner.sent.borrow().len(), 1);
        if matches!(point, "copy" | "published") {
            p.run(UPGRADE, &chain).unwrap();
            assert!(directory.join(&next).exists());
        }
    }
}
