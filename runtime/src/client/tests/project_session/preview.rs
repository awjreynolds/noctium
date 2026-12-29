use super::*;

#[test]
fn preview_reads_private_state_without_settling_approving_or_sending() {
    let p = Project::new();
    let mut chain = Fixture::new();
    chain.initial_value = "8716201";
    let directory = p.0.join("journal");
    let preview = || {
        block_on(session::preview(
            &p.0,
            &directory,
            &"d".repeat(64),
            "claim",
            &chain,
            async |deployment, journal| {
                assert_eq!(
                    journal.value("test", "claims/used").unwrap().unwrap()["value"],
                    "8716201"
                );
                let base = journal.revision("test").unwrap();
                let _staged = runtime_at('b', &deployment.address, "8716203", &base);
                base
            },
        ))
    };
    assert_eq!(preview(), Err("No deployment."));
    assert!(!directory.exists());
    let deployment = p.run(DEPLOY, &chain).unwrap().deployment;
    let before = p.listing();
    chain.height.set(30);
    assert_eq!(preview().as_deref(), Ok("r1"));
    assert!(p.listing() == before, "preview changed private state");
    chain.altered.set(Some(deployment.latest.height));
    assert_eq!(preview(), Err(RESET));
    chain.altered.set(None);
    fs::write(p.0.join("Contract.lean"), "edited").unwrap();
    assert!(
        preview()
            .unwrap_err()
            .starts_with("Locked deployment differs")
    );
    assert!(p.listing() == before);
    assert_eq!(chain.submissions.get(), 1);
    assert_eq!(chain.approvals.get(), 1);
    assert_eq!(chain.preparations.get(), 1);
}

#[test]
fn preview_leaves_an_unsettled_session_alone() {
    let p = Project::new();
    let chain = Fixture::new();
    p.run(DEPLOY, &chain).unwrap();
    let directory = p.0.join("journal");
    let swap = p.0.join(".journal.swap");
    fs::create_dir(&swap).unwrap();
    for moved in [false, true] {
        if moved {
            fs::rename(&directory, swap.join("previous")).unwrap();
        }
        let before = p.listing();
        let refused = block_on(session::preview(
            &p.0,
            &directory,
            &"d".repeat(64),
            "claim",
            &chain,
            async |_, _| panic!("prepared during replacement"),
        ));
        assert_eq!(
            refused.err(),
            Some("Interrupted deployment. Run read first.")
        );
        assert!(p.listing() == before);
        assert_eq!(swap.join("previous/state.json").is_file(), moved);
    }
}
