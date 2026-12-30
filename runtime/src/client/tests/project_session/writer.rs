use super::*;

#[test]
fn two_processes_share_one_project_writer() {
    let p = Project::new();
    let mut writer = p.held_by_another_process();
    let chain = Fixture::new();
    fs::write(p.0.join("release"), []).unwrap();
    assert!(writer.wait().unwrap().success());
    chain.height.set(22);
    p.run(READ, &chain).unwrap();
}

#[test]
fn a_killed_project_writer_leaves_the_project_free() {
    let p = Project::new();
    let mut writer = p.held_by_another_process();
    writer.kill().unwrap();
    assert_eq!(writer.wait().unwrap().signal(), Some(libc::SIGKILL));
    p.run(DEPLOY, &Fixture::new()).unwrap();
}

#[test]
fn one_process_has_one_writer_per_project() {
    let p = Project::new();
    let other = Project::new();
    let (root, free) = (p.0.clone(), other.0.clone());
    let refusals = Rc::new(RefCell::new(Vec::new()));
    let seen = Rc::clone(&refusals);
    let mut chain = Fixture::new();
    chain.while_open = Some(Box::new(move || {
        let second = |project: PathBuf| {
            thread::spawn(move || {
                let session = project.join("journal");
                block_on(session::audit_record(&session)).err()
            })
            .join()
            .unwrap()
        };
        seen.borrow_mut()
            .extend([second(root.clone()), second(free.clone())]);
    }));
    p.run(DEPLOY, &chain).unwrap();
    assert_eq!(*refusals.borrow(), [Some(BUSY), None]);
    assert!(block_on(session::audit_record(&p.0.join("journal"))).is_ok());
}

#[test]
fn a_project_stays_busy_while_its_session_directory_is_replaced() {
    let p = Project::new();
    let root = p.0.clone();
    let refusal = Rc::new(Cell::new(None));
    let seen = Rc::clone(&refusal);
    let mut chain = Fixture::new();
    chain.while_open = Some(Box::new(move || {
        let (session, moved) = (root.join("journal"), root.join("moved"));
        fs::rename(&session, &moved).unwrap();
        let second = session.clone();
        let refused = thread::spawn(move || block_on(session::audit_record(&second)).err());
        seen.set(refused.join().unwrap());
        fs::rename(&moved, &session).unwrap();
    }));
    p.run(DEPLOY, &chain).unwrap();
    assert_eq!(refusal.get(), Some(BUSY));
}

#[test]
fn an_open_project_refuses_a_journal_without_the_project_lock() {
    let p = Project::new();
    let journal = p.0.join("journal");
    let refusals = Rc::new(Cell::new(0));
    let seen = Rc::clone(&refusals);
    let mut chain = Fixture::new();
    chain.while_open = Some(Box::new(move || {
        let journal = journal.clone();
        let refused = thread::spawn(move || {
            let store = DirectoryJournal::new(&journal, Duration::from_secs(1)).unwrap();
            let tx = bound();
            let mut host = runtime('c', tx.contract_address(), "14");
            let attempt = SubmissionAttempt::new(tx, &"c".repeat(64), &mut host).unwrap();
            matches!(
                block_on(store.persist(attempt.record(), None)),
                Err(HostFailure)
            )
        });
        assert!(refused.join().unwrap());
        seen.set(seen.get() + 1);
    }));
    p.run(DEPLOY, &chain).unwrap();
    assert_eq!(refusals.get(), 1);
}

#[test]
fn a_child_forked_while_a_project_is_open_does_not_keep_it_busy() {
    let p = Project::new();
    let child = Rc::new(RefCell::new(None));
    let forked = Rc::clone(&child);
    let mut chain = Fixture::new();
    chain.while_open = Some(Box::new(move || {
        *forked.borrow_mut() = Some(ForkedChild::before_exec());
    }));
    p.run(DEPLOY, &chain).unwrap();
    chain.height.set(22);
    assert_eq!(p.run(READ, &chain).err(), None);
    child.take().unwrap().finish();
}
