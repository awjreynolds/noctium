use super::{forked_child::ForkedChild, *};
use crate::localnet::journal::{
    DirectoryJournal,
    project_session::{self as session, Command, Deployment, Network, ProjectAdapter, Quote, View},
};
use std::{
    fs, os::unix::process::ExitStatusExt, path::PathBuf, process::Command as Process, rc::Rc,
    thread, time::Duration,
};

const INVALID_NETWORK: &str =
    "Invalid noctium.networks.json. Expected only the pinned local network.";
const BAD_JOURNAL: &str = "Project journal unavailable or inconsistent.";
const USAGE: &str = "Expected node start|stop|status, deploy [--new] --authority ..., preview <operation>, call <operation> or read.";
const DEPLOY: &[&str] = &["deploy", "--authority", "locked"];
const CALL: &[&str] = &["call", "claim"];
const READ: &[&str] = &["read"];
const RESET: &str = "Local network or finalized history changed. Check local pins, then use deploy --new for a fresh deployment.";
const BUSY: &str = "Project writer busy.";
const PENDING: &str = "Unsettled attempt. Run read to observe the original transaction.";

struct Project(PathBuf);
impl Project {
    fn new() -> Self {
        let path =
            std::env::temp_dir().join(format!("noctium-session-{:032x}", rand::random::<u128>()));
        fs::create_dir(&path).unwrap();
        fs::write(path.join("Contract.lean"), "first").unwrap();
        Self(path)
    }
    fn run<'a>(&self, args: &[&str], chain: &'a Fixture) -> std::result::Result<View, &'a str> {
        block_on(session::run(
            &self.0,
            &self.0.join("journal"),
            &"d".repeat(64),
            args,
            chain,
        ))
    }
    fn listing(&self) -> Vec<(String, Vec<u8>)> {
        let mut found = Vec::new();
        for entry in fs::read_dir(&self.0).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            let state = fs::read(path.join("state.json")).unwrap_or_default();
            found.push((name, state));
        }
        found.sort();
        found
    }
    fn journal(&self) -> DirectoryJournal {
        DirectoryJournal::new(&self.0.join("journal"), Duration::from_secs(1)).unwrap()
    }
    fn child(&self, action: &str) -> Process {
        let mut command = Process::new(std::env::current_exe().unwrap());
        command
            .args([
                "--exact",
                "client::tests::project_session::child_process",
                "--nocapture",
            ])
            .env("NOCTIUM_SESSION_TEST", action)
            .current_dir(&self.0);
        command
    }
    fn held_by_another_process(&self) -> std::process::Child {
        let writer = self.child("hold:0").spawn().unwrap();
        for _ in 0..500 {
            if self.0.join("ready").exists() {
                break;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        assert!(self.0.join("ready").exists());
        let chain = Fixture::new();
        assert_eq!(self.run(DEPLOY, &chain).err(), Some(BUSY));
        assert_eq!(chain.preparations.get(), 0);
        writer
    }
}
impl Drop for Project {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

struct Fixture {
    inner: FakeChain,
    network: Network,
    initial_value: &'static str,
    submissions: Cell<usize>,
    approvals: Cell<usize>,
    preparations: Cell<usize>,
    approve: bool,
    altered: Cell<Option<u64>>,
    source: Cell<&'static str>,
    height: Cell<u64>,
    wait: bool,
    wrong_address: bool,
    unlocked: bool,
    lose_reply: bool,
    advance: bool,
    runtime_mismatch: u8,
    while_open: Option<Box<dyn Fn()>>,
}
impl Fixture {
    fn new() -> Self {
        let inner = FakeChain::new();
        let network = Network::default();
        inner.identity.borrow_mut().genesis = network.genesis.clone();
        Self {
            inner,
            network,
            initial_value: "11",
            submissions: Cell::new(0),
            approvals: Cell::new(0),
            preparations: Cell::new(0),
            approve: true,
            altered: Cell::new(None),
            source: Cell::new("first"),
            height: Cell::new(20),
            wait: false,
            wrong_address: false,
            unlocked: false,
            lose_reply: false,
            advance: false,
            runtime_mismatch: 0,
            while_open: None,
        }
    }
    fn hash(&self, height: u64) -> String {
        format!("{height:064x}")
    }
}
impl ChainAdapter for Fixture {
    async fn snapshot(&self) -> std::result::Result<Snapshot, HostFailure> {
        let mut snapshot = self.inner.snapshot().await?;
        snapshot.height = self.height.get();
        snapshot.finalized_hash = self.hash(snapshot.height);
        Ok(snapshot)
    }
    async fn submit(&self, tx: &BoundTransaction) -> std::result::Result<Submission, HostFailure> {
        self.submissions.set(self.submissions.get() + 1);
        assert!(
            self.approvals.get() > self.inner.sent.borrow().len(),
            "submission without fresh approval"
        );
        let result = self.inner.submit(tx).await;
        if self.lose_reply {
            unsafe { libc::raise(libc::SIGKILL) };
        }
        result
    }
    async fn observe(
        &self,
        tx: &BoundTransaction,
    ) -> std::result::Result<Observation, HostFailure> {
        let mut result = self.inner.observe(tx).await?;
        if let Observation::Finalized(receipt) = &mut result {
            receipt.chain = self.inner.identity.borrow().clone();
            receipt.height = tx.after_height() + 1;
            receipt.finalized_height = receipt.height + 1;
            receipt.block_hash = self.hash(receipt.height);
            receipt.finalized_hash = self.hash(receipt.finalized_height);
            self.height.set(receipt.finalized_height);
        }
        Ok(result)
    }
}
impl ProjectAdapter for Fixture {
    fn finalized_no_effect(&self, _: &str) -> Option<session::Anchor> {
        if self.height.get() != 24 {
            return None;
        }
        self.height.set(25);
        Some(session::Anchor {
            height: 25,
            hash: self.hash(25),
        })
    }
    fn network(&self) -> session::Result<Network> {
        Ok(self.network.clone())
    }
    fn runtime_hashes(&self) -> session::Result<(String, String)> {
        let releases: serde_json::Value =
            serde_json::from_str(include_str!("../../../../midnight-releases.json")).unwrap();
        let runtime = &releases["releases"]
            .as_array()
            .unwrap()
            .iter()
            .find(|v| v["name"] == "node")
            .unwrap()["developmentRuntime"];
        let pin = |key: &str, id| {
            if self.runtime_mismatch == id {
                String::new()
            } else {
                runtime[key].as_str().unwrap().to_owned()
            }
        };
        Ok((pin("code", 1), pin("metadata", 2)))
    }
    fn finalized_hash(&self, height: u64) -> session::Result<String> {
        if height > self.height.get() {
            return Err("Missing history");
        }
        Ok(if self.altered.get() == Some(height) {
            "f".repeat(64)
        } else {
            self.hash(height)
        })
    }
    fn source(&self) -> session::Result<String> {
        Ok(crate::artifacts::digest(self.source.get().as_bytes()))
    }
    fn retain(&self, directory: &std::path::Path) -> session::Result<()> {
        fs::write(directory.join("retained"), self.source.get())
            .map_err(|_| "Cannot save the contract bundle. Nothing sent.")
    }
    fn public_state(&self, _: &Deployment) -> session::Result<Vec<u8>> {
        Ok(vec![self.height.get() as u8])
    }
    async fn prepare(
        &self,
        command: &Command,
        _: &str,
        deployment: Option<&Deployment>,
        journal: session::PrivateState<'_>,
    ) -> std::result::Result<(SubmissionAttempt, host::Runtime), session::PreparationFailure<'_>>
    {
        if let Command::Call(op) = command {
            if op == "denied" {
                return Err(session::PreparationFailure::Assertion("insufficient quota"));
            }
            if op == "internal" {
                return Err(session::PreparationFailure::Internal);
            }
        }
        self.preparations.set(self.preparations.get() + 1);
        if self.advance {
            self.height.set(self.height.get() + 1);
        }
        let (mut tx, name, value) = if let Command::Call(_) = command {
            let address = if self.wrong_address {
                Default::default()
            } else {
                ContractAddress(HashOutput(
                    hex::decode(&deployment.unwrap().address)
                        .unwrap()
                        .try_into()
                        .unwrap(),
                ))
            };
            let bytes = synthetic_call_to(address, self.preparations.get() as u8);
            (
                PublicTransactionReference::from_bytes(
                    policy(),
                    &bytes,
                    self.height.get(),
                    &[1, 2, 3],
                )
                .unwrap()
                .bound_view(),
                if self.preparations.get() > 2 {
                    'd'
                } else {
                    'b'
                },
                "12",
            )
        } else {
            let mut state = ContractState::<Db>::default();
            if let Command::Deploy { authority, .. } = command {
                state.maintenance_authority = authority.native().unwrap();
            }
            if self.unlocked {
                state.maintenance_authority.threshold = 0;
            }
            let bytes = encode(&state).unwrap();
            let mut tx = bound_deployment(ContractDeploy {
                initial_state: state,
                nonce: HashOutput([self.preparations.get() as u8; 32]),
            });
            tx.data.expected_state = bytes;
            (
                tx,
                if self.preparations.get() == 1 {
                    'a'
                } else {
                    'c'
                },
                self.initial_value,
            )
        };
        tx.data.policy.genesis = self.network.genesis.clone();
        tx.data.after_height = self.height.get();
        let mut runtime = runtime_at(
            name,
            tx.contract_address(),
            value,
            &journal.revision("test").unwrap(),
        );
        let attempt =
            SubmissionAttempt::new(tx, &name.to_string().repeat(64), &mut runtime).unwrap();
        Ok((attempt, runtime))
    }
    fn approve(&self, quote: Quote<'_>) -> bool {
        assert_eq!(quote.account, "dev-genesis");
        assert_eq!(quote.authority.counter, 0);
        assert!(canonical_hash(quote.transaction));
        assert_eq!((quote.dust, quote.cap), (0, policy().max_dust));
        self.approvals.set(self.approvals.get() + 1);
        if let Some(action) = &self.while_open {
            action();
        }
        if self.wait {
            fs::write("ready", []).unwrap();
            for _ in 0..500 {
                if std::path::Path::new("release").exists() {
                    return true;
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            panic!("parent failed to release writer");
        }
        self.approve
    }
}

#[test]
fn commands_and_network_file_are_closed() {
    let p = Project::new();
    for (verb, command) in [
        ("start", Command::Start),
        ("stop", Command::Stop),
        ("status", Command::Status),
    ] {
        assert_eq!(Command::parse(&["node", verb]).unwrap(), command);
    }
    for args in [
        &[][..],
        &["deploy"],
        &["deploy", "--authority", "committee"],
        &["call"],
        &["call", "../x"],
        &["preview"],
        &["preview", "../x"],
        &["preview", "claim", "sensitive"],
        &["read", "--account", "dev-genesis"],
        &["call", "x", "--account", "owner"],
        &["read", "--network", "local", "--network", "local"],
        &["deploy", "--authority", "locked", "--authority", "locked"],
        &["node", "reset"],
        &["call", "x", "--seed", "sensitive"],
    ] {
        assert!(!Command::parse(args).unwrap_err().contains("sensitive"));
    }
    let file = p.0.join("noctium.networks.json");
    let config = serde_json::json!({"networks":{"local":Network::default()}});
    fs::write(&file, config.to_string()).unwrap();
    assert!(Network::load(&p.0).unwrap() == Network::default());
    for key in ["genesis", "rpc", "ledger", "zkir", "seed"] {
        let mut invalid = config.clone();
        invalid["networks"]["local"][key] = "sensitive".into();
        fs::write(&file, invalid.to_string()).unwrap();
        assert_eq!(Network::load(&p.0).err(), Some(INVALID_NETWORK), "{key}");
        let chain = Fixture::new();
        assert!(!p.run(DEPLOY, &chain).err().unwrap().contains("sensitive"));
        assert_eq!(chain.preparations.get(), 0);
    }
    let local = &config["networks"]["local"];
    for text in [
        format!(r#"{{"networks":{{"local":{local},"local":{local}}}}}"#),
        format!(r#"{{"secret":1,"networks":{{"local":{local}}}}}"#),
        "{".into(),
    ] {
        assert_eq!(Network::parse(text.as_bytes()).err(), Some(INVALID_NETWORK));
    }
    assert_eq!(
        Network::parse(br#"{"networks":{"other":{}}}"#).err(),
        Some("Only local is enabled.")
    );
}

#[test]
fn network_before_preparation_and_approval_before_dispatch() {
    let p = Project::new();
    for change in 0..10 {
        let mut chain = Fixture::new();
        match change {
            0 => chain.network.ledger.clear(),
            1 => chain.network.zkir.clear(),
            2 => chain.network.rpc.push_str("/other"),
            3 => chain.inner.identity.borrow_mut().genesis = "f".repeat(64),
            4 => chain.inner.identity.borrow_mut().spec_version += 1,
            5 => chain.inner.identity.borrow_mut().transaction_version += 1,
            6 => chain.inner.identity.borrow_mut().network_id.clear(),
            7 => chain.inner.identity.borrow_mut().profile.clear(),
            _ => chain.runtime_mismatch = change - 7,
        }
        assert_eq!(p.run(DEPLOY, &chain).err(), Some(RESET));
        assert_eq!(chain.preparations.get(), 0);
    }
    let mut chain = Fixture::new();
    chain.unlocked = true;
    assert_eq!(
        p.run(DEPLOY, &chain).err(),
        Some("Deployment identity mismatch.")
    );
    assert_eq!(chain.approvals.get(), 0);
    chain.unlocked = false;
    chain.approve = false;
    assert_eq!(p.run(DEPLOY, &chain).err(), Some("Dispatch refused."));
    assert_eq!(chain.inner.sent.borrow().len(), 0);
    assert_eq!(p.journal().revision("test").unwrap(), "r0");
}

#[test]
fn restart_reset_and_deployment_identity() {
    let p = Project::new();
    let mut chain = Fixture::new();
    for args in [CALL, READ] {
        assert_eq!(p.run(args, &chain).err(), Some("No deployment."));
    }
    let deployed = p.run(DEPLOY, &chain).unwrap().deployment;
    assert_eq!(p.run(DEPLOY, &chain).err(), Some("Already deployed."));
    assert_eq!(
        block_on(session::run(
            &p.0,
            &p.0.join("journal"),
            &"e".repeat(64),
            CALL,
            &chain
        ))
        .err(),
        Some("Locked deployment differs from source. Use deploy --new to archive and redeploy.")
    );
    chain.wrong_address = true;
    assert_eq!(
        p.run(CALL, &chain).err(),
        Some("Deployment identity mismatch.")
    );
    chain.wrong_address = false;
    assert_eq!(
        p.run(&["call", "wrong"], &chain).err(),
        Some("Deployment identity mismatch.")
    );
    assert_eq!(p.run(CALL, &chain).unwrap().public_state, [24]);
    assert_eq!(p.journal().revision("test").unwrap(), "r2");
    assert_eq!(
        p.journal()
            .private_value("test", "claims/used")
            .unwrap()
            .unwrap()["value"],
        "12"
    );
    let restart = Fixture::new();
    assert_eq!(p.run(READ, &restart).err(), Some(RESET));
    restart.height.set(24);
    assert_eq!(
        p.run(READ, &restart).unwrap().deployment.transaction,
        deployed.transaction
    );
    restart.height.set(23);
    assert_eq!(p.run(READ, &restart).err(), Some(RESET));
    restart.height.set(25);
    for height in [21, 23, 24] {
        restart.altered.set(Some(height));
        for args in [READ, CALL, DEPLOY] {
            assert_eq!(p.run(args, &restart).err(), Some(RESET));
        }
    }
    restart.altered.set(None);
    restart.height.set(30);
    p.run(READ, &restart).unwrap();
    restart.height.set(29);
    assert_eq!(p.run(CALL, &restart).err(), Some(RESET));
    restart.inner.identity.borrow_mut().genesis = "a".repeat(64);
    assert_eq!(p.run(READ, &restart).err(), Some(RESET));
    assert_eq!(restart.preparations.get(), 0);
    let path = p.0.join("journal/state.json");
    let mut saved: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    saved["project"]["record"]["deployment"]["revisions"][0]["authority"]["counter"] = 9.into();
    fs::write(path, saved.to_string()).unwrap();
    assert_eq!(
        p.run(READ, &chain).err(),
        Some("Project journal unavailable or inconsistent.")
    );
}

#[test]
fn unanswered_call_blocks_writers_until_read_settles_once() {
    let p = Project::new();
    let chain = Fixture::new();
    p.run(DEPLOY, &chain).unwrap();
    chain.inner.unaccepted.set(Some(|| Observation::Pending));
    assert_eq!(p.run(CALL, &chain).err(), Some(PENDING));
    for args in [CALL, DEPLOY, READ] {
        assert_eq!(p.run(args, &chain).err(), Some(PENDING));
    }
    assert_eq!(chain.preparations.get(), 2);
    assert_eq!(p.journal().revision("test").unwrap(), "r1");
    chain.inner.unaccepted.set(None);
    assert_eq!(p.run(CALL, &chain).err(), Some(PENDING));
    assert_eq!(p.journal().revision("test").unwrap(), "r1");
    for _ in 0..2 {
        p.run(READ, &chain).unwrap();
    }
    assert_eq!(chain.inner.sent.borrow().len(), 2);
    assert_eq!(p.journal().revision("test").unwrap(), "r2");
}

#[test]
fn child_process() {
    let Ok(action) = std::env::var("NOCTIUM_SESSION_TEST") else {
        return;
    };
    let mut chain = Fixture::new();
    let (kind, n) = action.split_once(':').unwrap();
    let args = if kind == "replace" {
        chain.height.set(22);
        chain.preparations.set(1);
        session::STOP_AFTER_RENAME.set(n.parse().unwrap());
        NEW
    } else if kind == "call" {
        chain.height.set(22);
        CALL
    } else {
        DEPLOY
    };
    chain.wait = kind == "hold";
    chain.lose_reply = n == "lost";
    session::KILL_AFTER.set(if chain.lose_reply || kind == "replace" {
        0
    } else {
        n.parse().unwrap()
    });
    let root = std::env::current_dir().unwrap();
    block_on(session::run(
        &root,
        &root.join("journal"),
        &"d".repeat(64),
        args,
        &chain,
    ))
    .unwrap();
}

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

#[test]
fn kill_after_each_sync_then_recover_without_dispatch() {
    for kind in ["deploy", "call"] {
        for n in 1..=9 {
            let p = Project::new();
            let chain = Fixture::new();
            if kind == "call" {
                p.run(DEPLOY, &chain).unwrap();
            }
            let status = p.child(&format!("{kind}:{n}")).output().unwrap().status;
            if n == 9 {
                assert!(status.success());
            } else {
                assert_eq!(status.signal(), Some(libc::SIGKILL), "{kind} {n}");
            }
            let prior = usize::from(kind == "call");
            chain.height.set(if kind == "call" { 24 } else { 22 });
            if n == 1 {
                assert_eq!(
                    p.run(READ, &chain).err(),
                    Some("Attempt cancelled or rejected.")
                );
            } else if n == 2 {
                chain.inner.unaccepted.set(Some(|| Observation::Pending));
                assert_eq!(p.run(READ, &chain).err(), Some(PENDING));
                assert_eq!(p.run(CALL, &chain).err(), Some(PENDING));
                chain.inner.unaccepted.set(Some(|| Observation::Rejected));
                assert_eq!(p.run(READ, &chain).err(), Some("Transaction rejected."));
            } else {
                p.run(READ, &chain).unwrap();
                p.run(READ, &chain).unwrap();
            }
            assert_eq!(
                p.journal().revision("test").unwrap(),
                format!("r{}", prior + usize::from(n > 2))
            );
            assert_eq!(chain.inner.sent.borrow().len(), prior);
        }
    }
}

#[test]
fn killed_inside_submit_recovers_without_a_second_send() {
    let p = Project::new();
    let chain = Fixture::new();
    p.run(DEPLOY, &chain).unwrap();
    let status = p.child("call:lost").output().unwrap().status;
    assert_eq!(status.signal(), Some(libc::SIGKILL));
    chain.height.set(24);
    chain.altered.set(Some(22));
    assert_eq!(p.run(READ, &chain).err(), Some(RESET));
    chain.altered.set(None);
    assert_eq!(p.run(CALL, &chain).err(), Some(PENDING));
    p.run(READ, &chain).unwrap();
    assert_eq!(chain.inner.sent.borrow().len(), 1);
    assert_eq!(p.journal().revision("test").unwrap(), "r2");
}

#[test]
fn missing_receipt_stale_private_revision_and_unscoped_writes_fail_closed() {
    let p = Project::new();
    let chain = Fixture::new();
    p.run(DEPLOY, &chain).unwrap();
    p.run(CALL, &chain).unwrap();
    let journal = p.journal();
    let tx = bound();
    let mut host = runtime('c', tx.contract_address(), "14");
    let attempt = SubmissionAttempt::new(tx, &"c".repeat(64), &mut host).unwrap();
    assert!(matches!(
        block_on(journal.persist(attempt.record(), None)),
        Err(HostFailure)
    ));
    let path = p.0.join("journal/state.json");
    let saved: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let mut lost = saved.clone();
    lost["attempts"]
        .as_object_mut()
        .unwrap()
        .remove(&"b".repeat(64))
        .unwrap();
    fs::write(&path, lost.to_string()).unwrap();
    assert_eq!(
        block_on(session::audit_record(&p.0.join("journal"))).err(),
        Some(BAD_JOURNAL)
    );
    for pointer in ["/namespaces/test/revision", "/receipts", "/attempts"] {
        let mut broken = saved.clone();
        *broken.pointer_mut(pointer).unwrap() = if pointer.ends_with("revision") {
            0.into()
        } else {
            serde_json::json!({})
        };
        fs::write(&path, broken.to_string()).unwrap();
        assert_eq!(
            block_on(session::audit_record(&p.0.join("journal"))).err(),
            Some(BAD_JOURNAL)
        );
        assert_eq!(
            p.run(READ, &chain).err(),
            Some("Project journal unavailable or inconsistent.")
        );
    }
}

#[test]
fn failed_rejection_persist_keeps_the_same_call_pending() {
    let p = Project::new();
    let chain = Fixture::new();
    p.run(DEPLOY, &chain).unwrap();
    chain.inner.unaccepted.set(Some(|| Observation::Rejected));
    chain.inner.submission.set(Submission::Broadcast);
    session::FAIL_PHASE.set(Some(Phase::Rejected));
    assert_eq!(p.run(CALL, &chain).err(), Some(PENDING));
    assert_eq!(session::FAIL_PHASE.get(), None);
    assert_eq!(p.run(CALL, &chain).err(), Some(PENDING));
    let before = p.listing();
    let refused = block_on(session::preview(
        &p.0,
        &p.0.join("journal"),
        &"d".repeat(64),
        "claim",
        &chain,
        async |_, _| panic!("prepared during settlement"),
    ));
    assert_eq!(refused.err(), Some(PENDING));
    assert!(p.listing() == before);
    let phase = || {
        block_on(SubmissionAttempt::recover(&p.journal(), &"b".repeat(64)))
            .unwrap()
            .record()
            .phase()
    };
    assert_eq!(phase(), Phase::Submitted);
    assert_eq!(p.run(READ, &chain).err(), Some("Transaction rejected."));
    assert_eq!(phase(), Phase::Rejected);
    assert_eq!(chain.inner.sent.borrow().len(), 2);
    assert_eq!(p.journal().revision("test").unwrap(), "r1");
}

#[test]
fn rejected_and_unresolved_outcomes_never_commit_private_writes() {
    for outcome in [Observation::Rejected, Observation::FailedInPart] {
        let p = Project::new();
        let chain = Fixture::new();
        p.run(DEPLOY, &chain).unwrap();
        if matches!(outcome, Observation::Rejected) {
            chain.inner.unaccepted.set(Some(|| Observation::Rejected));
            assert_eq!(p.run(CALL, &chain).err(), Some("Transaction rejected."));
            p.run(READ, &chain).unwrap();
        } else {
            chain
                .inner
                .unaccepted
                .set(Some(|| Observation::FailedInPart));
            assert_eq!(
                p.run(CALL, &chain).err(),
                Some("Failed in part. Reconciliation required.")
            );
            chain.inner.unaccepted.set(None);
            for args in [CALL, READ] {
                assert_eq!(
                    p.run(args, &chain).err(),
                    Some("Failed in part. Reconciliation required.")
                );
            }
        }
        assert_eq!(p.journal().revision("test").unwrap(), "r1");
        assert_eq!(chain.inner.sent.borrow().len(), 2);
    }
}

#[test]
fn divergent_finality_refuses_before_private_commit() {
    let p = Project::new();
    let chain = Fixture::new();
    chain.altered.set(Some(22));
    assert_eq!(p.run(DEPLOY, &chain).err(), Some(RESET));
    assert_eq!(p.journal().revision("test").unwrap(), "r0");
    chain.altered.set(None);
    p.run(READ, &chain).unwrap();
    assert_eq!(p.journal().revision("test").unwrap(), "r1");
    assert_eq!(chain.inner.sent.borrow().len(), 1);
}

#[test]
fn blocks_advance_during_prepare_and_read_needs_no_build() {
    let p = Project::new();
    let mut chain = Fixture::new();
    chain.advance = true;
    p.run(DEPLOY, &chain).unwrap();
    chain.inner.unaccepted.set(Some(|| Observation::Pending));
    assert_eq!(p.run(CALL, &chain).err(), Some(PENDING));
    chain.inner.unaccepted.set(None);
    for source in ["", &"f".repeat(64)] {
        let view = block_on(session::run(
            &p.0,
            &p.0.join("journal"),
            source,
            READ,
            &chain,
        ))
        .unwrap();
        assert_eq!(view.public_state, [26]);
    }
    assert_eq!(chain.inner.sent.borrow().len(), 2);
}

#[test]
fn rejected_deployment_does_not_pin_a_build_forever() {
    let p = Project::new();
    let chain = Fixture::new();
    chain.inner.submission.set(Submission::Rejected);
    assert_eq!(
        p.run(DEPLOY, &chain).err(),
        Some("Attempt cancelled or rejected.")
    );
    chain.inner.submission.set(Submission::Broadcast);
    block_on(session::run(
        &p.0,
        &p.0.join("journal"),
        &"e".repeat(64),
        DEPLOY,
        &chain,
    ))
    .unwrap();
    assert_eq!(chain.preparations.get(), 2);
}

#[test]
fn full_journal_still_reads_but_never_prepares() {
    let p = Project::new();
    let chain = Fixture::new();
    p.run(DEPLOY, &chain).unwrap();
    let path = p.0.join("journal/state.json");
    let mut saved: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let entry = saved["attempts"]["a".repeat(64)].clone();
    for i in 1..256 {
        saved["attempts"][format!("{i:064x}")] = entry.clone();
    }
    fs::write(path, saved.to_string()).unwrap();
    assert_eq!(
        p.run(CALL, &chain).err(),
        Some("Journal full. No transaction prepared. Preserve this session.")
    );
    assert_eq!(chain.preparations.get(), 1);
    p.run(READ, &chain).unwrap();
}

const NEW: &[&str] = &["deploy", "--new", "--authority", "locked"];

#[test]
fn review_explicit_new_archives_exact_state_and_refuses_live_pending() {
    let p = Project::new();
    let chain = Fixture::new();
    p.run(DEPLOY, &chain).unwrap();
    chain.inner.unaccepted.set(Some(|| Observation::Pending));
    assert_eq!(p.run(CALL, &chain).err(), Some(PENDING));
    let old = fs::read(p.0.join("journal/state.json")).unwrap();
    assert_eq!(p.run(NEW, &chain).err(), Some(PENDING));
    chain.inner.unaccepted.set(None);
    chain.altered.set(Some(21));
    assert_eq!(p.run(READ, &chain).err(), Some(RESET));
    p.run(NEW, &chain).unwrap();
    let archive = fs::read_dir(&p.0)
        .unwrap()
        .flatten()
        .find(|e| {
            e.file_name()
                .to_string_lossy()
                .starts_with("journal.archive-")
        })
        .unwrap();
    assert_eq!(fs::read(archive.path().join("state.json")).unwrap(), old);
    assert_eq!(p.journal().revision("test").unwrap(), "r1");
}

#[test]
fn review_single_network_needs_no_selectors() {
    assert_eq!(
        Command::parse(&["read", "--network", "local"]).err(),
        Some(USAGE)
    );
    assert_eq!(
        Command::parse(&["call", "x", "--account", "dev-genesis"]).err(),
        Some(USAGE)
    );
}

#[test]
fn review_authority_threshold_and_revision_history() {
    assert!(Command::parse(&["deploy", "--authority", "1", "dev-owner"]).is_ok());
    for args in [
        &["deploy", "--authority", "0", "dev-owner"][..],
        &["deploy", "--authority", "2", "dev-owner"],
        &["deploy", "--authority", "2", "dev-owner", "dev-owner"],
        &["deploy", "--authority", "1", "secret"],
    ] {
        assert_eq!(
            Command::parse(args).err(),
            Some("Choose --authority locked or a positive threshold and distinct public keys.")
        );
    }
    let p = Project::new();
    p.run(DEPLOY, &Fixture::new()).unwrap();
    let state: serde_json::Value =
        serde_json::from_slice(&fs::read(p.0.join("journal/state.json")).unwrap()).unwrap();
    assert_eq!(
        state["project"]["record"]["deployment"]["revisions"][0]["authority"]["counter"],
        0
    );
}

#[test]
fn review_public_assertion_only() {
    let p = Project::new();
    let chain = Fixture::new();
    p.run(DEPLOY, &chain).unwrap();
    assert_eq!(
        p.run(&["call", "denied"], &chain).err(),
        Some("insufficient quota")
    );
    assert_eq!(
        p.run(&["call", "internal"], &chain).err(),
        Some("Preparation refused.")
    );
}

#[test]
fn review_terminal_outcome_is_not_an_open_attempt() {
    type Outcome = (fn() -> Observation, &'static str);
    let outcomes: [Outcome; 3] = [
        (
            || Observation::FailedInPart,
            "Failed in part. Reconciliation required.",
        ),
        (
            || Observation::Merged,
            "Merged transaction. Reconciliation required.",
        ),
        (
            || Observation::Superseded,
            "State superseded. Reconciliation required.",
        ),
    ];
    for (outcome, reason) in outcomes {
        let p = Project::new();
        let chain = Fixture::new();
        p.run(DEPLOY, &chain).unwrap();
        chain.inner.unaccepted.set(Some(outcome));
        assert_eq!(p.run(CALL, &chain).err(), Some(reason));
        let state: serde_json::Value =
            serde_json::from_slice(&fs::read(p.0.join("journal/state.json")).unwrap()).unwrap();
        assert!(state["project"]["record"]["pending"].is_null());
        chain.inner.unaccepted.set(None);
        assert_eq!(p.run(READ, &chain).err(), Some(reason));
        assert_eq!(p.journal().revision("test").unwrap(), "r1");
    }
}

#[test]
fn review_source_edit_names_archive_without_changing_history() {
    let p = Project::new();
    fs::write(p.0.join("Contract.lean"), "first").unwrap();
    let chain = Fixture::new();
    let original = p.run(DEPLOY, &chain).unwrap().deployment;
    fs::write(p.0.join("Contract.lean"), "second").unwrap();
    assert!(
        p.run(CALL, &chain)
            .err()
            .is_some_and(|e| e.contains("deploy --new"))
    );
    assert_eq!(
        p.run(READ, &chain).unwrap().deployment.transaction,
        original.transaction
    );
    let before = p.listing();
    assert_eq!(
        p.run(NEW, &chain).err(),
        Some("Contract.lean differs from the built contract. Build it again. Nothing sent.")
    );
    assert_eq!((p.listing(), chain.approvals.get()), (before, 1));
    chain.source.set("second");
    let next = p.run(NEW, &chain).unwrap().deployment;
    assert_ne!(original.transaction, next.transaction);
}

#[test]
fn review_terminal_with_verified_no_effect_releases_next_command() {
    let p = Project::new();
    let chain = Fixture::new();
    p.run(DEPLOY, &chain).unwrap();
    chain.height.set(24);
    chain
        .inner
        .unaccepted
        .set(Some(|| Observation::FailedInPart));
    assert_eq!(
        p.run(CALL, &chain).err(),
        Some("Failed in part. Finalized without contract changes.")
    );
    chain.inner.unaccepted.set(None);
    p.run(READ, &chain).unwrap();
    assert_eq!(p.journal().revision("test").unwrap(), "r1");
    p.run(CALL, &chain).unwrap();
    assert_eq!(p.journal().revision("test").unwrap(), "r2");
}

fn structural_faults(value: &serde_json::Value, check: &mut dyn FnMut(serde_json::Value)) {
    use serde_json::Value as J;
    match value {
        J::Object(map) => {
            let mut added = value.clone();
            added["unexpected"] = J::Null;
            check(added);
            for (key, child) in map {
                let mut removed = value.clone();
                removed.as_object_mut().unwrap().remove(key);
                check(removed);
                let mut changed = value.clone();
                changed[key] = if child.is_null() {
                    J::Bool(false)
                } else {
                    J::Null
                };
                check(changed);
                structural_faults(child, &mut |fault| {
                    let mut changed = value.clone();
                    changed[key] = fault;
                    check(changed);
                });
            }
        }
        J::Array(items) => {
            let mut added = value.clone();
            added.as_array_mut().unwrap().push(J::Null);
            check(added);
            for (i, child) in items.iter().enumerate() {
                let mut removed = value.clone();
                removed.as_array_mut().unwrap().remove(i);
                check(removed);
                let mut changed = value.clone();
                changed[i] = J::Null;
                check(changed);
                structural_faults(child, &mut |fault| {
                    let mut changed = value.clone();
                    changed[i] = fault;
                    check(changed);
                });
            }
        }
        _ => {}
    }
}

#[test]
fn network_file_checks_each_field() {
    let file = serde_json::json!({"networks":{"local":Network::default()}});
    structural_faults(&file, &mut |fault| {
        let expected = if fault["networks"]
            .as_object()
            .is_some_and(|names| names.keys().any(|key| key != "local"))
        {
            "Only local is enabled."
        } else {
            INVALID_NETWORK
        };
        assert_eq!(
            Network::parse(&serde_json::to_vec(&fault).unwrap()).err(),
            Some(expected)
        );
    });
}

#[test]
fn owner_and_threshold_roundtrip_in_public_audit_only() {
    let mut rng = StdRng::seed_from_u64(711);
    let mut keys = vec![];
    for _ in 0..3 {
        let key = base_crypto::schnorr::SigningKey::sample(&mut rng).verifying_key();
        let mut bytes = vec![];
        serialize::Serializable::serialize(&key, &mut bytes).unwrap();
        keys.push(format!("schnorr:{}", hex::encode(bytes)));
    }
    for (threshold, committee) in [
        ("1", vec!["dev-owner"]),
        ("2", keys.iter().map(String::as_str).collect()),
    ] {
        let p = Project::new();
        let chain = Fixture::new();
        let mut args = vec!["deploy", "--authority", threshold];
        args.extend(committee.iter().copied());
        let deployed = p.run(&args, &chain).unwrap();
        p.run(CALL, &chain).unwrap();
        let public = block_on(session::audit_record(&p.0.join("journal"))).unwrap();
        assert_eq!(public["address"], deployed.deployment.address);
        let row = &public["revisions"][0];
        assert_eq!(row["transaction"], deployed.deployment.transaction);
        assert_eq!(
            row["authority"]["threshold"],
            threshold.parse::<u32>().unwrap()
        );
        assert_eq!(
            row["authority"]["committee"].as_array().unwrap().len(),
            committee.len()
        );
        assert_eq!(row["authority"]["counter"], 0);
        assert_eq!(row["block"]["height"], "21");
        assert_eq!(row["bundle"], "d".repeat(64));
        assert!(!public.to_string().contains("context"));
        assert!(!public.to_string().contains("claims/used"));
    }
}

#[test]
fn deployment_record_checks_each_field() {
    let p = Project::new();
    let chain = Fixture::new();
    p.run(&["deploy", "--authority", "1", "dev-owner"], &chain)
        .unwrap();
    let file = p.0.join("journal/state.json");
    let saved: serde_json::Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
    structural_faults(&saved["project"], &mut |fault| {
        let mut changed = saved.clone();
        changed["project"] = fault;
        fs::write(&file, serde_json::to_vec(&changed).unwrap()).unwrap();
        assert_eq!(p.run(READ, &chain).err(), Some(BAD_JOURNAL));
    });
}

#[test]
fn positional_networks_are_refused() {
    let n = serde_json::to_value(Network::default()).unwrap();
    for v in [
        serde_json::json!([[n]]),
        serde_json::json!({"networks":[n]}),
        serde_json::json!({"networks":{"local":[n["genesis"],n["rpc"],n["ledger"],n["zkir"]]}}),
    ] {
        assert_eq!(
            Network::parse(&serde_json::to_vec(&v).unwrap()).err(),
            Some(INVALID_NETWORK)
        );
    }
}

#[test]
fn rolled_back_private_cas_preserves_pending_on_first_read() {
    for n in [6, 7] {
        let p = Project::new();
        let chain = Fixture::new();
        p.run(DEPLOY, &chain).unwrap();
        let path = p.0.join("journal/state.json");
        let old: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        assert_eq!(
            p.child(&format!("call:{n}"))
                .output()
                .unwrap()
                .status
                .signal(),
            Some(libc::SIGKILL)
        );
        let mut saved: serde_json::Value =
            serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        assert_eq!(saved["namespaces"]["test"]["revision"], 2);
        saved["namespaces"] = old["namespaces"].clone();
        fs::write(&path, saved.to_string()).unwrap();
        chain.height.set(24);
        assert_eq!(p.run(READ, &chain).err(), Some(BAD_JOURNAL));
        let after: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        assert!(after["project"]["record"]["pending"].is_object());
    }
}

#[test]
fn settlement_space_is_reserved_before_sending() {
    let p = Project::new();
    let chain = Fixture::new();
    p.run(DEPLOY, &chain).unwrap();
    let path = p.0.join("journal/state.json");
    let old = fs::read(&path).unwrap();
    let probe = Fixture::new();
    probe.height.set(22);
    probe.inner.unaccepted.set(Some(|| Observation::Pending));
    assert_eq!(p.run(CALL, &probe).err(), Some(PENDING));
    let limit = fs::metadata(&path).unwrap().len() as usize + 32;
    fs::write(&path, old).unwrap();
    let chain = Fixture::new();
    chain.height.set(22);
    session::BYTE_LIMIT.set(limit);
    let result = p.run(CALL, &chain);
    session::BYTE_LIMIT.set(128 * 1024 * 1024);
    assert_eq!(
        result.err(),
        Some("Journal lacks space for settlement. Nothing sent.")
    );
    assert!(chain.inner.sent.borrow().is_empty());
    p.run(READ, &chain).unwrap();
}

#[test]
fn project_session_characterizes_errors_and_effect_order() {
    let project = Project::new();
    let mut chain = Fixture::new();

    assert_eq!(
        project.run(&["node", "start"], &chain).err(),
        Some("Node management requires the local supervisor.")
    );
    assert_eq!(chain.preparations.get(), 0);
    assert_eq!(chain.approvals.get(), 0);
    assert!(chain.inner.sent.borrow().is_empty());
    assert!(!project.0.join("journal").exists());

    let deployed = project.run(DEPLOY, &chain).unwrap();
    assert_eq!(deployed.public_state, [22]);
    assert_eq!(chain.preparations.get(), 1);
    assert_eq!(chain.approvals.get(), 1);
    assert_eq!(chain.inner.sent.borrow().len(), 1);
    assert_eq!(project.journal().revision("test").unwrap(), "r1");

    chain.wrong_address = true;
    assert_eq!(
        project.run(CALL, &chain).err(),
        Some("Deployment identity mismatch.")
    );
    assert_eq!(chain.preparations.get(), 2);
    assert_eq!(chain.approvals.get(), 1);
    assert_eq!(chain.inner.sent.borrow().len(), 1);
    assert_eq!(project.journal().revision("test").unwrap(), "r1");

    chain.wrong_address = false;
    assert_eq!(
        project.run(&["call", "denied"], &chain).err(),
        Some("insufficient quota")
    );
    assert_eq!(chain.preparations.get(), 2);
    assert_eq!(chain.approvals.get(), 1);
    assert_eq!(chain.inner.sent.borrow().len(), 1);
    assert_eq!(project.journal().revision("test").unwrap(), "r1");

    let called = project.run(CALL, &chain).unwrap();
    assert_eq!(called.public_state, [24]);
    assert_eq!(chain.preparations.get(), 3);
    assert_eq!(chain.approvals.get(), 2);
    assert_eq!(chain.inner.sent.borrow().len(), 2);
    assert_eq!(project.journal().revision("test").unwrap(), "r2");
}

#[test]
fn failed_first_persist_keeps_the_old_session() {
    let p = Project::new();
    let chain = Fixture::new();
    let old = p.run(DEPLOY, &chain).unwrap().deployment;
    let before = p.listing();
    session::FAIL_PHASE.set(Some(Phase::Prepared));
    assert_eq!(
        p.run(NEW, &chain).err(),
        Some("Project journal unavailable or inconsistent.")
    );
    assert_eq!(session::FAIL_PHASE.get(), None);
    assert!(before == p.listing());
    assert_eq!(p.run(READ, &chain).unwrap().deployment.address, old.address);
    assert_eq!(chain.inner.sent.borrow().len(), 1);
}

#[test]
fn interrupted_replacement_recovers_after_each_rename() {
    for step in 1..=3 {
        let p = Project::new();
        let chain = Fixture::new();
        let old = p.run(DEPLOY, &chain).unwrap().deployment;
        let original = fs::read(p.0.join("journal/state.json")).unwrap();
        assert_eq!(
            p.child(&format!("replace:{step}"))
                .output()
                .unwrap()
                .status
                .code(),
            Some(72)
        );
        if step == 1 {
            assert_eq!(p.run(READ, &chain).unwrap().deployment.address, old.address);
            assert!(fs::read(p.0.join("journal/state.json")).unwrap() == original);
        } else {
            assert_eq!(
                p.run(READ, &chain).err(),
                Some("Attempt cancelled or rejected.")
            );
            assert!(p.listing().iter().any(|(name, bytes)| name.starts_with("journal.archive-") && *bytes == original));
            let attempt =
                block_on(SubmissionAttempt::recover(&p.journal(), &"c".repeat(64))).unwrap();
            assert_eq!(attempt.record().phase(), Phase::Cancelled);
        }
        assert_eq!(chain.inner.sent.borrow().len(), 1);
    }
}

#[test]
fn a_declined_or_malformed_new_deployment_leaves_the_session_in_place() {
    let p = Project::new();
    let mut chain = Fixture::new();
    p.run(DEPLOY, &chain).unwrap();
    let before = p.listing();
    chain.approve = false;
    assert_eq!(p.run(NEW, &chain).err(), Some("Dispatch refused."));
    assert_eq!(p.listing(), before);
    chain.approve = true;
    for args in [
        &["deploy", "--authority", "locked", "--new"][..],
        &["deploy", "--new", "--authority", "locked", "--new"],
        &["deploy", "--new", "--authority"],
    ] {
        assert_eq!(
            p.run(args, &chain).err(),
            Some("Choose --authority locked or a positive threshold and distinct public keys.")
        );
        assert_eq!(p.listing(), before);
    }
    chain.unlocked = true;
    assert_eq!(
        p.run(NEW, &chain).err(),
        Some("Deployment identity mismatch.")
    );
    assert_eq!(p.listing(), before);
    assert_eq!(chain.inner.sent.borrow().len(), 1);
    chain.unlocked = false;
    p.run(NEW, &chain).unwrap();
    assert_eq!(p.listing().len(), before.len() + 1);
    assert!(p.0.join("journal/retained").exists());
}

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
