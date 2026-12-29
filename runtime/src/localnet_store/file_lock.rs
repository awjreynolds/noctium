use crate::client::HostFailure;
use std::{
    fs::{File, TryLockError},
    time::{Duration, Instant},
};

pub(in crate::localnet) struct FileLock(File);

impl FileLock {
    #[expect(
        clippy::disallowed_methods,
        reason = "FileLock gives the lock back when it is dropped"
    )]
    pub(in crate::localnet) fn exclusive(
        file: File,
        deadline: Instant,
    ) -> Result<Self, HostFailure> {
        while let Err(refusal) = file.try_lock() {
            if matches!(refusal, TryLockError::Error(_)) || Instant::now() >= deadline {
                return Err(HostFailure);
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        Ok(Self(file))
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "FileLock gives the lock back when it is dropped"
    )]
    pub(in crate::localnet) fn shared(file: File) -> Result<Self, HostFailure> {
        file.try_lock_shared().map_err(|_| HostFailure)?;
        Ok(Self(file))
    }
}

impl Drop for FileLock {
    fn drop(&mut self) {
        if let Err(error) = self.0.unlock() {
            eprintln!("Cannot release a journal lock: {error}");
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::FileLock;
    use crate::client::{HostFailure, tests::forked_child::ForkedChild};
    use std::{fs::File, path::PathBuf, time::Instant};

    struct LockPath(PathBuf);
    impl LockPath {
        fn new() -> Self {
            let name = format!("noctium-lock-{:032x}", rand::random::<u128>());
            let path = std::env::temp_dir().join(name);
            File::create_new(&path).unwrap();
            Self(path)
        }
        fn exclusive(&self) -> Result<FileLock, HostFailure> {
            FileLock::exclusive(File::open(&self.0).unwrap(), Instant::now())
        }
        fn shared(&self) -> Result<FileLock, HostFailure> {
            FileLock::shared(File::open(&self.0).unwrap())
        }
    }
    impl Drop for LockPath {
        fn drop(&mut self) {
            std::fs::remove_file(&self.0).unwrap();
        }
    }

    #[test]
    fn a_dropped_lock_is_free_while_a_forked_child_has_its_file() {
        let path = LockPath::new();
        for lock in [LockPath::exclusive, LockPath::shared] {
            let held = lock(&path).ok().unwrap();
            let child = ForkedChild::before_exec();
            assert!(matches!(path.exclusive(), Err(HostFailure)));
            drop(held);
            assert!(path.exclusive().is_ok());
            child.finish();
        }
    }

    #[test]
    fn an_exclusive_lock_refuses_both_kinds_and_a_shared_one_only_the_exclusive() {
        let path = LockPath::new();
        let held = path.exclusive().ok().unwrap();
        assert!(matches!(path.exclusive(), Err(HostFailure)));
        assert!(matches!(path.shared(), Err(HostFailure)));
        drop(held);
        let held = path.shared().ok().unwrap();
        assert!(matches!(path.exclusive(), Err(HostFailure)));
        assert!(path.shared().is_ok());
        drop(held);
        assert!(path.exclusive().is_ok());
    }
}
