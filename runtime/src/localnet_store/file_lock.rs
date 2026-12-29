use crate::client::HostFailure;
use std::{
    fs::{File, TryLockError},
    time::{Duration, Instant},
};

pub(in crate::localnet) struct FileLock {
    file: File,
    owner: u32,
}

impl FileLock {
    fn taken(file: File) -> Self {
        Self {
            file,
            owner: std::process::id(),
        }
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "FileLock gives the lock back when its owner drops it"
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
        Ok(Self::taken(file))
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "FileLock gives the lock back when its owner drops it"
    )]
    pub(in crate::localnet) fn shared(file: File) -> Result<Self, HostFailure> {
        file.try_lock_shared().map_err(|_| HostFailure)?;
        Ok(Self::taken(file))
    }
}

impl Drop for FileLock {
    fn drop(&mut self) {
        if self.owner != std::process::id() {
            return;
        }
        if let Err(error) = self.file.unlock() {
            eprintln!("Cannot release a journal lock: {error}");
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::FileLock;
    use crate::client::{HostFailure, tests::forked_child::ForkedChild};
    use std::{fs::File, mem::ManuallyDrop, path::PathBuf, time::Instant};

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

    fn drop_in_forked_child(held: &mut ManuallyDrop<FileLock>) {
        let child = unsafe { libc::fork() };
        if child == 0 {
            unsafe {
                ManuallyDrop::drop(held);
                libc::_exit(0);
            }
        }
        assert!(child > 0);
        let mut status = -1;
        assert_eq!(unsafe { libc::waitpid(child, &raw mut status, 0) }, child);
        assert_eq!(status, 0);
    }

    fn check_child_drop(take: fn(&LockPath) -> Result<FileLock, HostFailure>) {
        let path = LockPath::new();
        let mut held = ManuallyDrop::new(take(&path).ok().unwrap());
        drop_in_forked_child(&mut held);
        assert!(matches!(path.exclusive(), Err(HostFailure)));
        drop(ManuallyDrop::into_inner(held));
        assert!(path.exclusive().is_ok());
    }

    #[test]
    fn a_forked_child_that_drops_an_exclusive_lock_leaves_it_with_its_owner() {
        check_child_drop(LockPath::exclusive);
    }

    #[test]
    fn a_forked_child_that_drops_a_shared_lock_leaves_it_with_its_owner() {
        check_child_drop(LockPath::shared);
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
