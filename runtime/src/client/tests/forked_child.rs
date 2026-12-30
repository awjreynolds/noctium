use std::{
    io::{Error, PipeWriter, Read, Write, pipe},
    os::{fd::AsRawFd, unix::process::CommandExt},
    process::{Command, ExitStatus},
    thread::{self, JoinHandle},
};

pub(crate) struct ForkedChild {
    gate: Option<PipeWriter>,
    parent: Option<JoinHandle<std::io::Result<ExitStatus>>>,
}

impl ForkedChild {
    pub(crate) fn before_exec() -> Self {
        let (mut forked, mut report) = pipe().unwrap();
        let (mut wait, gate) = pipe().unwrap();
        let gate_copy = gate.as_raw_fd();
        let parent = thread::spawn(move || {
            let mut command = Command::new("true");
            unsafe {
                command.pre_exec(move || {
                    if libc::close(gate_copy) != 0 {
                        return Err(Error::last_os_error());
                    }
                    report.write_all(&[1])?;
                    wait.read_exact(&mut [0])
                });
            }
            command.status()
        });
        forked.read_exact(&mut [0]).unwrap();
        Self {
            gate: Some(gate),
            parent: Some(parent),
        }
    }

    pub(crate) fn finish(mut self) {
        self.gate.take().unwrap().write_all(&[1]).unwrap();
        let status = self.parent.take().unwrap().join().unwrap().unwrap();
        assert!(status.success());
    }
}
