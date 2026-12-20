use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    env,
    fs::{self, OpenOptions},
    io::{self, Read, Write},
    os::{
        fd::{AsRawFd, RawFd},
        unix::fs::{OpenOptionsExt, PermissionsExt},
    },
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    thread,
    time::{Duration, Instant},
};

// The staged driver and its generated SDK imports are checked before the funded run.
const DRIVER_SHA256: &str = "7c84510f3ec37b4b6e852e8e4a5108f77e200703f2913557cb1e0a701d22e2e8";
const DRIVER_LIMIT: usize = 64 * 1024;
const FRAME_LIMIT: usize = 4096;
const TIMEOUT: Duration = Duration::from_secs(20);

pub(super) struct Client {
    child: Child,
    pending: Vec<u8>,
}

impl Client {
    pub(super) fn start(script: &Path) -> Result<Self> {
        let script = script
            .canonicalize()
            .context("resolve SDK inspect driver")?;
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(&script)
            .context("open SDK inspect driver")?;
        ensure!(
            file.metadata()?.is_file(),
            "SDK inspect driver must be a regular file"
        );
        let mut source = Vec::new();
        file.take((DRIVER_LIMIT + 1) as u64)
            .read_to_end(&mut source)
            .context("read SDK inspect driver")?;
        ensure!(
            source.len() <= DRIVER_LIMIT && hex::encode(Sha256::digest(&source)) == DRIVER_SHA256,
            "SDK inspect driver digest"
        );
        let source = std::str::from_utf8(&source)
            .map_err(|_| anyhow::anyhow!("SDK inspect driver UTF-8"))?;
        let child = Command::new(node_executable()?)
            .args(["--input-type=module", "--eval", source])
            .current_dir(script.parent().context("SDK inspect driver directory")?)
            .env_clear()
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .context("start SDK inspect driver")?;
        let client = Self {
            child,
            pending: Vec::with_capacity(FRAME_LIMIT),
        };
        nonblocking(client.child.stdin.as_ref().context("SDK inspect stdin")?)?;
        nonblocking(client.child.stdout.as_ref().context("SDK inspect stdout")?)?;
        Ok(client)
    }

    pub(super) fn send(&mut self, value: &Value) -> Result<()> {
        let mut frame =
            serde_json::to_vec(value).map_err(|_| anyhow::anyhow!("encode SDK inspect request"))?;
        ensure!(frame.len() < FRAME_LIMIT, "SDK inspect request too long");
        frame.push(b'\n');
        let input = self.child.stdin.as_mut().context("SDK inspect stdin")?;
        let fd = input.as_raw_fd();
        let deadline = Instant::now() + TIMEOUT;
        let mut remaining = frame.as_slice();
        while !remaining.is_empty() {
            let written = timed_io(fd, libc::POLLOUT, deadline, || input.write(remaining))
                .context("write SDK inspect request")?;
            ensure!(written > 0, "SDK inspect request write made no progress");
            remaining = &remaining[written..];
        }
        Ok(())
    }

    pub(super) fn receive(&mut self) -> Result<Value> {
        let deadline = Instant::now() + TIMEOUT;
        let mut chunk = [0; FRAME_LIMIT];
        loop {
            if let Some(end) = self.pending.iter().position(|byte| *byte == b'\n') {
                let result = serde_json::from_slice(&self.pending[..end])
                    .map_err(|_| anyhow::anyhow!("invalid SDK inspect response JSON"))?;
                self.pending.drain(..=end);
                return Ok(result);
            }
            let available = FRAME_LIMIT - self.pending.len();
            ensure!(available > 0, "SDK inspect response too long");
            let read = self.read(&mut chunk[..available], deadline)?;
            ensure!(read > 0, "SDK inspect response ended before newline");
            self.pending.extend_from_slice(&chunk[..read]);
        }
    }

    pub(super) fn finish(mut self) -> Result<()> {
        drop(self.child.stdin.take());
        let deadline = Instant::now() + TIMEOUT;
        ensure!(
            self.pending.is_empty() && self.read(&mut [0], deadline)? == 0,
            "trailing SDK inspect output"
        );

        loop {
            if let Some(exit) = self.child.try_wait().context("poll SDK inspect driver")? {
                ensure!(exit.success(), "SDK inspect driver failed ({exit})");
                return Ok(());
            }
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                bail!("SDK inspect driver exit timed out");
            }
            thread::sleep(Duration::from_millis(10).min(remaining));
        }
    }

    fn read(&mut self, buffer: &mut [u8], deadline: Instant) -> Result<usize> {
        let output = self.child.stdout.as_mut().context("SDK inspect stdout")?;
        timed_io(output.as_raw_fd(), libc::POLLIN, deadline, || {
            output.read(buffer)
        })
        .context("read SDK inspect response")
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        drop(self.child.stdin.take());
        if !matches!(self.child.try_wait(), Ok(Some(_))) {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}

fn node_executable() -> Result<PathBuf> {
    let path = env::var_os("PATH").context("SDK inspect Node requires PATH")?;
    env::split_paths(&path)
        .filter(|dir| dir.is_absolute())
        .map(|dir| dir.join("node"))
        .find(|path| {
            fs::metadata(path)
                .is_ok_and(|info| info.is_file() && info.permissions().mode() & 0o111 != 0)
        })
        .context("SDK inspect Node executable missing")
}

fn nonblocking(pipe: &impl AsRawFd) -> Result<()> {
    let fd = pipe.as_raw_fd();
    // The caller holds the child pipe open throughout both fcntl calls.
    let flags = unsafe { libc::fcntl(fd, libc::F_GETFL) };
    if flags == -1 || unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) } == -1 {
        return Err(io::Error::last_os_error()).context("configure SDK inspect pipe");
    }
    Ok(())
}

fn timed_io<T>(
    fd: RawFd,
    event: libc::c_short,
    deadline: Instant,
    mut operation: impl FnMut() -> io::Result<T>,
) -> io::Result<T> {
    let mut pipe = libc::pollfd {
        fd,
        events: event,
        revents: 0,
    };
    loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Err(io::ErrorKind::TimedOut.into());
        }
        let millis = remaining.as_millis().max(1) as libc::c_int;
        // The pipe remains open in the caller. poll receives a single initialized descriptor.
        let ready = unsafe { libc::poll(&mut pipe, 1, millis) };
        if ready == 0 {
            continue;
        }
        if ready < 0 {
            let error = io::Error::last_os_error();
            if error.kind() == io::ErrorKind::Interrupted {
                continue;
            }
            return Err(error);
        }
        // On hangup or a pipe error, the operation yields EOF or the matching I/O error.
        match operation() {
            Err(error)
                if matches!(
                    error.kind(),
                    io::ErrorKind::Interrupted | io::ErrorKind::WouldBlock
                ) => {}
            result => return result,
        }
    }
}
