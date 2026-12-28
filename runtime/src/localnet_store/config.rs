use serde::{Deserialize, Serialize};
use std::{fs, io::ErrorKind, path::Path};

pub type Result<T> = std::result::Result<T, &'static str>;
const LOCAL_ONLY: &str = "Only local is enabled.";
const INVALID: &str = "Invalid noctium.json. Expected only the pinned local network.";

#[derive(Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Network {
    pub genesis: String,
    pub rpc: String,
    pub ledger: String,
    pub zkir: String,
}

impl Default for Network {
    fn default() -> Self {
        Self {
            genesis: "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf".into(),
            rpc: "http://127.0.0.1:9944".into(),
            ledger: "10.1.0.0-rc.2".into(),
            zkir: crate::profile::RELEASE.into(),
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Project {
    networks: Networks,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Networks {
    local: Network,
}

impl Network {
    pub fn load(project: &Path) -> Result<Self> {
        let path = project.join("noctium.json");
        match fs::symlink_metadata(&path) {
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(Self::default()),
            Ok(meta) if meta.is_file() && meta.len() <= 4096 => (),
            _ => return Err(INVALID),
        }
        Self::parse(&fs::read(path).map_err(|_| INVALID)?)
    }

    pub fn parse(bytes: &[u8]) -> Result<Self> {
        let project: Project = serde_json::from_slice(bytes).map_err(|_| {
            if serde_json::from_slice::<serde_json::Value>(bytes)
                .ok()
                .and_then(|v| {
                    v["networks"]
                        .as_object()
                        .map(|m| m.keys().any(|k| k != "local"))
                })
                == Some(true)
            {
                LOCAL_ONLY
            } else {
                INVALID
            }
        })?;
        let network = project.networks.local;
        if network != Self::default() {
            return Err(INVALID);
        }
        Ok(network)
    }
}

#[derive(Debug, Eq, PartialEq)]
pub enum Command {
    Start,
    Stop,
    Status,
    DeployLocked,
    Call(String),
    Read,
}

impl Command {
    pub fn parse(args: &[&str]) -> Result<Self> {
        let usage =
            "Expected node start|stop|status, deploy --authority locked, call <operation> or read.";
        let (command, options) = match args {
            ["node", "start", rest @ ..] => (Self::Start, rest),
            ["node", "stop", rest @ ..] => (Self::Stop, rest),
            ["node", "status", rest @ ..] => (Self::Status, rest),
            ["deploy", rest @ ..] => (Self::DeployLocked, rest),
            ["read", rest @ ..] => (Self::Read, rest),
            ["call", op, rest @ ..] if valid_operation(op) => (Self::Call((*op).into()), rest),
            _ => return Err(usage),
        };
        let mut network = false;
        let mut authority = false;
        let mut account = false;
        let writer = matches!(command, Self::DeployLocked | Self::Call(_));
        for pair in options.chunks(2) {
            match pair {
                ["--network", "local"] if !network => network = true,
                ["--network", name] if *name != "local" => return Err(LOCAL_ONLY),
                ["--authority", "locked"] if command == Self::DeployLocked && !authority => {
                    authority = true
                }
                ["--account", "dev-genesis"] if writer && !account => account = true,
                _ => return Err(usage),
            }
        }
        if command == Self::DeployLocked && !authority {
            return Err("Choose --authority locked. Verifier replacement will be disabled.");
        }
        Ok(command)
    }
}

pub(super) fn valid_operation(op: &str) -> bool {
    op.len() <= 128
        && op.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && op.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
