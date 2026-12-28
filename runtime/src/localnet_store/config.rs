use serde::{Deserialize, Serialize};
use std::{fs, io::ErrorKind, path::Path};

pub type Result<T> = std::result::Result<T, &'static str>;
const LOCAL_ONLY: &str = "Only local is enabled.";
const INVALID: &str = "Invalid noctium.networks.json. Expected only the pinned local network.";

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
            genesis: crate::localnet::DEVELOPMENT_GENESIS.into(),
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
        let path = project.join("noctium.networks.json");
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

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Authority {
    pub threshold: u32,
    pub committee: Vec<String>,
    pub counter: u32,
}

const INVALID_AUTHORITY: &str =
    "Choose --authority locked or a positive threshold and distinct public keys.";

impl Authority {
    pub fn native(&self) -> Result<onchain_runtime::state::ContractMaintenanceAuthority> {
        use onchain_runtime::state::{
            ContractMaintenanceAuthority, ContractMaintenanceVerifyingKey as Key,
        };
        use serialize::Deserializable;
        if self.threshold == 0 || self.threshold as usize > self.committee.len().max(1) {
            return Err(INVALID_AUTHORITY);
        }
        let mut committee = Vec::new();
        for text in &self.committee {
            let (kind, encoded) = text.split_once(':').ok_or(INVALID_AUTHORITY)?;
            let bytes = hex::decode(encoded).map_err(|_| INVALID_AUTHORITY)?;
            if hex::encode(&bytes) != encoded {
                return Err(INVALID_AUTHORITY);
            }
            let mut input = bytes.as_slice();
            let key = match (kind, bytes.len()) {
                ("schnorr", 32) => Key::Schnorr(
                    <base_crypto::schnorr::VerifyingKey as Deserializable>::deserialize(
                        &mut input, 0,
                    )
                    .map_err(|_| INVALID_AUTHORITY)?,
                ),
                ("ecdsa", 33) => Key::ECDSA(
                    <base_crypto::ecdsa::VerifyingKey as Deserializable>::deserialize(
                        &mut input, 0,
                    )
                    .map_err(|_| INVALID_AUTHORITY)?,
                ),
                _ => return Err(INVALID_AUTHORITY),
            };
            if committee.contains(&key) {
                return Err(INVALID_AUTHORITY);
            }
            committee.push(key);
        }
        Ok(ContractMaintenanceAuthority {
            committee,
            threshold: self.threshold,
            counter: self.counter,
        })
    }

    fn parse(words: &[&str]) -> Result<Self> {
        use rand::SeedableRng;
        let [first, keys @ ..] = words else {
            return Err(INVALID_AUTHORITY);
        };
        if *first == "locked" && keys.is_empty() {
            return Ok(Self {
                threshold: 1,
                committee: vec![],
                counter: 0,
            });
        }
        let threshold = first.parse::<u32>().map_err(|_| INVALID_AUTHORITY)?;
        if threshold.to_string() != *first || keys.is_empty() {
            return Err(INVALID_AUTHORITY);
        }
        let mut committee = Vec::new();
        for key in keys {
            if *key == "dev-owner" {
                let mut rng = rand::rngs::StdRng::seed_from_u64(191);
                let public = base_crypto::schnorr::SigningKey::sample(&mut rng).verifying_key();
                let mut bytes = Vec::new();
                serialize::Serializable::serialize(&public, &mut bytes)
                    .map_err(|_| INVALID_AUTHORITY)?;
                committee.push(format!("schnorr:{}", hex::encode(bytes)));
            } else {
                committee.push((*key).to_owned());
            }
        }
        let authority = Self {
            threshold,
            committee,
            counter: 0,
        };
        authority.native()?;
        Ok(authority)
    }
}

#[derive(Debug, Eq, PartialEq)]
pub enum Command {
    Start,
    Stop,
    Status,
    Deploy { authority: Authority, new: bool },
    Call(String),
    Read,
}

impl Command {
    pub fn parse(args: &[&str]) -> Result<Self> {
        match args {
            ["node", "start"] => Ok(Self::Start),
            ["node", "stop"] => Ok(Self::Stop),
            ["node", "status"] => Ok(Self::Status),
            ["deploy", rest @ ..] => {
                let (new, words) = match rest {
                    ["--new", "--authority", words @ ..] | ["--authority", words @ .., "--new"] => {
                        (true, words)
                    }
                    ["--authority", words @ ..] => (false, words),
                    _ => return Err(INVALID_AUTHORITY),
                };
                Ok(Self::Deploy {
                    authority: Authority::parse(words)?,
                    new,
                })
            }
            ["read"] => Ok(Self::Read),
            ["call", op] if valid_operation(op) => Ok(Self::Call((*op).into())),
            _ => Err(
                "Expected node start|stop|status, deploy [--new] --authority ..., call <operation> or read.",
            ),
        }
    }
}
pub(super) fn valid_operation(op: &str) -> bool {
    op.len() <= 128
        && op.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && op.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
