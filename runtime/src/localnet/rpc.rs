use super::{
    codec::{hash_text, hex_bytes},
    error::{Error, Result, check},
    metadata::Metadata,
};
use crate::client::ChainIdentity;
use frame_metadata::{RuntimeMetadata, RuntimeMetadataPrefixed};
use parity_scale_codec::{Compact, Decode};
use reqwest::blocking::Client;
use serde_json::{Value as Json, json};
use std::{io::Read, time::Duration};

pub struct Rpc {
    client: Client,
    pub(super) endpoint: reqwest::Url,
    max_response: usize,
}

impl Rpc {
    pub fn new(endpoint: &str, timeout: Duration, max_response: usize) -> Result<Self> {
        let endpoint = reqwest::Url::parse(endpoint).map_err(|_| Error::Policy)?;
        check(
            matches!(endpoint.scheme(), "http" | "https")
                && endpoint.username().is_empty()
                && endpoint.password().is_none()
                && timeout >= Duration::from_millis(1)
                && timeout <= Duration::from_secs(120)
                && (1024..=64 * 1024 * 1024).contains(&max_response),
            Error::Policy,
        )?;
        let client = Client::builder()
            .no_proxy()
            .redirect(reqwest::redirect::Policy::none())
            .timeout(timeout)
            .build()
            .map_err(|_| Error::Transport)?;
        Ok(Self {
            client,
            endpoint,
            max_response,
        })
    }
    pub(super) fn send(&self, body: &Json) -> Result<Json> {
        let response = self
            .client
            .post(self.endpoint.clone())
            .json(body)
            .send()
            .map_err(|_| Error::Transport)?
            .error_for_status()
            .map_err(|_| Error::Transport)?;
        if response
            .content_length()
            .is_some_and(|len| len > self.max_response as u64)
        {
            return Err(Error::Limit);
        }
        let mut bytes = Vec::new();
        response
            .take(self.max_response as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|_| Error::Transport)?;
        check(bytes.len() <= self.max_response, Error::Limit)?;
        serde_json::from_slice(&bytes).map_err(|_| Error::Response)
    }
    pub fn call(&self, method: &str, params: Json) -> Result<Json> {
        let response =
            self.send(&json!({"jsonrpc":"2.0","id":1,"method":method,"params":params}))?;
        check(
            response["jsonrpc"] == "2.0" && response["id"] == 1 && response.get("error").is_none(),
            Error::Response,
        )?;
        response.get("result").cloned().ok_or(Error::Response)
    }
    pub(super) fn batch(&self, calls: &[(String, Json)]) -> Result<Vec<Json>> {
        check(!calls.is_empty() && calls.len() <= 128, Error::Limit)?;
        let request = calls.iter().enumerate().map(|(id, (method, params))| json!({"jsonrpc":"2.0","id":id,"method":method,"params":params})).collect::<Vec<_>>();
        let response = self.send(&Json::Array(request))?;
        let rows = response.as_array().ok_or(Error::Response)?;
        check(rows.len() == calls.len(), Error::Response)?;
        let mut out = vec![None; calls.len()];
        for row in rows {
            let id = row["id"].as_u64().ok_or(Error::Response)? as usize;
            check(
                id < out.len()
                    && out[id].is_none()
                    && row["jsonrpc"] == "2.0"
                    && row.get("error").is_none(),
                Error::Response,
            )?;
            out[id] = Some(row.get("result").cloned().ok_or(Error::Response)?);
        }
        out.into_iter()
            .map(|row| row.ok_or(Error::Response))
            .collect()
    }
    pub fn chain_identity(&self, at: &str, profile: &str) -> Result<ChainIdentity> {
        let genesis = hash_text(&self.call("chain_getBlockHash", json!([0]))?)?;
        let runtime = self.call("state_getRuntimeVersion", json!([format!("0x{at}")]))?;
        check(runtime["specName"] == "midnight", Error::Network)?;
        let network = hex_bytes(&self.call(
            "state_call",
            json!(["MidnightRuntimeApi_get_network_id", "0x", format!("0x{at}")]),
        )?)?;
        let mut reader = network.as_slice();
        let network_id = String::decode(&mut reader).map_err(|_| Error::Response)?;
        check(reader.is_empty(), Error::Response)?;
        Ok(ChainIdentity {
            network_id,
            genesis,
            spec_version: runtime["specVersion"]
                .as_u64()
                .and_then(|n| u32::try_from(n).ok())
                .ok_or(Error::Response)?,
            transaction_version: runtime["transactionVersion"]
                .as_u64()
                .and_then(|n| u32::try_from(n).ok())
                .ok_or(Error::Response)?,
            profile: profile.into(),
        })
    }
    pub fn metadata(&self, at: &str) -> Result<Metadata> {
        let negotiated = hex_bytes(&self.call(
            "state_call",
            json!([
                "Metadata_metadata_at_version",
                "0x10000000",
                format!("0x{at}")
            ]),
        )?)?;
        let mut outer = negotiated.as_slice();
        check(
            u8::decode(&mut outer).map_err(|_| Error::Metadata)? == 1,
            Error::Metadata,
        )?;
        let length = Compact::<u32>::decode(&mut outer)
            .map_err(|_| Error::Metadata)?
            .0 as usize;
        check(
            length == outer.len() && length <= 2 * 1024 * 1024,
            Error::Metadata,
        )?;
        let RuntimeMetadataPrefixed(magic, metadata) =
            RuntimeMetadataPrefixed::decode(&mut outer).map_err(|_| Error::Metadata)?;
        check(
            magic == frame_metadata::META_RESERVED && outer.is_empty(),
            Error::Metadata,
        )?;
        let RuntimeMetadata::V16(metadata) = metadata else {
            return Err(Error::Metadata);
        };
        Metadata::new(metadata)
    }
}
