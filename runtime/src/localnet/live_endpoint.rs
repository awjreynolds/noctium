use anyhow::{Context, ensure};
use std::{
    env::{self, VarError},
    net::{Ipv4Addr, Ipv6Addr, SocketAddr},
};

const VARIABLE: &str = "NOCTIUM_LOCALNET_RPC";

/// The development node that a live test may use. There is no default, because a well-known port
/// can belong to another person's node. `FundedLedgerTest::connect` checks the chain genesis.
pub(super) fn live_endpoint() -> anyhow::Result<String> {
    checked(env::var(VARIABLE))
}

fn checked(value: Result<String, VarError>) -> anyhow::Result<String> {
    let endpoint = value.with_context(|| {
        format!("set {VARIABLE} to your development node, as http://127.0.0.1:PORT")
    })?;
    let address = endpoint
        .strip_prefix("http://")
        .and_then(|authority| authority.parse::<SocketAddr>().ok())
        .with_context(|| {
            format!("{VARIABLE} must be http://127.0.0.1:PORT or http://[::1]:PORT")
        })?;
    ensure!(
        address.ip() == Ipv4Addr::LOCALHOST || address.ip() == Ipv6Addr::LOCALHOST,
        "{VARIABLE} must name a loopback address"
    );
    // The canonical spelling has no scope identifier and no leading zero in the port.
    ensure!(
        address.port() != 0
            && endpoint == format!("http://{}", SocketAddr::new(address.ip(), address.port())),
        "{VARIABLE} must have a canonical nonzero port"
    );
    Ok(endpoint)
}

#[test]
fn a_live_endpoint_is_an_explicit_loopback_origin() {
    for accepted in ["http://127.0.0.1:24117", "http://[::1]:24117"] {
        assert_eq!(checked(Ok(accepted.into())).unwrap(), accepted);
    }
    for endpoint in [
        "",
        "http://",
        "127.0.0.1:24117",
        "https://127.0.0.1:24117",
        "ws://127.0.0.1:24117",
        "HTTP://127.0.0.1:24117",
        "http://127.0.0.1",
        "http://127.0.0.1:",
        "http://127.0.0.1:65536",
        "http://127.0.0.1:24117/",
        "http://127.0.0.1:24117/rpc",
        "http://127.0.0.1:24117?a=b",
        "http://127.0.0.1:24117#a",
        " http://127.0.0.1:24117",
        "http://127.0.0.1:24117\n",
        "http://user@127.0.0.1:24117",
        "http://user:secret@127.0.0.1:24117",
        "http://127.0.0.1:24117@192.0.2.1:24117",
        "http://localhost:24117",
        "http://127.1:24117",
        "http://2130706433:24117",
        "http://127.0.0.1.example:24117",
        "http://midnight.example:24117",
    ] {
        crate::refusal::refused_in(
            endpoint,
            checked(Ok(endpoint.into())),
            "NOCTIUM_LOCALNET_RPC must be http://127.0.0.1:PORT or http://[::1]:PORT",
        );
    }
    for endpoint in [
        "http://127.0.0.1:0",
        "http://127.0.0.1:024117",
        "http://[::1%1]:24117",
        "http://[0:0:0:0:0:0:0:1]:24117",
    ] {
        crate::refusal::refused_in(
            endpoint,
            checked(Ok(endpoint.into())),
            "NOCTIUM_LOCALNET_RPC must have a canonical nonzero port",
        );
    }
    for endpoint in [
        "http://0.0.0.0:24117",
        "http://192.0.2.1:24117",
        "http://[::]:24117",
        "http://[2001:db8::1]:24117",
        "http://[::ffff:127.0.0.1]:24117",
    ] {
        crate::refusal::refused_in(
            endpoint,
            checked(Ok(endpoint.into())),
            "NOCTIUM_LOCALNET_RPC must name a loopback address",
        );
    }
}

#[test]
fn a_missing_live_endpoint_is_an_error_that_names_the_variable() {
    let error = checked(Err(VarError::NotPresent)).unwrap_err();
    assert!(format!("{error:#}").contains(VARIABLE));
}

#[test]
fn a_refused_live_endpoint_is_not_repeated_in_the_error() {
    let error = checked(Ok("http://user:secret@127.0.0.1:24117".into())).unwrap_err();
    assert!(!format!("{error:#}").contains("secret"));
}
