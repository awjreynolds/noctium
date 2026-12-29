//! Explicit development-host capability adapter. No default endpoint, seed or filesystem path.
use crate::{
    abi_guard::guard,
    client::{ChainAdapter, FundingAdapter, JournalStore, NetworkPolicy, SigningAdapter},
    funding::FeePolicy,
    localnet::{DevelopmentFunding, ExplicitSeal, Node, ProofCache, journal::DirectoryJournal},
    native_client::{Capabilities, RequestData, ServiceReply},
    native_ffi::{
        self as ffi, INTERNAL, INVALID_ARGUMENT, INVALID_HANDLE, INVALID_STATE, LIMIT, Work,
    },
};
use futures::executor::block_on;
use serde::Deserialize;
use serde_json::json;
use std::{
    collections::BTreeMap,
    path::PathBuf,
    sync::{Arc, LockResult, Mutex, MutexGuard, OnceLock, PoisonError},
    time::Duration,
};
const DEVELOPMENT_GENESIS: &str =
    "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf";
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Configuration {
    abi_version: u32,
    #[serde(deserialize_with = "crate::native_client::policy")]
    policy: NetworkPolicy,
    capabilities: Capabilities,
    endpoint: String,
    timeout_millis: u32,
    max_response_bytes: u32,
    max_replay_blocks: String,
    journal_directory: PathBuf,
    parameter_cache: Option<PathBuf>,
    parameter_source: Option<String>,
    dust_srs_sha256: Option<String>,
    public_development_genesis: bool,
}
struct Services {
    node: Node,
    store: DirectoryJournal,
    policy: NetworkPolicy,
    capabilities: Capabilities,
    material: Option<(
        crate::funding::DustMaterial,
        crate::proof::TrustedParameters,
    )>,
}
struct Registry {
    next: u64,
    services: BTreeMap<u64, Arc<Mutex<Services>>>,
}
static REGISTRY: OnceLock<Mutex<Registry>> = OnceLock::new();
fn lock() -> LockResult<MutexGuard<'static, Registry>> {
    REGISTRY
        .get_or_init(|| {
            Mutex::new(Registry {
                next: 1 << 61,
                services: BTreeMap::new(),
            })
        })
        .lock()
}
fn registry<T>(f: impl FnOnce(&mut Registry) -> Result<T, i32>) -> Result<T, i32> {
    f(&mut *lock().map_err(|_| INTERNAL)?)
}
/// Release a handle even after a panic poisoned the registry, so that its private bytes go too.
fn release<T>(f: impl FnOnce(&mut Registry) -> Result<T, i32>) -> Result<T, i32> {
    f(&mut lock().unwrap_or_else(PoisonError::into_inner))
}
fn services(token: u64) -> Result<Arc<Mutex<Services>>, i32> {
    registry(|r| r.services.get(&token).cloned().ok_or(INVALID_HANDLE))
}
/// # Safety
/// Public config/private seed/output buffers must remain valid until return. Seed is optional for recovery.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn noctium_localnet_open(
    config: *const u8,
    config_len: usize,
    seed: *const u8,
    seed_len: usize,
    out_adapter: *mut u64,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [config, seed, out_adapter] => {
        unsafe { ffi::output(out_adapter)? };
        let config: Configuration =
            serde_json::from_slice(unsafe { ffi::input(config, config_len, 65536)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        let replay = config
            .max_replay_blocks
            .parse::<u64>()
            .ok()
            .filter(|v| v.to_string() == config.max_replay_blocks)
            .ok_or(INVALID_ARGUMENT)?;
        if config.abi_version != 1
            || !config.public_development_genesis
            || config.policy.genesis != DEVELOPMENT_GENESIS
            || !config.capabilities.validate()
        {
            return Err(INVALID_ARGUMENT);
        }
        let _work = Work::reserve()?;
        registry(|r| {
            if r.services.len() >= 2 {
                Err(LIMIT)
            } else {
                Ok(())
            }
        })?;
        let node = Node::connect(
            &config.endpoint,
            config.policy.clone(),
            Duration::from_millis(config.timeout_millis.into()),
            config.max_response_bytes as usize,
            replay,
        )
        .map_err(|_| INVALID_ARGUMENT)?;
        let material = if let Some(directory) = config.parameter_cache {
            let source = config
                .parameter_source
                .as_ref()
                .ok_or(INVALID_ARGUMENT)?
                .parse()
                .map_err(|_| INVALID_ARGUMENT)?;
            let cache = ProofCache::new(directory, source).map_err(|_| INVALID_ARGUMENT)?;
            let material = block_on(cache.dust()).map_err(|_| INVALID_ARGUMENT)?;
            let parameters =
                block_on(cache.parameters(material.k())).map_err(|_| INVALID_ARGUMENT)?;
            if Some(parameters.sha256()) != config.dust_srs_sha256.as_deref() {
                return Err(INVALID_ARGUMENT);
            }
            Some((material, parameters))
        } else {
            if config.parameter_source.is_some() || config.dust_srs_sha256.is_some() {
                return Err(INVALID_ARGUMENT);
            }
            None
        };
        let store = DirectoryJournal::new(&config.journal_directory, Duration::from_secs(2))
            .map_err(|_| INVALID_ARGUMENT)?;
        if seed_len != 0 {
            if material.is_none() || !matches!(seed_len, 16 | 32) {
                return Err(INVALID_ARGUMENT);
            }
            node.attach_dust_seed(unsafe { ffi::input(seed, seed_len, 32)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        }
        let service = Services {
            node,
            store,
            policy: config.policy,
            capabilities: config.capabilities,
            material,
        };
        registry(|r| {
            if r.services.len() >= 2 {
                return Err(LIMIT);
            }
            r.next = r
                .next
                .checked_add(1)
                .filter(|n| *n < 1 << 62)
                .ok_or(LIMIT)?;
            let token = r.next;
            r.services.insert(token, Arc::new(Mutex::new(service)));
            unsafe { out_adapter.write(token) }
            Ok(())
        })
    })
}
/// # Safety
/// out_result must reference writable memory. Returns public context for explicit TTL selection.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn noctium_localnet_context(adapter: u64, out_result: *mut u64) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [out_result] => {
        unsafe { ffi::output(out_result)? };
        let _work = Work::reserve()?;
        let service = services(adapter)?;
        let s = service.lock().map_err(|_| INTERNAL)?;
        let snapshot = s.node.sync().map_err(|_| INVALID_STATE)?;
        let mut parameters = Vec::new();
        serialize::tagged_serialize(&*snapshot.state.parameters, &mut parameters)
            .map_err(|_| INTERNAL)?;
        let bytes=serde_json::to_vec(&json!({"abiVersion":1,"profile":crate::profile::NAME,"networkId":snapshot.chain.network_id,"genesis":snapshot.chain.genesis,"height":snapshot.height.to_string(),"finalizedHash":snapshot.finalized_hash,"blockTime":snapshot.block.tblock.to_secs().to_string(),"chainParameters":hex::encode(&parameters)})).map_err(|_|INTERNAL)?;
        let token = ffi::service_public_bytes(bytes)?;
        unsafe { out_result.write(token) }
        Ok(())
    })
}
fn expected_capability<'a>(data: &RequestData, services: &'a Services) -> &'a str {
    match data {
        RequestData::Snapshot | RequestData::Submit(_) | RequestData::Observe(_) => {
            &services.capabilities.chain
        }
        RequestData::Fund { .. } => &services.capabilities.funding,
        RequestData::Sign { .. } => &services.capabilities.signing,
        _ => &services.capabilities.journal,
    }
}

fn resolve_request(
    request: &RequestData,
    services: &Services,
    approve: u32,
    coins: *const u8,
    coins_len: usize,
) -> Result<ServiceReply, i32> {
    let value = match request {
        RequestData::Snapshot => block_on(services.node.snapshot()).map(ServiceReply::Snapshot),
        RequestData::Submit(transaction) => {
            block_on(services.node.submit(transaction)).map(ServiceReply::Submitted)
        }
        RequestData::Observe(transaction) => {
            block_on(services.node.observe(transaction)).map(ServiceReply::Observed)
        }
        RequestData::Fund { contract, snapshot } => {
            let Some((material, parameters)) = &services.material else {
                return Err(INVALID_STATE);
            };
            services
                .policy
                .check(&snapshot.chain)
                .map_err(|_| INVALID_ARGUMENT)?;
            let rng = unsafe { ffi::entropy(coins, coins_len)? };
            block_on(
                DevelopmentFunding::new(
                    &services.node,
                    material,
                    parameters,
                    FeePolicy {
                        max_dust: services.policy.max_dust,
                        margin_blocks: 3,
                        max_spends: 8,
                    },
                    rng,
                )
                .fund(contract, snapshot, &services.policy),
            )
            .map(ServiceReply::Funded)
        }
        RequestData::Sign {
            transaction,
            snapshot,
        } => {
            services
                .policy
                .check(&snapshot.chain)
                .map_err(|_| INVALID_ARGUMENT)?;
            if approve == 0 {
                Err(crate::client::HostFailure)
            } else {
                let rng = unsafe { ffi::entropy(coins, coins_len)? };
                block_on(
                    ExplicitSeal::new(
                        |_: &crate::funding::UnsealedTransaction, policy: &NetworkPolicy| {
                            *policy == services.policy
                        },
                        rng,
                    )
                    .approve_and_sign(transaction, snapshot, &services.policy),
                )
                .map(ServiceReply::Signed)
            }
        }
        RequestData::Load(id) => block_on(async {
            match services.store.load(id).await {
                Ok(stored) => Ok(ServiceReply::Loaded(stored)),
                Err(_) if services.store.is_absent(id).await => Ok(ServiceReply::Absent),
                Err(failure) => Err(failure),
            }
        }),
        RequestData::Persist {
            record,
            expected_revision,
        } => block_on(services.store.persist(record, *expected_revision))
            .map(ServiceReply::Persisted),
        RequestData::Cas(record) => {
            block_on(services.store.compare_exchange(record)).map(ServiceReply::Cas)
        }
    };
    Ok(value.unwrap_or(ServiceReply::Failure))
}

/// # Safety
/// Explicit entropy/output buffers must remain valid until return. Entropy is required only for funding/signing.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn noctium_localnet_resolve(
    adapter: u64,
    request: u64,
    approve: u32,
    coins: *const u8,
    coins_len: usize,
    out_reply: *mut u64,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [coins, out_reply] => {
        unsafe { ffi::output(out_reply)? };
        if approve > 1 {
            return Err(INVALID_ARGUMENT);
        }
        let _work = Work::reserve()?;
        let (slot, pending) = ffi::ReplySlot::reserve(request)?;
        let Some(pending) = pending else {
            unsafe { out_reply.write(slot.token()) };
            return Ok(());
        };
        let service = services(adapter)?;
        let services = service.lock().map_err(|_| INTERNAL)?;
        if pending.request.capability != *expected_capability(&pending.request.data, &services)
            || pending.request.policy != services.policy
        {
            return Err(INVALID_ARGUMENT);
        }
        let value = resolve_request(&pending.request.data, &services, approve, coins, coins_len)?;
        drop(services);
        slot.commit(&pending, value)?;
        unsafe { out_reply.write(slot.token()) };
        Ok(())
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn noctium_localnet_free(adapter: u64) -> i32 {
    guard(|| {
        release(|r| {
            r.services.remove(&adapter).ok_or(INVALID_HANDLE)?;
            ffi::service_private_revoke(adapter);
            Ok(())
        })
    })
}
/// # Safety
/// Request and writable output pointers must remain valid until return. Result token is private.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn noctium_localnet_private_value(
    adapter: u64,
    request: *const u8,
    request_len: usize,
    out_private: *mut u64,
) -> i32 {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Read {
        namespace: String,
        key: String,
    }
    crate::abi_guard::ffi_guard!(guard; [request, out_private] => {
        unsafe { ffi::output(out_private)? };
        let r: Read = serde_json::from_slice(unsafe { ffi::input(request, request_len, 65536)? })
            .map_err(|_| INVALID_ARGUMENT)?;
        if r.namespace.len() > 128 || r.key.len() > 128 {
            return Err(INVALID_ARGUMENT);
        }
        let _work = Work::reserve()?;
        let service = services(adapter)?;
        let s = service.lock().map_err(|_| INTERNAL)?;
        let value = s
            .store
            .private_value(&r.namespace, &r.key)
            .map_err(|_| INVALID_STATE)?;
        let bytes = zeroize::Zeroizing::new(serde_json::to_vec(&value).map_err(|_| INTERNAL)?);
        let token = ffi::service_private_bytes(adapter, bytes)?;
        unsafe { out_private.write(token) }
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        localnet::stub_node::{Chain, serve},
        native_ffi::{
            noctium_native_private_free,
            tests::{in_child, poison},
        },
    };
    use zeroize::Zeroizing;

    fn open(journal: &std::path::Path) -> u64 {
        let chain = Chain {
            genesis: DEVELOPMENT_GENESIS.into(),
            ..Chain::default()
        };
        let config = serde_json::to_vec(&serde_json::json!({
            "abiVersion": 1,
            "policy": {"networkId": "undeployed", "genesis": DEVELOPMENT_GENESIS,
                "specVersion": 3_000_000, "transactionVersion": 4,
                "profile": crate::profile::NAME, "maxDust": "1"},
            "capabilities": {"chain": "chain", "funding": "wallet", "signing": "signer",
                "journal": "store"},
            "endpoint": serve(Arc::new(Mutex::new(chain))),
            "timeoutMillis": 10_000,
            "maxResponseBytes": 1_048_576,
            "maxReplayBlocks": "10",
            "journalDirectory": journal,
            "publicDevelopmentGenesis": true,
        }))
        .unwrap();
        let mut adapter = 0;
        let status = unsafe {
            noctium_localnet_open(
                config.as_ptr(),
                config.len(),
                std::ptr::null(),
                0,
                &mut adapter,
            )
        };
        assert_eq!(status, 0);
        adapter
    }

    #[test]
    fn a_poisoned_registry_still_frees_an_adapter_and_its_private_values() {
        if !in_child(
            "localnet_ffi::tests::a_poisoned_registry_still_frees_an_adapter_and_its_private_values",
        ) {
            return;
        }
        let name = format!("noctium-localnet-free-{}", rand::random::<u64>());
        let journal = std::env::temp_dir().join(name);
        let private = |adapter| {
            ffi::service_private_bytes(adapter, Zeroizing::new(b"secret".to_vec())).unwrap()
        };
        let (first, second) = (open(&journal), open(&journal));
        let (first_value, second_value) = (private(first), private(second));
        // A panic elsewhere in the runtime, then one in the adapter registry itself.
        poison();
        assert_eq!(noctium_localnet_free(first), 0);
        assert_eq!(noctium_native_private_free(first_value), INVALID_HANDLE);
        assert_eq!(guard(|| registry(|_| panic!("poison"))), INTERNAL);
        assert_eq!(noctium_localnet_free(second), 0);
        assert_eq!(noctium_native_private_free(second_value), INVALID_HANDLE);
        assert_eq!(noctium_localnet_free(second), INVALID_HANDLE);
        std::fs::remove_dir_all(journal).unwrap();
    }

    #[test]
    fn resolve_checks_approval_before_request_lookup() {
        let _turn = crate::native_ffi::tests::turn_with_the_work_slots();
        let mut reply = u64::MAX;
        let invalid_approval =
            unsafe { noctium_localnet_resolve(0, 0, 2, std::ptr::null(), 0, &mut reply) };
        assert_eq!(invalid_approval, INVALID_ARGUMENT);
        assert_eq!(reply, 0);

        reply = u64::MAX;
        let missing_request =
            unsafe { noctium_localnet_resolve(0, 0, 0, std::ptr::null(), 0, &mut reply) };
        assert_eq!(missing_request, INVALID_HANDLE);
        assert_eq!(reply, 0);
    }
}
