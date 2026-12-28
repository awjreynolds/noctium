use super::buffers::output;
use super::client::ClientLease;
use super::registry::{Work, registry, release};
use super::slots::ContractStateSlot;
use super::status::{INTERNAL, INVALID_HANDLE, INVALID_STATE, LIMIT, MAX_SESSIONS};
use crate::abi_guard::guard;

pub(super) struct ContractStateReservation {
    pub(super) token: u64,
    pub(super) current: Option<crate::proof::CurrentStateContext>,
    pub(super) replaced: bool,
}

impl ContractStateReservation {
    pub(super) fn reserve(token: u64) -> Result<Self, i32> {
        registry(|r| {
            let slot = r.contract_states.get_mut(&token).ok_or(INVALID_HANDLE)?;
            if slot.busy {
                return Err(INVALID_STATE);
            }
            let current = slot.current.take().ok_or(INVALID_STATE)?;
            slot.busy = true;
            Ok(Self {
                token,
                current: Some(current),
                replaced: false,
            })
        })
    }

    pub(super) fn current(&self) -> Result<&crate::proof::CurrentStateContext, i32> {
        self.current.as_ref().ok_or(INVALID_STATE)
    }

    pub(super) fn consume(&mut self) {
        self.current.take();
    }
}

impl Drop for ContractStateReservation {
    fn drop(&mut self) {
        if self.replaced {
            return;
        }
        let current = self.current.take();
        let _ = release(|r| {
            if let Some(current) = current {
                let slot = r.contract_states.get_mut(&self.token).ok_or(INTERNAL)?;
                slot.current = Some(current);
                slot.busy = false;
            } else {
                r.contract_states.remove(&self.token).ok_or(INTERNAL)?;
            }
            Ok(())
        });
    }
}

pub(super) struct ContractStateRegistration {
    token: u64,
    committed: bool,
}

impl ContractStateRegistration {
    fn reserve() -> Result<Self, i32> {
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.contract_states.insert(
                token,
                ContractStateSlot {
                    current: None,
                    busy: true,
                },
            );
            Ok(Self {
                token,
                committed: false,
            })
        })
    }

    pub(super) fn reserve_replacing_witness(witness: u64) -> Result<Self, i32> {
        registry(|r| {
            let owner = r.contract_witnesses.get(&witness).ok_or(INVALID_HANDLE)?;
            if !owner.busy || owner.witness.is_some() {
                return Err(INVALID_STATE);
            }
            if r.live_contexts() > MAX_SESSIONS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.contract_states.insert(
                token,
                ContractStateSlot {
                    current: None,
                    busy: true,
                },
            );
            Ok(Self {
                token,
                committed: false,
            })
        })
    }

    pub(super) fn commit(mut self, current: crate::proof::CurrentStateContext) -> Result<u64, i32> {
        registry(|r| {
            let slot = r.contract_states.get_mut(&self.token).ok_or(INTERNAL)?;
            if !slot.busy || slot.current.is_some() {
                return Err(INTERNAL);
            }
            slot.current = Some(current);
            slot.busy = false;
            Ok(())
        })?;
        self.committed = true;
        Ok(self.token)
    }
}

impl Drop for ContractStateRegistration {
    fn drop(&mut self) {
        if !self.committed {
            let _ = release(|r| {
                r.contract_states.remove(&self.token).ok_or(INTERNAL)?;
                Ok(())
            });
        }
    }
}

/// # Safety
/// Output points to a writable u64. The SDK issues one state token only after finalized receipt
/// verification and durable compare-and-set completion.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_state_take(
    client: u64,
    out_state: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_state)? };
        let _work = Work::reserve()?;
        registry(|r| {
            if !r.clients.contains_key(&client) {
                return Err(INVALID_HANDLE);
            }
            if !r.contract_client_targets.contains_key(&client) {
                return Err(INVALID_STATE);
            }
            Ok(())
        })?;
        let registration = ContractStateRegistration::reserve()?;
        let mut lease = ClientLease::take(client)?;
        let current = lease
            .driver()?
            .current_state_context()
            .map_err(|_| INVALID_STATE)?;
        drop(lease);
        let state_token = registration.commit(current)?;
        unsafe { out_state.write(state_token) };
        Ok(())
    })
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_native_contract_state_free(state: u64) -> i32 {
    guard(|| {
        release(|r| {
            if r.contract_states.get(&state).ok_or(INVALID_HANDLE)?.busy {
                return Err(INVALID_STATE);
            }
            r.contract_states.remove(&state).ok_or(INVALID_HANDLE)?;
            Ok(())
        })
    })
}
