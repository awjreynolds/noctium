use super::slots::{
    CompositionOwnerSlot, ContractStateSlot, ContractTargetSlot, ContractWitness,
    ContractWitnessSlot, PendingCall, Private, ServiceRequest, ServiceResponse, Session,
    TargetContext,
};
use super::status::{
    INTERNAL, INVALID_HANDLE, INVALID_STATE, LIMIT, MAX_BYTES, MAX_RESULTS, MAX_WORK,
};
use std::{
    collections::BTreeMap,
    sync::{Arc, LockResult, Mutex, MutexGuard, OnceLock, PoisonError},
};

pub(super) struct Registry {
    typed_calls: BTreeMap<u64, PendingCall>,
    next: u64,
    sessions: BTreeMap<u64, Session>,
    targets: BTreeMap<u64, TargetContext>,
    composition_owners: BTreeMap<u64, CompositionOwnerSlot>,
    contract_targets: BTreeMap<u64, ContractTargetSlot>,
    contract_states: BTreeMap<u64, ContractStateSlot>,
    contract_witnesses: BTreeMap<u64, ContractWitnessSlot>,
    contract_client_targets: BTreeMap<u64, Arc<crate::proof::WitnessContractTarget>>,
    results: BTreeMap<u64, Vec<u8>>,
    private: BTreeMap<u64, Private>,
    active_work: usize,
    clients: BTreeMap<u64, Option<crate::native_client::Driver>>,
    requests: BTreeMap<u64, ServiceRequest>,
    replies: BTreeMap<u64, ServiceResponse>,
}

impl Default for Registry {
    fn default() -> Self {
        Self {
            next: 1 << 62,
            typed_calls: BTreeMap::new(),
            sessions: BTreeMap::new(),
            targets: BTreeMap::new(),
            composition_owners: BTreeMap::new(),
            contract_targets: BTreeMap::new(),
            contract_states: BTreeMap::new(),
            contract_witnesses: BTreeMap::new(),
            contract_client_targets: BTreeMap::new(),
            results: BTreeMap::new(),
            private: BTreeMap::new(),
            active_work: 0,
            clients: BTreeMap::new(),
            requests: BTreeMap::new(),
            replies: BTreeMap::new(),
        }
    }
}

pub(super) static REGISTRY: OnceLock<Mutex<Registry>> = OnceLock::new();

pub(super) fn lock() -> LockResult<MutexGuard<'static, Registry>> {
    REGISTRY
        .get_or_init(|| Mutex::new(Registry::default()))
        .lock()
}

pub(super) fn registry<T>(f: impl FnOnce(&mut Registry) -> Result<T, i32>) -> Result<T, i32> {
    f(&mut *lock().map_err(|_| INTERNAL)?)
}

/// Release a handle even after a panic poisoned the registry. Removal needs no other invariant,
/// and refusing it would keep private bytes and slots until the process ends.
pub(super) fn release<T>(f: impl FnOnce(&mut Registry) -> Result<T, i32>) -> Result<T, i32> {
    f(&mut lock().unwrap_or_else(PoisonError::into_inner))
}

impl Registry {
    #[cfg(feature = "localnet")]
    pub(super) fn insert_typed_call(&mut self, token: u64, value: PendingCall) {
        self.typed_calls.insert(token, value);
    }

    pub(super) fn remove_typed_call(&mut self, token: u64) -> Option<PendingCall> {
        self.typed_calls.remove(&token)
    }

    pub(super) fn typed_call(&self, token: u64) -> Option<&PendingCall> {
        self.typed_calls.get(&token)
    }
}

impl Registry {
    pub(super) fn insert_session(&mut self, token: u64, value: Session) {
        self.sessions.insert(token, value);
    }

    pub(super) fn remove_session(&mut self, token: u64) -> Option<Session> {
        self.sessions.remove(&token)
    }

    pub(super) fn session(&self, token: u64) -> Option<&Session> {
        self.sessions.get(&token)
    }

    pub(super) fn session_mut(&mut self, token: u64) -> Option<&mut Session> {
        self.sessions.get_mut(&token)
    }
}

impl Registry {
    pub(super) fn insert_target_context(&mut self, token: u64, value: TargetContext) {
        self.targets.insert(token, value);
    }

    pub(super) fn remove_target_context(&mut self, token: u64) -> Option<TargetContext> {
        self.targets.remove(&token)
    }

    pub(super) fn target_context(&self, token: u64) -> Option<&TargetContext> {
        self.targets.get(&token)
    }

    pub(super) fn target_context_mut(&mut self, token: u64) -> Option<&mut TargetContext> {
        self.targets.get_mut(&token)
    }
}

impl Registry {
    pub(super) fn composition_owner(&self, token: u64) -> Option<&CompositionOwnerSlot> {
        self.composition_owners.get(&token)
    }

    pub(super) fn composition_owner_mut(
        &mut self,
        token: u64,
    ) -> Option<&mut CompositionOwnerSlot> {
        self.composition_owners.get_mut(&token)
    }

    pub(super) fn insert_composition_owner(&mut self, token: u64, value: CompositionOwnerSlot) {
        self.composition_owners.insert(token, value);
    }

    pub(super) fn remove_composition_owner(&mut self, token: u64) -> Option<CompositionOwnerSlot> {
        self.composition_owners.remove(&token)
    }
}

impl Registry {
    pub(super) fn contract_target(&self, token: u64) -> Option<&ContractTargetSlot> {
        self.contract_targets.get(&token)
    }

    pub(super) fn contract_target_mut(&mut self, token: u64) -> Option<&mut ContractTargetSlot> {
        self.contract_targets.get_mut(&token)
    }

    pub(super) fn insert_contract_target(&mut self, token: u64, value: ContractTargetSlot) {
        self.contract_targets.insert(token, value);
    }

    pub(super) fn remove_contract_target(&mut self, token: u64) -> Option<ContractTargetSlot> {
        self.contract_targets.remove(&token)
    }
}

impl Registry {
    pub(super) fn contract_state(&self, token: u64) -> Option<&ContractStateSlot> {
        self.contract_states.get(&token)
    }

    pub(super) fn contract_state_mut(&mut self, token: u64) -> Option<&mut ContractStateSlot> {
        self.contract_states.get_mut(&token)
    }

    pub(super) fn insert_contract_state(&mut self, token: u64, value: ContractStateSlot) {
        self.contract_states.insert(token, value);
    }

    pub(super) fn remove_contract_state(&mut self, token: u64) -> Option<ContractStateSlot> {
        self.contract_states.remove(&token)
    }
}

impl Registry {
    pub(super) fn replace_state_with_witness(
        &mut self,
        state: u64,
        token: u64,
        witness: &mut Option<ContractWitness>,
    ) -> Result<(), i32> {
        let state_slot = self.contract_states.get(&state).ok_or(INVALID_HANDLE)?;
        if !state_slot.busy || state_slot.current.is_some() {
            return Err(INVALID_STATE);
        }
        let slot = self.contract_witnesses.get_mut(&token).ok_or(INTERNAL)?;
        if !slot.busy
            || slot.witness.is_some()
            || slot.target_token != witness.as_ref().ok_or(INTERNAL)?.target_token
        {
            return Err(INTERNAL);
        }
        self.contract_states.remove(&state);
        slot.witness = witness.take();
        slot.busy = false;
        Ok(())
    }

    pub(super) fn contract_witness(&self, token: u64) -> Option<&ContractWitnessSlot> {
        self.contract_witnesses.get(&token)
    }

    pub(super) fn contract_witness_mut(&mut self, token: u64) -> Option<&mut ContractWitnessSlot> {
        self.contract_witnesses.get_mut(&token)
    }

    pub(super) fn has_witness_for_target(&self, target: u64) -> bool {
        self.contract_witnesses
            .values()
            .any(|witness| witness.target_token == target)
    }

    pub(super) fn insert_contract_witness(&mut self, token: u64, value: ContractWitnessSlot) {
        self.contract_witnesses.insert(token, value);
    }

    pub(super) fn remove_contract_witness(&mut self, token: u64) -> Option<ContractWitnessSlot> {
        self.contract_witnesses.remove(&token)
    }
}

impl Registry {
    pub(super) fn has_contract_client_target(&self, token: u64) -> bool {
        self.contract_client_targets.contains_key(&token)
    }

    pub(super) fn insert_contract_client_target(
        &mut self,
        token: u64,
        value: Arc<crate::proof::WitnessContractTarget>,
    ) {
        self.contract_client_targets.insert(token, value);
    }

    pub(super) fn remove_contract_client_target(
        &mut self,
        token: u64,
    ) -> Option<Arc<crate::proof::WitnessContractTarget>> {
        self.contract_client_targets.remove(&token)
    }
}

impl Registry {
    pub(super) fn insert_result_buffer(&mut self, token: u64, value: Vec<u8>) {
        self.results.insert(token, value);
    }

    pub(super) fn remove_result_buffer(&mut self, token: u64) -> Option<Vec<u8>> {
        self.results.remove(&token)
    }

    pub(super) fn result_buffer(&self, token: u64) -> Option<&Vec<u8>> {
        self.results.get(&token)
    }

    pub(super) fn result_buffer_count(&self) -> usize {
        self.results.len()
    }
}

impl Registry {
    pub(super) fn insert_private_buffer(&mut self, token: u64, value: Private) {
        self.private.insert(token, value);
    }

    pub(super) fn private_buffer(&self, token: u64) -> Option<&Private> {
        self.private.get(&token)
    }

    pub(super) fn private_buffer_count(&self) -> usize {
        self.private.len()
    }

    pub(super) fn remove_private_buffer(&mut self, token: u64) -> Option<Private> {
        self.private.remove(&token)
    }
}

impl Registry {
    pub(super) fn client(&self, token: u64) -> Option<&Option<crate::native_client::Driver>> {
        self.clients.get(&token)
    }

    pub(super) fn client_mut(
        &mut self,
        token: u64,
    ) -> Option<&mut Option<crate::native_client::Driver>> {
        self.clients.get_mut(&token)
    }

    pub(super) fn has_client(&self, token: u64) -> bool {
        self.clients.contains_key(&token)
    }

    pub(super) fn insert_client(
        &mut self,
        token: u64,
        value: Option<crate::native_client::Driver>,
    ) {
        self.clients.insert(token, value);
    }

    pub(super) fn remove_client(
        &mut self,
        token: u64,
    ) -> Option<Option<crate::native_client::Driver>> {
        self.clients.remove(&token)
    }
}

impl Registry {
    pub(super) fn insert_request(&mut self, token: u64, value: ServiceRequest) {
        self.requests.insert(token, value);
    }

    pub(super) fn remove_request(&mut self, token: u64) -> Option<ServiceRequest> {
        self.requests.remove(&token)
    }

    pub(super) fn request(&self, token: u64) -> Option<&ServiceRequest> {
        self.requests.get(&token)
    }

    pub(super) fn request_count(&self) -> usize {
        self.requests.len()
    }

    pub(super) fn revoke_requests(&mut self, owner: u64) {
        self.requests.retain(|_, q| q.owner != owner);
    }
}

impl Registry {
    pub(super) fn insert_reply(&mut self, token: u64, value: ServiceResponse) {
        self.replies.insert(token, value);
    }

    pub(super) fn remove_reply(&mut self, token: u64) -> Option<ServiceResponse> {
        self.replies.remove(&token)
    }

    pub(super) fn replies(&self) -> impl Iterator<Item = (&u64, &ServiceResponse)> {
        self.replies.iter()
    }

    pub(super) fn reply(&self, token: u64) -> Option<&ServiceResponse> {
        self.replies.get(&token)
    }

    pub(super) fn reply_count(&self) -> usize {
        self.replies.len()
    }

    pub(super) fn reply_mut(&mut self, token: u64) -> Option<&mut ServiceResponse> {
        self.replies.get_mut(&token)
    }

    pub(super) fn revoke_replies(&mut self, owner: u64) {
        self.replies.retain(|_, q| q.owner != owner);
    }
}

impl Registry {
    #[cfg(test)]
    pub(super) fn active_work(&self) -> usize {
        self.active_work
    }
}

impl Registry {
    pub(super) fn token(&mut self) -> Result<u64, i32> {
        self.next = self
            .next
            .checked_add(1)
            .filter(|n| *n < 1 << 63)
            .ok_or(LIMIT)?;
        Ok(self.next)
    }
    pub(super) fn result(&mut self, bytes: Vec<u8>) -> Result<u64, i32> {
        if bytes.len() > MAX_BYTES || self.results.len() >= MAX_RESULTS {
            return Err(LIMIT);
        }
        let token = self.token()?;
        self.results.insert(token, bytes);
        Ok(token)
    }
    pub(super) fn revoke_private(&mut self, owner: u64) {
        self.private.retain(|_, p| p.owner != owner);
    }
    pub(super) fn live_contexts(&self) -> usize {
        self.sessions.len()
            + self.typed_calls.len()
            + self.clients.len()
            + self.targets.len()
            + self.composition_owners.len()
            + self.contract_targets.len()
            + self.contract_states.len()
            + self.contract_witnesses.len()
    }
}

// Work outlives cancellation of its session. Its resource slot ends only when the call returns.
pub(crate) struct Work;

impl Work {
    pub(crate) fn reserve() -> Result<Self, i32> {
        registry(|r| {
            if r.active_work >= MAX_WORK {
                return Err(LIMIT);
            }
            r.active_work += 1;
            Ok(Self)
        })
    }
}

pub(super) struct ResultRegistration {
    token: u64,
    committed: bool,
}

impl ResultRegistration {
    pub(super) fn reserve() -> Result<Self, i32> {
        registry(|r| {
            if r.results.len() >= MAX_RESULTS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.results.insert(token, Vec::new());
            Ok(Self {
                token,
                committed: false,
            })
        })
    }

    pub(super) fn commit(mut self, bytes: Vec<u8>) -> Result<u64, i32> {
        if bytes.len() > MAX_BYTES {
            return Err(LIMIT);
        }
        registry(|r| {
            let result = r.results.get_mut(&self.token).ok_or(INTERNAL)?;
            if !result.is_empty() {
                return Err(INTERNAL);
            }
            *result = bytes;
            Ok(())
        })?;
        self.committed = true;
        Ok(self.token)
    }
}

impl Drop for ResultRegistration {
    fn drop(&mut self) {
        if !self.committed {
            let _ = release(|r| {
                r.results.remove(&self.token).ok_or(INTERNAL)?;
                Ok(())
            });
        }
    }
}

impl Drop for Work {
    fn drop(&mut self) {
        let _ = release(|r| {
            r.active_work -= 1;
            Ok(())
        });
    }
}
