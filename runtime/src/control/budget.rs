use super::limits::MAX_BYTES;
use crate::host::private_json::wipe_json;
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::Value as Json;
use std::collections::BTreeMap;
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

const MAX_AGGREGATE_JSON_NODES: usize = 65_536;
const MAX_AGGREGATE_VALUE_BYTES: usize = 2 * MAX_BYTES;
pub(super) const MAX_SESSION_AGGREGATE_BYTES: usize = 4 * MAX_BYTES;
pub(super) const MAX_COMPLETED_INPUT_BYTES: usize = MAX_BYTES;
pub(super) const AGGREGATE_MATERIALIZATION_ENTRY_OVERHEAD: usize = 256;

pub(super) struct AggregatePayload {
    pub(super) value: Json,
    budget: Arc<AggregateBudget>,
    pub(super) charge: usize,
}
pub(super) struct AggregateBudget {
    pub(super) used: AtomicUsize,
    limit: usize,
    pub(super) per_value_limit: usize,
    pub(super) node_limit: usize,
}
impl AggregateBudget {
    pub(super) fn new(limit: usize) -> Arc<Self> {
        Self::with_limits(limit, MAX_AGGREGATE_VALUE_BYTES, MAX_AGGREGATE_JSON_NODES)
    }
    pub(super) fn with_limits(
        limit: usize,
        per_value_limit: usize,
        node_limit: usize,
    ) -> Arc<Self> {
        Arc::new(Self {
            used: AtomicUsize::new(0),
            limit,
            per_value_limit,
            node_limit,
        })
    }
    pub(super) fn reserve(&self, amount: usize) -> Result<()> {
        self.used
            .try_update(Ordering::AcqRel, Ordering::Acquire, |used| {
                used.checked_add(amount)
                    .filter(|total| *total <= self.limit)
            })
            .map(|_| ())
            .map_err(|_| anyhow!("control aggregate value budget exceeded"))
    }
    pub(super) fn release(&self, amount: usize) {
        let previous = self.used.fetch_sub(amount, Ordering::AcqRel);
        debug_assert!(previous >= amount);
    }
}
pub(crate) struct AggregateReservation {
    budget: Arc<AggregateBudget>,
    pub(super) charge: usize,
}
impl AggregateReservation {
    pub(super) fn new(budget: &Arc<AggregateBudget>, charge: usize) -> Result<Self> {
        budget.reserve(charge)?;
        Ok(Self {
            budget: Arc::clone(budget),
            charge,
        })
    }
}
impl Drop for AggregateReservation {
    fn drop(&mut self) {
        self.budget.release(self.charge);
    }
}
/// JSON output that keeps its aggregate materialization charge until the value is dropped.
pub struct AccountedJson {
    value: Json,
    reservations: Vec<AggregateReservation>,
}
impl std::fmt::Debug for AccountedJson {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_tuple("AccountedJson")
            .field(&"[redacted]")
            .finish()
    }
}
impl AccountedJson {
    pub(crate) fn new(value: Json, reservations: Vec<AggregateReservation>) -> Self {
        Self {
            value,
            reservations,
        }
    }
    pub fn as_json(&self) -> &Json {
        &self.value
    }
    pub(crate) fn into_parts(mut self) -> (Json, Vec<AggregateReservation>) {
        let value = std::mem::replace(&mut self.value, Json::Null);
        let reservations = std::mem::take(&mut self.reservations);
        (value, reservations)
    }
}
impl Deref for AccountedJson {
    type Target = Json;
    fn deref(&self) -> &Self::Target {
        &self.value
    }
}
impl PartialEq for AccountedJson {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}
impl Drop for AccountedJson {
    fn drop(&mut self) {
        wipe_json(&mut self.value);
    }
}
pub(crate) struct CompletedInputMap {
    pub values: BTreeMap<String, Json>,
    pub(super) reservation: AggregateReservation,
}
impl CompletedInputMap {
    pub(crate) fn try_clone_accounted(&self) -> Result<Self> {
        let reservation =
            AggregateReservation::new(&self.reservation.budget, self.reservation.charge)?;
        Ok(Self {
            values: self.values.clone(),
            reservation,
        })
    }
}
impl Deref for CompletedInputMap {
    type Target = BTreeMap<String, Json>;
    fn deref(&self) -> &Self::Target {
        &self.values
    }
}
impl DerefMut for CompletedInputMap {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.values
    }
}
impl PartialEq for CompletedInputMap {
    fn eq(&self, other: &Self) -> bool {
        self.values == other.values
    }
}
impl Drop for CompletedInputMap {
    fn drop(&mut self) {
        for value in self.values.values_mut() {
            wipe_json(value);
        }
    }
}
impl AggregatePayload {
    pub(super) fn from_borrowed(value: &Json, budget: &Arc<AggregateBudget>) -> Result<Arc<Self>> {
        let charge = aggregate_json_charge(value, budget.node_limit, budget.per_value_limit)?;
        budget.reserve(charge)?;
        Ok(Arc::new(Self {
            value: value.clone(),
            budget: Arc::clone(budget),
            charge,
        }))
    }
    pub(super) fn from_owned(mut value: Json, budget: &Arc<AggregateBudget>) -> Result<Arc<Self>> {
        let charge = match aggregate_json_charge(&value, budget.node_limit, budget.per_value_limit)
        {
            Ok(charge) => charge,
            Err(error) => {
                wipe_json(&mut value);
                return Err(error);
            }
        };
        if charge > budget.per_value_limit {
            wipe_json(&mut value);
            bail!("control aggregate value limit exceeded");
        }
        if let Err(error) = budget.reserve(charge) {
            wipe_json(&mut value);
            return Err(error);
        }
        Ok(Arc::new(Self {
            value,
            budget: Arc::clone(budget),
            charge,
        }))
    }
}
impl Drop for AggregatePayload {
    fn drop(&mut self) {
        wipe_json(&mut self.value);
        self.budget.release(self.charge);
    }
}
pub(super) fn aggregate_json_charge(
    value: &Json,
    node_limit: usize,
    byte_limit: usize,
) -> Result<usize> {
    // Charge a conservative retained-storage estimate before cloning borrowed trees.
    // Arc keeps later source references and environment copies from duplicating the payload.
    let mut pending = vec![value];
    let mut nodes = 0usize;
    let mut charge = 0usize;
    while let Some(value) = pending.pop() {
        nodes = nodes
            .checked_add(1)
            .ok_or_else(|| anyhow!("control aggregate node count overflow"))?;
        ensure!(
            nodes <= node_limit,
            "control aggregate JSON node limit exceeded"
        );
        charge = charge
            .checked_add(std::mem::size_of::<Json>() + 32)
            .ok_or_else(|| anyhow!("control aggregate size overflow"))?;
        match value {
            Json::String(text) => {
                charge = charge
                    .checked_add(
                        text.len()
                            .checked_mul(2)
                            .ok_or_else(|| anyhow!("control aggregate size overflow"))?,
                    )
                    .ok_or_else(|| anyhow!("control aggregate size overflow"))?;
            }
            Json::Array(values) => {
                ensure!(
                    pending
                        .len()
                        .checked_add(values.len())
                        .is_some_and(|count| count <= node_limit - nodes),
                    "control aggregate JSON node limit exceeded"
                );
                pending.extend(values);
            }
            Json::Object(values) => {
                ensure!(
                    pending
                        .len()
                        .checked_add(values.len())
                        .is_some_and(|count| count <= node_limit - nodes),
                    "control aggregate JSON node limit exceeded"
                );
                for (key, child) in values {
                    let key_charge = key
                        .len()
                        .checked_mul(2)
                        .and_then(|bytes| bytes.checked_add(48))
                        .ok_or_else(|| anyhow!("control aggregate size overflow"))?;
                    charge = charge
                        .checked_add(key_charge)
                        .ok_or_else(|| anyhow!("control aggregate size overflow"))?;
                    pending.push(child);
                }
            }
            Json::Null | Json::Bool(_) | Json::Number(_) => {}
        }
        ensure!(
            charge <= byte_limit,
            "control aggregate value limit exceeded"
        );
    }
    Ok(charge.max(1))
}
pub(super) fn json_map_materialization_charge(values: &BTreeMap<String, Json>) -> Result<usize> {
    let mut charge = 0usize;
    for (key, value) in values {
        let key_charge = key
            .len()
            .checked_mul(2)
            .and_then(|bytes| bytes.checked_add(AGGREGATE_MATERIALIZATION_ENTRY_OVERHEAD))
            .ok_or_else(|| anyhow!("control materialization size overflow"))?;
        let value_charge = aggregate_json_charge(value, MAX_AGGREGATE_JSON_NODES, MAX_BYTES)?;
        charge = charge
            .checked_add(key_charge)
            .and_then(|total| total.checked_add(value_charge))
            .ok_or_else(|| anyhow!("control materialization size overflow"))?;
        ensure!(
            charge <= MAX_BYTES,
            "control materialization limit exceeded"
        );
    }
    Ok(charge.max(1))
}
