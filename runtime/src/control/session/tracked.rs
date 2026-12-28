use super::super::budget::{
    AGGREGATE_MATERIALIZATION_ENTRY_OVERHEAD, AggregateBudget, AggregatePayload,
    AggregateReservation,
};
use super::super::limits::MAX_BYTES;
use super::super::types::{Type, parse_type};
use super::constant_flow::{Constants, Known, known_cast};
use crate::{Value, value::input_value, witness};
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use std::sync::Arc;

impl Type {
    pub(super) fn coerce(&self, mut value: Tracked) -> Result<Tracked> {
        match self {
            Self::Unit => {
                ensure!(
                    value.value.is_none() && value.aggregate.is_none(),
                    "control value type mismatch"
                );
                value.known = Some(None);
            }
            Self::Scalar(ty) => {
                ensure!(value.aggregate.is_none(), "control value type mismatch");
                value.value = Some(
                    value
                        .value
                        .take()
                        .ok_or_else(|| anyhow!("control scalar required"))?
                        .cast(ty)?,
                );
                value.known = known_cast(self, value.known.take());
            }
            Self::Aggregate(token) => {
                ensure!(value.value.is_none(), "control value type mismatch");
                let aggregate = value
                    .aggregate
                    .as_mut()
                    .ok_or_else(|| anyhow!("control aggregate required"))?;
                ensure!(&aggregate.token == token, "control aggregate type mismatch");
                value.known = None;
            }
        }
        Ok(value)
    }
}

pub(super) fn known_environment(env: &Env) -> Constants {
    env.iter()
        .map(|(n, v)| (n.clone(), v.known.clone()))
        .collect()
}

#[derive(Clone)]
pub(super) struct Tracked {
    pub(super) value: Option<Value>,
    pub(super) aggregate: Option<AggregateValue>,
    pub(super) taint: bool,
    pub(super) control_taint: bool,
    pub(super) leaf_taints: Arc<Vec<bool>>,
    pub(super) known: Known,
}
#[derive(Clone)]
pub(super) struct AggregateValue {
    pub(super) token: String,
    pub(super) payload: Arc<AggregatePayload>,
}

impl Tracked {
    pub(super) fn unit() -> Self {
        Self {
            value: None,
            aggregate: None,
            taint: false,
            control_taint: false,
            leaf_taints: Arc::new(vec![]),
            known: Some(None),
        }
    }
    pub(super) fn scalar(value: Value, taint: bool) -> Self {
        let known = if taint {
            None
        } else {
            Some(Some(value.clone()))
        };
        Self {
            value: Some(value),
            aggregate: None,
            taint,
            control_taint: false,
            leaf_taints: Arc::new(vec![]),
            known,
        }
    }
    pub(super) fn aggregate(
        token: String,
        payload: Arc<AggregatePayload>,
        leaf_taints: Vec<bool>,
        control_taint: bool,
    ) -> Self {
        Self {
            value: None,
            aggregate: Some(AggregateValue { token, payload }),
            taint: false,
            control_taint,
            leaf_taints: Arc::new(leaf_taints),
            known: None,
        }
    }
    pub(super) fn is_tainted(&self) -> bool {
        self.taint || self.control_taint || self.leaf_taints.iter().any(|taint| *taint)
    }
    pub(super) fn add_control_taint(&mut self, taint: bool) {
        self.control_taint |= taint;
        if taint {
            self.known = None;
        }
    }
    pub(super) fn disclose(&mut self) {
        self.taint = false;
        self.control_taint = false;
        Arc::make_mut(&mut self.leaf_taints).fill(false);
        self.known = if self.aggregate.is_some() {
            None
        } else {
            Some(self.value.clone())
        };
    }
    pub(super) fn public_json(&self) -> Json {
        self.value
            .as_ref()
            .map(Value::public_json)
            .or_else(|| {
                self.aggregate
                    .as_ref()
                    .map(|value| value.payload.value.clone())
            })
            .unwrap_or(Json::Null)
    }
    pub(super) fn canonical_json(&self, ty: &Type) -> Result<Json> {
        match ty {
            Type::Unit => Ok(json!({"kind":"unit"})),
            Type::Scalar(_) => self
                .value
                .as_ref()
                .map(Value::public_json)
                .ok_or_else(|| anyhow!("control scalar required")),
            Type::Aggregate(token) => {
                let aggregate = self
                    .aggregate
                    .as_ref()
                    .ok_or_else(|| anyhow!("control aggregate required"))?;
                ensure!(&aggregate.token == token, "control aggregate type mismatch");
                Ok(aggregate.payload.value.clone())
            }
        }
    }
    pub(super) fn materialization_charge(&self, key_bytes: usize) -> Result<usize> {
        let value_charge = self
            .aggregate
            .as_ref()
            .map(|value| value.payload.charge)
            .unwrap_or(0);
        value_charge
            .checked_add(
                key_bytes
                    .checked_mul(2)
                    .ok_or_else(|| anyhow!("control materialization size overflow"))?,
            )
            .and_then(|charge| charge.checked_add(AGGREGATE_MATERIALIZATION_ENTRY_OVERHEAD))
            .ok_or_else(|| anyhow!("control materialization size overflow"))
    }
    pub(super) fn boolean(&self) -> Result<bool> {
        match self.value {
            Some(Value::Bool(b)) => Ok(b),
            _ => bail!("control Boolean required"),
        }
    }
}
pub(super) fn reserve_witness_arguments(
    budget: &Arc<AggregateBudget>,
    values: &[Tracked],
    parameters: &[witness::Parameter],
) -> Result<AggregateReservation> {
    ensure!(
        values.len() == parameters.len(),
        "typed witness argument count"
    );
    let mut charge = 0usize;
    for (value, parameter) in values.iter().zip(parameters) {
        charge = charge
            .checked_add(value.materialization_charge(parameter.name.len())?)
            .ok_or_else(|| anyhow!("typed witness argument size overflow"))?;
        ensure!(
            charge <= MAX_BYTES,
            "typed witness argument materialization limit exceeded"
        );
    }
    AggregateReservation::new(budget, charge)
}
pub(super) fn tracked_from_json(
    registry: &witness::Registry,
    token: &str,
    value: &Json,
    private: bool,
    aggregate_budget: &Arc<AggregateBudget>,
) -> Result<Tracked> {
    match parse_type(token, registry)? {
        Type::Unit => {
            registry.validate(token, value)?;
            let mut tracked = Tracked::unit();
            tracked.control_taint = private;
            Ok(tracked)
        }
        Type::Scalar(_) => {
            registry.validate(token, value)?;
            Ok(Tracked::scalar(input_value(token, value)?, private))
        }
        Type::Aggregate(aggregate_token) => {
            let payload = AggregatePayload::from_borrowed(value, aggregate_budget)?;
            let leaves = registry.flatten_leaves(token, &payload.value)?;
            Ok(Tracked::aggregate(
                aggregate_token,
                payload,
                vec![private; leaves.len()],
                private && leaves.is_empty(),
            ))
        }
    }
}
pub(super) type Env = Arc<BTreeMap<String, Tracked>>;

#[cfg(test)]
mod aggregate_budget_tests {
    use super::{AggregateBudget, AggregatePayload, Tracked, reserve_witness_arguments};
    use serde_json::json;
    use std::sync::Arc;

    #[test]
    fn aggregate_aliases_share_one_retained_payload_charge() {
        let budget = AggregateBudget::with_limits(512, 512, 16);
        let value = json!({"kind":"struct","fields":{"secret":"987654321"}});
        let payload = AggregatePayload::from_borrowed(&value, &budget).unwrap();
        let charged = budget.used.load(std::sync::atomic::Ordering::Acquire);
        assert!(charged > 0);
        let alias = Arc::clone(&payload);
        drop(payload);
        assert_eq!(
            budget.used.load(std::sync::atomic::Ordering::Acquire),
            charged
        );
        drop(alias);
        assert_eq!(budget.used.load(std::sync::atomic::Ordering::Acquire), 0);
    }

    #[test]
    fn aggregate_node_and_storage_caps_reject_before_retaining_values() {
        let node_budget = AggregateBudget::with_limits(4096, 4096, 2);
        let too_many_nodes = json!([{"value":0}]);
        crate::refusal::refused(
            AggregatePayload::from_borrowed(&too_many_nodes, &node_budget),
            "control aggregate JSON node limit exceeded",
        );
        assert_eq!(
            node_budget.used.load(std::sync::atomic::Ordering::Acquire),
            0
        );

        let storage_budget = AggregateBudget::with_limits(4096, 96, 16);
        let too_large = json!({"value":"a string larger than the configured test storage bound"});
        crate::refusal::refused(
            AggregatePayload::from_borrowed(&too_large, &storage_budget),
            "control aggregate value limit exceeded",
        );
        assert_eq!(
            storage_budget
                .used
                .load(std::sync::atomic::Ordering::Acquire),
            0
        );
    }

    #[test]
    fn aliased_witness_arguments_reserve_total_copy_charge_before_materialization() {
        let budget = AggregateBudget::with_limits(512, 512, 16);
        let value = json!({"kind":"struct","fields":{"secret":"123456789"}});
        let payload = AggregatePayload::from_borrowed(&value, &budget).unwrap();
        let tracked = Tracked::aggregate("Aggregate:Claim".into(), payload, vec![false], false);
        let values = vec![tracked.clone(), tracked];
        let parameters = vec![
            crate::witness::Parameter {
                name: "left".into(),
                type_token: "Aggregate:Claim".into(),
            },
            crate::witness::Parameter {
                name: "right".into(),
                type_token: "Aggregate:Claim".into(),
            },
        ];
        let before = budget.used.load(std::sync::atomic::Ordering::Acquire);
        crate::refusal::refused(
            reserve_witness_arguments(&budget, &values, &parameters),
            "control aggregate value budget exceeded",
        );
        assert_eq!(
            budget.used.load(std::sync::atomic::Ordering::Acquire),
            before
        );
    }
}
