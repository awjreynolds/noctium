//! Admission of a deployed caller and callee as one certified pair.
//!
//! A joint proof covers two exact operations in two exact states. The ledger does not know
//! about certificates: it accepts any pair whose claims, proofs and transcripts are valid.
//! A host calls [`CertifiedPair::admit`] before it approves a composed intent, with the two
//! contract states from the snapshot to which that intent is bound.
use crate::{Db, Plan, create_state, root_layout::split_root};
use coin_structure::contract::ContractAddress;
use onchain_runtime::state::{ChargedState, ContractOperation, ContractState, EntryPointBuf};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fmt};
use transient_crypto::proofs::VerifierKey;

/// Which contract of the pair a refusal is about.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Side {
    Caller,
    Callee,
}

/// Why a deployed pair is not the certified pair.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Refusal {
    /// The certified values do not describe a state of the certified plan.
    Certificate(Side, String),
    /// The contract has a missing, additional or renamed operation.
    OperationNames(Side),
    /// The certified operation has another verifier key, keeps an older one beside it, or has a
    /// circuit attached.
    VerifierKey(Side),
    /// The caller stores the address of another contract.
    CalleeAddress,
    /// The contract holds other data.
    State(Side),
    /// The contract has a maintenance authority, which could replace an operation.
    MaintenanceAuthority(Side),
    /// The contract holds tokens which the certified state does not mention.
    Balance(Side),
}

impl fmt::Display for Refusal {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (side, reason) = match self {
            Self::Certificate(side, error) => (side, format!("certified state: {error}")),
            Self::OperationNames(side) => (side, "operation names".into()),
            Self::VerifierKey(side) => (side, "verifier key".into()),
            Self::CalleeAddress => (&Side::Caller, "stored callee address".into()),
            Self::State(side) => (side, "state".into()),
            Self::MaintenanceAuthority(side) => (side, "maintenance authority".into()),
            Self::Balance(side) => (side, "token balance".into()),
        };
        let side = match side {
            Side::Caller => "caller",
            Side::Callee => "callee",
        };
        write!(
            formatter,
            "{side} differs from the certified pair: {reason}"
        )
    }
}

impl std::error::Error for Refusal {}

/// One contract with exactly one operation, which has a certificate.
pub struct CertifiedContract<'a> {
    /// The compiled plan of the certified operation. It fixes the name and the state layout.
    pub plan: &'a Plan,
    /// The verifier key generated from the certified circuit.
    pub verifier: &'a VerifierKey,
    /// A value for every declared cell, as [`create_state`] reads it.
    pub values: BTreeMap<String, Json>,
}

/// A caller and a callee whose certificates were joined by one proof.
pub struct CertifiedPair<'a> {
    /// Omit the cell named by `callee_cell` from the caller's values.
    pub caller: CertifiedContract<'a>,
    pub callee: CertifiedContract<'a>,
    /// The caller's `Bytes<32>` cell which holds the address of its callee.
    pub callee_cell: &'a str,
}

impl CertifiedContract<'_> {
    fn check_operation(&self, side: Side, found: &ContractState<Db>) -> Result<(), Refusal> {
        let name = EntryPointBuf(self.plan.entrypoint.as_bytes().to_vec());
        let Some(operation) = found.operations.get(&name) else {
            return Err(Refusal::OperationNames(side));
        };
        if found.operations.size() != 1 {
            return Err(Refusal::OperationNames(side));
        }
        if *operation != ContractOperation::new(Some(self.verifier.clone()), None) {
            return Err(Refusal::VerifierKey(side));
        }
        Ok(())
    }

    fn state(&self, side: Side) -> Result<ChargedState<Db>, Refusal> {
        create_state(self.plan, &self.values)
            .map_err(|error| Refusal::Certificate(side, error.to_string()))
    }
}

/// Everything outside the data and the operations must be as a plain deployment leaves it.
fn check_remainder(side: Side, found: &ContractState<Db>) -> Result<(), Refusal> {
    let plain = ContractState::<Db>::default();
    if found.maintenance_authority != plain.maintenance_authority {
        return Err(Refusal::MaintenanceAuthority(side));
    }
    if found.balance != plain.balance {
        return Err(Refusal::Balance(side));
    }
    Ok(())
}

impl CertifiedPair<'_> {
    /// Compare a deployed caller and callee with the certified pair.
    ///
    /// Operations are compared before states, so a contract which runs other code is never
    /// reported as a state difference. The result covers the given states only. A later
    /// change to either contract needs a new check.
    pub fn admit(
        &self,
        caller: &ContractState<Db>,
        callee_address: &ContractAddress,
        callee: &ContractState<Db>,
    ) -> Result<(), Refusal> {
        self.caller.check_operation(Side::Caller, caller)?;
        self.callee.check_operation(Side::Callee, callee)?;
        self.check_caller_state(caller, callee_address)?;
        if callee.data != self.callee.state(Side::Callee)? {
            return Err(Refusal::State(Side::Callee));
        }
        check_remainder(Side::Caller, caller)?;
        check_remainder(Side::Callee, callee)
    }

    fn check_caller_state(
        &self,
        caller: &ContractState<Db>,
        callee_address: &ContractAddress,
    ) -> Result<(), Refusal> {
        let invalid = |reason: &str| Refusal::Certificate(Side::Caller, reason.into());
        let state = &self.caller.plan.state;
        let index = state
            .iter()
            .position(|cell| cell.name == self.callee_cell)
            .ok_or_else(|| invalid("the plan has no cell for the callee address"))?;
        let mut values = self.caller.values.clone();
        let stored = json!({"kind": "bytes", "values": callee_address.0.0});
        if values.insert(self.callee_cell.into(), stored).is_some() {
            return Err(invalid(
                "the callee address must come from the deployed pair",
            ));
        }
        let expected = CertifiedContract {
            values,
            ..self.caller
        }
        .state(Side::Caller)?;
        let entries = crate::ledger_schema::key_codec::root_entries(self.caller.plan);
        let fields = |state: &ChargedState<Db>| split_root(state.get_ref(), entries).ok();
        if let (Some(found), Some(expected)) = (fields(&caller.data), fields(&expected))
            && found[index] != expected[index]
        {
            return Err(Refusal::CalleeAddress);
        }
        if caller.data != expected {
            return Err(Refusal::State(Side::Caller));
        }
        Ok(())
    }
}
