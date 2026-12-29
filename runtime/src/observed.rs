use crate::chain_view::{FinalizedReceipt, Snapshot};

pub struct ObservedSnapshot {
    pub(crate) observer: std::sync::Arc<()>,
    pub(crate) snapshot: Snapshot,
}

impl std::ops::Deref for ObservedSnapshot {
    type Target = Snapshot;

    fn deref(&self) -> &Snapshot {
        &self.snapshot
    }
}

#[derive(Clone)]
pub struct ObservedInclusion {
    pub(crate) observer: std::sync::Arc<()>,
    pub(crate) receipt: std::sync::Arc<FinalizedReceipt>,
}

impl std::ops::Deref for ObservedInclusion {
    type Target = FinalizedReceipt;

    fn deref(&self) -> &FinalizedReceipt {
        &self.receipt
    }
}

impl ObservedInclusion {
    pub(crate) fn matches(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.observer, &other.observer) && self.receipt == other.receipt
    }

    pub(crate) fn included_in(&self, snapshot: &ObservedSnapshot) -> bool {
        std::sync::Arc::ptr_eq(&self.observer, &snapshot.observer)
            && snapshot.height >= self.height
            && (snapshot.height != self.height || snapshot.finalized_hash == self.block_hash)
            && (snapshot.height != self.finalized_height
                || snapshot.finalized_hash == self.finalized_hash)
    }
}
