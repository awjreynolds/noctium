use crate::client::{FinalizedReceipt, Snapshot};

pub struct ObservedSnapshot {
    pub(super) observer: std::sync::Arc<()>,
    pub(super) snapshot: Snapshot,
}

impl std::ops::Deref for ObservedSnapshot {
    type Target = Snapshot;

    fn deref(&self) -> &Snapshot {
        &self.snapshot
    }
}

#[derive(Clone)]
pub struct ObservedInclusion {
    pub(super) observer: std::sync::Arc<()>,
    pub(super) receipt: std::sync::Arc<FinalizedReceipt>,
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
