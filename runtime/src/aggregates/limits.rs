pub const MAX_TRANSPORT_BYTES: usize = 1_048_576;
pub const MAX_LEAVES: usize = 4096;
pub const MAX_NODES: usize = 16384;
pub(crate) const MAX_FAB_OPERANDS: usize = 4096;
pub const MAX_DECLARATIONS: usize = 1024;
// Each checked layout/value node has fewer than sixteen JSON metadata nodes.
// This bounds malformed syntax before semantic layout validation, without a depth cap.
pub(super) const MAX_JSON_NODES: usize = 16 * MAX_NODES + 16;
