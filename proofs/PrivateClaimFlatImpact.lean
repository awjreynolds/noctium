import proofs.PrivateClaimNativeState
import Noctium.Verification.ImpactGroupFraming

namespace Noctium.PrivateClaimNativeState

open Verification Verification.NativeRelation Verification.ImpactNoopPreview
open Verification.ImpactStatementPayload Verification.ImpactGroupFraming

theorem unique_flat_claim (w : Assignment) (other : List (PreviewEntry (List Scalar)))
    (valid : ∀ group ∈ activeProjection other, framed group = _root_.Bool.true)
    (same : payload id other = (callProgram.groups w).flatten) :
    coalesceNoops other = (NativeState.groups (operations w)).map PreviewEntry.active := by
  rw [groups_encoding] at same
  exact active_unique _ other (by with_unfolding_all rfl) valid same

end Noctium.PrivateClaimNativeState
