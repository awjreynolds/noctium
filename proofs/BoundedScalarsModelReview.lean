import Noctium.Backend.NativeProducer
import Noctium.Verification.GenericStateEncoding
import Noctium.Verification.ArtifactBytes

/-! Local obligations for the operation model change from ada1574c.
The assertion update starts from an empty list. Each update preserves
uniqueness. This comparison excludes arbitrary duplicate initial lists. -/
namespace Noctium.BoundedScalarsModelReview
open Backend.Native

theorem assertion_step (s : State) (t : Term) (unique : s.establishedAssertions.Nodup) :
    s.assertionsWith t = (t :: s.establishedAssertions).eraseDups ∧
    (s.assertionsWith t).Nodup := by
  have kept : (s.establishedAssertions.filter fun x => !(x == t)).Nodup :=
    List.Pairwise.filter _ unique
  constructor
  · rw [List.eraseDups_cons, Verification.GenericStateEncoding.eraseDups_eq_self_of_nodup _ kept]
    rfl
  · apply List.nodup_cons.mpr
    exact ⟨by simp, kept⟩

def updates (s : State) (ts : List Term) : State :=
  ts.foldl (fun acc t => {acc with establishedAssertions := acc.assertionsWith t}) s

theorem assertion_history (ts : List Term) (s : State) (unique : s.establishedAssertions.Nodup) :
    (updates s ts).establishedAssertions =
      ts.foldl (fun xs t => (t :: xs).eraseDups) s.establishedAssertions := by
  induction ts generalizing s with
  | nil => rfl
  | cons t rest ih =>
    have step := assertion_step s t unique
    unfold updates
    rw [List.foldl_cons, List.foldl_cons, ← step.1]
    exact ih {s with establishedAssertions := s.assertionsWith t} step.2

theorem original_byte_limit (bytes : Verification.ArtifactBytes.Bytes) :
    Verification.ArtifactBytes.parse bytes =
      Verification.ArtifactBytes.parseWithLimit 65536 bytes := by rfl

end Noctium.BoundedScalarsModelReview
