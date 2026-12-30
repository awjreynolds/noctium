import proofs.EitherKeyRules
import proofs.EffectCallDecides
import Noctium.Compile.Resolve
import Noctium.EntryPointHash

namespace EitherKeyTest

open EitherKeyRules
open Noctium (Contract Entrypoint EvalContext)
open Noctium.Verification
open Noctium.Verification.NativeRelation (Assignment Hash Operand Scalar one zero)
open Noctium.EffectCall (assign execute published returnRow unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (consumed inputNames)
open Noctium.Zkir (Constraint)
open Noctium.Zkir.Constraint (Holds)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (ValidDigest Witness littleEndian
  preimage)

instance (bytes : List Nat) : Decidable (ValidDigest bytes) :=
  inferInstanceAs (Decidable (_ ∧ _))

def decided? (ctx : EvalContext) (hash : Hash) (w : Witness) (row : Constraint) :
    Option (Decidable (Holds ctx hash w row)) := by
  cases row
  all_goals first
    | exact some (by unfold Holds; infer_instance)
    | exact none

def accepts (ctx : EvalContext) (hash : Hash) (w : Witness) : Constraint → Bool
  | .persistentHash alignment inputs dst =>
    match preimage alignment (inputs.map (·.read w.native)) with
    | some bytes => match ctx.persistentHash32 bytes with
      | .ok digest => decide (digest = w.digest dst ∧ ValidDigest digest)
      | .error _ => false
    | none => false
  | row => match decided? ctx hash w row with
    | some decided => @decide _ decided
    | none => false

theorem accepts_holds {ctx : EvalContext} {hash : Hash} {w : Witness} {row : Constraint}
    (ok : accepts ctx hash w row = true) : Holds ctx hash w row := by
  unfold accepts at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i bytes found
    split at ok <;> try contradiction
    rename_i digest hashed
    obtain ⟨rfl, valid⟩ := of_decide_eq_true ok
    exact ⟨bytes, found, hashed, valid⟩
  · split at ok <;> try contradiction
    rename_i decided _
    exact @of_decide_eq_true _ decided ok

def attempt (circuit : ArtifactBytes.Bytes) (H : CodeHash) (hash : Hash) (s : Switch)
    (guess : List Constraint → Witness) : Except String Run := do
  match unsharedRows circuit with
  | .error reason => throw reason
  | .ok rows =>
    let w := guess rows
    if rows.all (accepts (context H) hash w) then
      match execute (published w rows) (machine s) with
      | some final => return ⟨consumed w.native (inputNames .private rows), final,
          (returnRow rows).map (·.read w.native), viewOf rows w⟩
      | none => throw "the published instructions do not run"
    else throw "a row refuses the assignment"

theorem attempt_runs {circuit : ArtifactBytes.Bytes} {H : CodeHash} {hash : Hash} {s : Switch}
    {guess : List Constraint → Witness} {run : Run}
    (made : attempt circuit H hash s guess = .ok run) : Runs circuit H hash s run := by
  unfold attempt at made
  split at made <;> try contradiction
  rename_i rows decoded
  dsimp only at made
  split at made <;> try contradiction
  rename_i all
  split at made <;> try contradiction
  rename_i final ran
  cases made
  exact ⟨rows, guess rows, decoded,
    fun row inside => accepts_holds (List.all_eq_true.mp all row inside),
    rfl, ran, rfl, rfl⟩

theorem two_views_refute {circuit : ArtifactBytes.Bytes} {H : CodeHash} {hash : Hash}
    {s : Switch} {guess other : List Constraint → Witness} {left right : Run}
    (one_ : attempt circuit H hash s guess = .ok left)
    (two : attempt circuit H hash s other = .ok right) (differ : left.view ≠ right.view) :
    ¬ ViewDependsOnStateAlone circuit :=
  fun rule => differ (same_view rule (attempt_runs one_) (attempt_runs two))

def assignment (call : Entrypoint) (H : CodeHash) (s : Switch) (code : Bytes32) (again : Bool)
    (rows : List Constraint) : Witness :=
  assign (context H) rows call.circuit.inputs (arguments code)
    [⟨"a", .bytes 32, s.A.bytes, true⟩, ⟨"b", .bytes 32, s.B.bytes, true⟩,
      ⟨"already", .bool, s.stopped, true⟩, ⟨"again", .bool, again, true⟩]

def zeros : Bytes32 := ⟨List.replicate 32 0, by simp, by simp⟩

def packed (bytes : List Nat) : Bytes32 :=
  if canonical : bytes.length = 32 ∧ ∀ byte ∈ bytes, byte < 256 then
    ⟨bytes, canonical.1, canonical.2⟩
  else zeros

def sha256 : CodeHash := fun code => packed
  ((Noctium.EntryPointHash.sha256Bytes ⟨(code.bytes.map UInt8.ofNat).toArray⟩).map UInt8.toNat)

def emitted (contract : Contract) (entry : Entrypoint) : Except String ArtifactBytes.Bytes :=
  match Noctium.Backend.Zkir.lowerPrunedEntrypoint contract.state
      (Noctium.Passes.pruneEntrypoint entry) Noctium.Compile.shippedRewrites with
  | .ok (_, json) => .ok (json.pretty ++ "\n").toUTF8.data.toList
  | .error refusal => .error refusal.message

end EitherKeyTest
