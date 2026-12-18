import proofs.BoundedScalarsReconstruction
import Noctium.Verification.ImpactDecimal

/-! The frame is the sorted projection of a parsed Rust BTreeMap. The observed
cell is separate from the input object. The decoder enforces exact names, JSON
string types, decimal spelling and bounds before converting to field elements.
JSON parsing, the origin of the ledger read and Rust execution are outside the
theorem. The replay compares concrete host executions against this projection. -/
namespace Noctium.BoundedScalarsABI

open Lean Verification NativeRelation BoundedScalarsVerification BoundedScalarsReconstruction
open BoundedScalarsRelation (streams)
open BoundedScalarsOperation (certifiedBytes)

/-- Exact checked declaration including its sole unsealed, default-alignment
cell. The result feeds the write and is absent from the committed ABI. -/
theorem layout :
    policy.subject.contract.state.map (fun s => (s.name, s.kind, s.sealed, s.cellAlignment?)) =
      [("total", .cell (.uint 510), Bool.false, none)] ∧
    policy.subject.entry.circuit = boundedRelation ∧
    policy.subject.entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
      [("expected", .uint 510, .«public»), ("left", .uint 255, .«private»),
       ("right", .uint 255, .«private»)] ∧
    policy.subject.entry.effects = applyEffects ∧
    policy.subject.entry.callInputs = [] ∧ policy.subject.entry.returns = [] :=
  ⟨rfl, rfl, source_layout.1, source_layout.2, rfl, rfl⟩

abbrev Frame := List (String × Json)

def encode (i : Inputs) : Frame :=
  [("expected", .str (toString i.expected)), ("left", .str (toString i.left)),
   ("right", .str (toString i.right))]

def parse (j : Json) : Option Nat :=
  match j with
  | .str s => ImpactDecimal.parseCanonical s
  | _ => none

theorem parse_iff (j : Json) (n : Nat) : parse j = some n ↔ j = .str (toString n) := by
  refine ⟨?_, fun h => h.symm ▸ ImpactDecimal.parseCanonical_toString n⟩
  cases j <;> simp [parse]
  rename_i s
  unfold ImpactDecimal.parseCanonical
  cases h : s.toNat? with
  | none => simp
  | some v =>
    by_cases printed : v.repr = s
    · simp [printed]
      rintro rfl
      exact printed.symm
    · simp [printed]

def decode (f : Frame) : Option Inputs := do
  let [("expected", x), ("left", l), ("right", r)] := f | none
  let i : Inputs := ⟨← parse x, ← parse l, ← parse r⟩
  if i.expected ≤ 510 ∧ i.left ≤ 255 ∧ i.right ≤ 255 then some i else none

private theorem checked_value {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then some x else none) = some y ↔ p ∧ x = y := by
  split <;> simp_all

theorem decode_iff (f : Frame) (i : Inputs) :
    decode f = some i ↔ f = encode i ∧ i.expected ≤ 510 ∧ i.left ≤ 255 ∧ i.right ≤ 255 := by
  constructor
  · unfold decode
    split
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, checked_value, parse_iff]
      rintro ⟨x, rfl, l, rfl, r, rfl, h, rfl⟩
      exact ⟨rfl, h⟩
    · simp
  · rintro ⟨rfl, he, hl, hr⟩
    simp only [encode, decode, parse, ImpactDecimal.parseCanonical_toString, Option.bind_eq_bind,
      Option.bind_some, he, hl, hr, and_self, ite_true]

def project (f : Frame) (prior : Nat) : Option InputStreams := do
  let i ← decode f
  if prior ≤ 510 then some (streams i.expected i.left i.right prior) else none

theorem project_iff (f : Frame) (prior : Nat) (raw : InputStreams) :
    project f prior = some raw ↔ ∃ i, f = encode i ∧ Encodes raw i prior := by
  simp only [project, Option.bind_eq_bind, Option.bind_eq_some_iff, decode_iff, checked_value]
  constructor
  · rintro ⟨i, ⟨rfl, he, hl, hr⟩, ht, rfl⟩
    exact ⟨i, rfl, rfl, he, hl, hr, ht⟩
  · rintro ⟨i, rfl, h⟩
    exact ⟨i, ⟨rfl, h.expected, h.left, h.right⟩, h.old, h.fields.symm⟩

variable {plan call : ArtifactBytes.Bytes}

/-- Native satisfaction is equivalent to a canonical bounded invocation
and success of the selected source policy, including the exact successor. -/
theorem accepted_iff (checked : certifiedBytes plan call) (hash : Hash) (f : Frame) (prior : Nat) :
    (∃ raw target w groups, project f prior = some raw ∧
      BoundedScalarsOperation.decode call = .ok target ∧
      CircuitSatisfies hash target.body raw w groups) ↔
    ∃ i, f = encode i ∧ i.expected ≤ 510 ∧ i.left ≤ 255 ∧ i.right ≤ 255 ∧ prior ≤ 510 ∧
      policy.subject.execute (invocation i prior) =
        .ok ([("result", .uint 510 i.expected)], state i.expected) := by
  constructor
  · rintro ⟨raw, target, w, groups, proj, parsed, sat⟩
    obtain ⟨i, rfl, repr⟩ := (project_iff f prior raw).mp proj
    obtain ⟨j, old, _, uniq, _, _, _, ran, _⟩ := reconstruct checked parsed sat
    obtain ⟨rfl, rfl⟩ := uniq i prior repr
    exact ⟨i, rfl, repr.expected, repr.left, repr.right, repr.old, ran⟩
  · rintro ⟨i, rfl, he, hl, hr, ht, ran⟩
    obtain ⟨_, _, _, target, w, groups, parsed, _, sat, _⟩ :=
      BoundedScalarsOperation.completeness plan call checked hash i prior he hl hr ht
        [("result", .uint 510 i.expected)] (state i.expected) ran
    exact ⟨_, target, w, groups, (project_iff _ _ _).mpr ⟨i, rfl, rfl, he, hl, hr, ht⟩,
      parsed, sat⟩

/-- No assumed source success or host inputs. Even though addition commutes,
the private tape determines the two named inputs in their original order. -/
theorem unique_frame (checked : certifiedBytes plan call) (hash : Hash)
    (raw : InputStreams) (target : NativeRelationJson.ScalarCall) (w : Assignment)
    (groups : List (List Scalar)) (parsed : BoundedScalarsOperation.decode call = .ok target)
    (sat : CircuitSatisfies hash target.body raw w groups) :
    ∃ i prior, project (encode i) prior = some raw ∧
      (∀ f old, project f old = some raw → f = encode i ∧ old = prior) ∧
      target.arguments = [] ∧ target.body.returns w = [] ∧
      BoundedScalarsOperation.Execution plan i prior groups := by
  obtain ⟨i, prior, enc, uniq, _, _, _, _, args, ret, effects⟩ := reconstruct checked parsed sat
  refine ⟨i, prior, (project_iff _ _ _).mpr ⟨i, rfl, enc⟩, ?_, args, ret, effects⟩
  intro f old projected
  obtain ⟨j, rfl, matches'⟩ := (project_iff f old raw).mp projected
  obtain ⟨rfl, rfl⟩ := uniq j old matches'
  exact ⟨rfl, rfl⟩

/-- Executable prediction for the independent runtime comparison. -/
def checkFrame (f : Frame) (prior : Nat) : _root_.Bool :=
  ((project f prior).map checkInputs).getD Bool.false

theorem checkFrame_iff (checked : certifiedBytes plan call) (hash : Hash) (f : Frame) (prior : Nat) :
    checkFrame f prior = Bool.true ↔
    ∃ raw target w groups, project f prior = some raw ∧
      BoundedScalarsOperation.decode call = .ok target ∧
      CircuitSatisfies hash target.body raw w groups := by
  unfold checkFrame
  cases h : project f prior with
  | none => simp
  | some raw => simp [checkInputs_iff checked hash]

end Noctium.BoundedScalarsABI
