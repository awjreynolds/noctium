import proofs.ConfidentialTokenMintTaggedMemory

/-! A decoded row writes only its declared destinations. Each name belongs
to at most one memory lane, including after a two-field projection. -/
namespace OpenZeppelinPort.ConfidentialTokenMintWireStep

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintProcessorTyped ConfidentialTokenMintTaggedMemory
open ConfidentialTokenMintProcessorStepSound (putNative_frame)

/-- Names outside the decoder's context have no value in any lane. -/
def Bound (s : TypedState) (names : List String) : Prop :=
  ∀ k, k ∉ names → s.scalar.memory k = none ∧ emptyAux s k

private theorem empty_iff (s : TypedState) (k : String) :
    count s k = 0 ↔ s.scalar.memory k = none ∧ emptyAux s k := by
  simp [count, emptyAux, and_assoc]

private theorem emit_frame {s next : ScalarState} {values : List Scalar} {active : _root_.Bool}
    (ok : emitImpact s values active = some next) : next.memory = s.memory := by
  unfold emitImpact at ok
  repeat' first | split at ok | contradiction | cases ok; rfl

private theorem scalar_frame {s next : ScalarState} {ins : Instruction}
    (ok : step s (.scalar ins) = some next)
    (k : String) (outside : k ∉ (Row.scalar ins).destinations.map Prod.fst) :
    next.memory k = s.memory k := by
  cases ins with
  | input v name =>
    have ne : k ≠ name := by simpa [Row.destinations] using outside
    cases v with
    | «public» =>
      cases h : s.publicTape <;> cases m : s.memory name <;>
        simp [step, popInput, h, put, m] at ok <;> subst next <;> simp [ne]
    | «private» =>
      cases h : s.privateTape <;> cases m : s.memory name <;>
        simp [step, popInput, h, put, m] at ok <;> subst next <;> simp [ne]
  | boolean | bits | «assert» =>
    obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp ok
    split at checked <;> cases checked
    rfl
  | equal =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp rest
    split at checked <;> cases checked
    rfl
  | add _ _ name | mul _ _ name | testEq _ _ name =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, written⟩ := Option.bind_eq_some_iff.mp rest
    exact (put_preserves_existing written).2.2 k (by simpa [Row.destinations] using outside)
  | lessThan _ _ _ name =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, written⟩ := Option.bind_eq_some_iff.mp rest
    split at written <;> try contradiction
    exact (put_preserves_existing written).2.2 k (by simpa [Row.destinations] using outside)
  | select _ _ _ name =>
    have ne : k ≠ name := by simpa [Row.destinations] using outside
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, written⟩ := Option.bind_eq_some_iff.mp rest
    split at written
    · exact (put_preserves_existing written).2.2 k ne
    · split at written <;> try contradiction
      exact (put_preserves_existing written).2.2 k ne
  | impact =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · obtain ⟨_, _, emitted⟩ := Option.bind_eq_some_iff.mp rest
      rw [emit_frame emitted]
    · split at rest <;> try contradiction
      rw [emit_frame rest]
  | «output» values =>
    cases values <;> simp [step] at ok
    cases ok
    rfl
  | _ => simp [step] at ok

/-- Two fields written by a projection still affect only one lane per name. -/
private def Writes (s next : TypedState) (keys : List String) : Prop :=
  ∀ k, count next k ≤ count s k + if k ∈ keys then 1 else 0

private theorem fields {s next : TypedState} {keys : List String}
    (exponents : next.exponent = s.exponent) (points : next.point = s.point)
    (digests : next.digest = s.digest)
    (frame : ∀ k, k ∉ keys → next.scalar.memory k = s.scalar.memory k) :
    Writes s next keys := by
  intro k
  unfold count
  rw [exponents, points, digests]
  by_cases mem : k ∈ keys
  · rw [ite_eq_left mem]
    have h : (next.scalar.memory k).isSome.toNat ≤ 1 := by
      cases next.scalar.memory k <;> simp
    omega
  · rw [ite_eq_right mem, frame k mem, Nat.add_zero]
    exact Nat.le_refl _

private theorem point {s next : TypedState} {d : String} {p : Nat × Nat}
    (ok : putPoint s d p = some next) : Writes s next [d] := by
  unfold putPoint at ok
  split at ok <;> try contradiction
  cases ok
  intro k
  by_cases h : k = d <;> simp [count, h] <;> omega

private theorem writes {ctx : EvalContext} {s next : TypedState} {row : Row}
    (ok : stepTyped ctx s row = some next) :
    Writes s next (row.destinations.map Prod.fst) := by
  cases row with
  | scalar ins =>
    obtain ⟨_, stepOk, result⟩ := Option.bind_eq_some_iff.mp ok
    cases result
    exact fields rfl rfl rfl (scalar_frame (ins := ins) stepOk)
  | guardedImpact guard inputs =>
    obtain ⟨_, stepOk, result⟩ := Option.bind_eq_some_iff.mp ok
    cases result
    exact fields rfl rfl rfl
      (scalar_frame (ins := .impact (.reference guard) inputs) stepOk)
  | intoCoordinates _ x y | bytesIntoNatives _ x y =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest <;> try contradiction
    obtain ⟨_, first, second⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, p, e, d, f⟩ := putNative_frame first
    obtain ⟨_, _, p', e', d', f'⟩ := putNative_frame second
    refine fields (e'.trans e) (p'.trans p) (d'.trans d) ?_
    intro k outside
    have ne : k ≠ x ∧ k ≠ y := by simpa [Row.destinations] using outside
    exact (f' k ne.2).trans (f k ne.1)
  | encode =>
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, p, e, d, f⟩ := putNative_frame stored
    exact fields e p d (fun k h => f k (by simpa [Row.destinations] using h))
  | scalarFromNative _ dst =>
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp ok
    unfold putExponent at stored
    split at stored <;> try contradiction
    cases stored
    intro k
    by_cases h : k = dst <;> simp [Row.destinations, count, h] <;> omega
  | persistentHash _ _ dst =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    split at stored <;> try contradiction
    unfold putDigest at stored
    split at stored <;> try contradiction
    cases stored
    intro k
    by_cases h : k = dst <;> simp [Row.destinations, count, h] <;> omega
  | mulGenerator =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    split at stored <;> try contradiction
    exact point stored
  | fromCoordinates =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    split at stored <;> try contradiction
    split at stored <;> try contradiction
    exact point stored
  | pointMul | pointAdd =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest <;> try contradiction
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    split at stored <;> try contradiction
    exact point stored

/-- Fresh destinations keep all occupied wires separate and inside the
extended decoder context. The argument needs no terminal memory check. -/
theorem preserve {ctx : EvalContext} {s next : TypedState} {row : Row} {names : List String}
    (sep : Separate s) (bound : Bound s names)
    (fresh : ∀ k ∈ row.destinations.map Prod.fst, k ∉ names)
    (ok : stepTyped ctx s row = some next) :
    Separate next ∧ Bound next (row.destinations.map Prod.fst ++ names) := by
  have changed := writes ok
  have empty (k : String) (outside : k ∉ names) : count s k = 0 :=
    (empty_iff s k).mpr (bound k outside)
  constructor
  · intro k
    have h := changed k
    split at h
    · rename_i mem
      rwa [empty k (fresh k mem), Nat.zero_add] at h
    · exact Nat.le_trans h (sep k)
  · intro k outside
    simp only [List.mem_append, not_or] at outside
    have h := changed k
    rw [ite_eq_right outside.1, empty k outside.2] at h
    exact (empty_iff next k).mp (Nat.eq_zero_of_le_zero h)

end OpenZeppelinPort.ConfidentialTokenMintWireStep
