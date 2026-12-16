import proofs.ConfidentialTokenMintRustWrites

/-! A finite cross-type check for the mint processor. Only names written
by non-field rows need inspection when execution starts with fields alone.
Since checked steps preserve every occupied slot, separation at the end
suffices for each intermediate state. -/

namespace OpenZeppelinPort.ConfidentialTokenMintTaggedMemory

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintProcessorTyped ConfidentialTokenMintProcessorWhole
open ConfidentialTokenMintRustScalar ConfidentialTokenMintRustPoint
open ConfidentialTokenMintBitProcessor ConfidentialTokenMintRustWrites

def extra : Row → List String
  | .fromCoordinates _ _ name | .mulGenerator _ name | .pointMul _ _ name
  | .pointAdd _ _ name | .scalarFromNative _ name | .persistentHash _ _ name => [name]
  | _ => []

def emptyAux (s : TypedState) (k : String) : Prop :=
  s.exponent k = none ∧ s.point k = none ∧ s.digest k = none

private theorem native_empty {s next : TypedState} {k dst : String} {v : Scalar}
    (start : emptyAux s k) (ok : putNative s dst v = some next) : emptyAux next k := by
  obtain ⟨_, _, hp, he, hd, _⟩ := ConfidentialTokenMintProcessorStepSound.putNative_frame ok
  simpa [emptyAux, hp, he, hd] using start

private theorem point_empty {s next : TypedState} {k dst : String} {p : Nat × Nat}
    (start : emptyAux s k) (outside : k ∉ [dst]) (ok : putPoint s dst p = some next) :
    emptyAux next k := by
  obtain ⟨_, _, _, he, hd, frame⟩ := ConfidentialTokenMintProcessorStepSound.putPoint_frame ok
  simpa [emptyAux, frame k (by simpa using outside), he, hd] using start

private theorem step_empty {ctx : EvalContext} {s next : TypedState} {row : Row} {k : String}
    (start : emptyAux s k) (outside : k ∉ extra row)
    (ok : stepTyped ctx s row = some next) : emptyAux next k := by
  cases row with
  | scalar | guardedImpact =>
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp ok
    cases result
    exact start
  | intoCoordinates | bytesIntoNatives =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest <;> try contradiction
    obtain ⟨_, first, second⟩ := Option.bind_eq_some_iff.mp rest
    exact native_empty (native_empty start first) second
  | encode =>
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp ok
    exact native_empty start stored
  | scalarFromNative a dst =>
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp ok
    unfold putExponent at stored
    split at stored <;> try contradiction
    cases stored
    have ne : k ≠ dst := by simpa [extra] using outside
    simpa [emptyAux, ne] using start
  | persistentHash a b dst =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    split at stored <;> try contradiction
    unfold putDigest at stored
    split at stored <;> try contradiction
    cases stored
    have ne : k ≠ dst := by simpa [extra] using outside
    simpa [emptyAux, ne] using start
  | mulGenerator =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    split at stored <;> try contradiction
    exact point_empty start outside stored
  | fromCoordinates =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    split at stored <;> try contradiction
    split at stored <;> try contradiction
    exact point_empty start outside stored
  | pointMul | pointAdd =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest <;> try contradiction
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    split at stored <;> try contradiction
    exact point_empty start outside stored

private theorem run_empty {ctx : EvalContext} {s final : TypedState} {rows : List Row} {k : String}
    (start : emptyAux s k) (outside : k ∉ rows.flatMap extra)
    (ok : runTyped ctx s rows = some final) : emptyAux final k := by
  induction rows generalizing s with
  | nil => cases ok; exact start
  | cons row rows ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at outside
    obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (step_empty start outside.1 first) outside.2 rest

def count (s : TypedState) (k : String) : Nat :=
  (s.scalar.memory k).isSome.toNat + (s.exponent k).isSome.toNat +
    (s.point k).isSome.toNat + (s.digest k).isSome.toNat

def check (s : TypedState) (rows : List Row) : _root_.Bool :=
  (rows.flatMap extra).all fun k => decide (count s k ≤ 1)

def Separate (s : TypedState) : Prop := ∀ k, count s k ≤ 1

theorem checked_separate {ctx : EvalContext} {s final : TypedState} {rows : List Row}
    (start : ∀ k, emptyAux s k) (ok : runFinished ctx s rows = some final)
    (checked : check final rows = _root_.Bool.true) : Separate final := by
  obtain ⟨mid, ran, finished⟩ := Option.bind_eq_some_iff.mp ok
  have same := (finishTyped_exact_tapes finished).1
  subst mid
  intro k
  by_cases mem : k ∈ rows.flatMap extra
  · exact of_decide_eq_true (List.all_eq_true.mp checked k mem)
  obtain ⟨he, hp, hd⟩ := run_empty (start k) mem ran
  cases h : final.scalar.memory k <;> simp [count, h, he, hp, hd]

private theorem grows {α : Type} {x y : Option α} (ext : ∀ v, x = some v → y = some v) :
    x.isSome.toNat ≤ y.isSome.toNat := by
  cases x with
  | none => exact Nat.zero_le _
  | some v => rw [ext v rfl]; exact Nat.le_refl _

theorem earlier {s final : TypedState} (ext : TypedExtends s final) (sep : Separate final) :
    Separate s := by
  intro k
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (grows (ext.scalar k)) (grows (ext.exponent k))) (grows (ext.point k)))
    (grows (ext.digest k))) (sep k)

inductive Cell where
  | field (v : Scalar)
  | exponent (v : Fin Jubjub.scalarOrder)
  | point (p : Nat × Nat)
  | digest (data : List Nat)

structure Packed where
  memory : String → Option Cell
  publicTape : List Scalar
  privateTape : List Scalar
  activeTape : List Scalar
  groups : List (List Scalar)
  skips : List (Option Nat)

def pack (s : TypedState) : Packed where
  memory k := match s.scalar.memory k, s.exponent k, s.point k, s.digest k with
    | some x, _, _, _ => some (.field x)
    | _, some x, _, _ => some (.exponent x)
    | _, _, some x, _ => some (.point x)
    | _, _, _, some x => some (.digest x)
    | _, _, _, _ => none
  publicTape := s.scalar.publicTape
  privateTape := s.scalar.privateTape
  activeTape := s.scalar.activeTape
  groups := s.scalar.groups
  skips := s.scalar.skips

def unpack (s : Packed) : TypedState where
  scalar := {
    memory := fun k => match s.memory k with | some (.field x) => some x | _ => none
    publicTape := s.publicTape, privateTape := s.privateTape, activeTape := s.activeTape
    groups := s.groups, skips := s.skips }
  exponent k := match s.memory k with | some (.exponent x) => some x | _ => none
  point k := match s.memory k with | some (.point x) => some x | _ => none
  digest k := match s.memory k with | some (.digest x) => some x | _ => none

private theorem lookup (s : TypedState) (sep : Separate s) (k : String) :
    (unpack (pack s)).scalar.memory k = s.scalar.memory k ∧
    (unpack (pack s)).exponent k = s.exponent k ∧
    (unpack (pack s)).point k = s.point k ∧
    (unpack (pack s)).digest k = s.digest k := by
  have h := sep k
  cases a : s.scalar.memory k <;> cases b : s.exponent k <;>
    cases c : s.point k <;> cases d : s.digest k <;>
    simp [count, a, b, c, d, unpack, pack] at h ⊢

theorem unpack_pack (s : TypedState) (sep : Separate s) : unpack (pack s) = s := by
  have f := funext fun k => (lookup s sep k).1
  have e := funext fun k => (lookup s sep k).2.1
  have p := funext fun k => (lookup s sep k).2.2.1
  have d := funext fun k => (lookup s sep k).2.2.2
  change TypedState.mk (ScalarState.mk (unpack (pack s)).scalar.memory
    s.scalar.publicTape s.scalar.privateTape s.scalar.activeTape s.scalar.groups s.scalar.skips)
    (unpack (pack s)).exponent (unpack (pack s)).point (unpack (pack s)).digest = s
  rw [f, e, p, d]

/-- Only a single tagged memory crosses instruction boundaries. -/
def packedRun (ctx : EvalContext) (s : Packed) : List Row → Option Packed
  | [] => some s
  | row :: rest => do
    let next ← insertStep ctx (unpack s) row
    packedRun ctx (pack next) rest

private theorem replay {ctx : EvalContext} {s final : TypedState} {rows : List Row}
    (allowed : rows.all supported = _root_.Bool.true)
    (ok : runTyped ctx s rows = some final) (sep : Separate final) :
    packedRun ctx (pack s) rows = some (pack final) := by
  induction rows generalizing s with
  | nil => cases ok; rfl
  | cons row rows ih =>
    have before := earlier (runTyped_extends ok) sep
    obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨width, widths⟩ := Bool.and_eq_true_iff.mp allowed
    rw [← byteStep_eq ctx s row width, ← checked_step_eq] at first
    have inserted := step_ok (accepted_step (accepted_insert first))
    rw [packedRun, unpack_pack s before, inserted]
    exact ih widths rest

theorem packed_finished {ctx : EvalContext} {s final : TypedState} {rows : List Row}
    (start : ∀ k, emptyAux s k) (allowed : rows.all supported = _root_.Bool.true)
    (ok : runFinished ctx s rows = some final)
    (checked : check final rows = _root_.Bool.true) :
    (packedRun ctx (pack s) rows).map unpack = some final := by
  have sep := checked_separate start ok checked
  obtain ⟨mid, ran, finished⟩ := Option.bind_eq_some_iff.mp ok
  have same := (finishTyped_exact_tapes finished).1
  subst mid
  rw [replay allowed ran sep, Option.map_some, unpack_pack final sep]

theorem conflict (s : TypedState) (name : String) (v : Scalar) (p : Nat × Nat)
    (field : s.scalar.memory name = some v) (point : s.point name = some p) :
    check s [.fromCoordinates (.immediate zero) (.immediate one) name] = _root_.Bool.false := by
  simp [check, extra, count, field, point]
  omega

end OpenZeppelinPort.ConfidentialTokenMintTaggedMemory
