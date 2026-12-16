import proofs.ConfidentialTokenMintRustWrites

/-! A single tagged map at every instruction boundary. Since checked steps
preserve occupied slots, final separation suffices for the entire replay. -/

namespace OpenZeppelinPort.ConfidentialTokenMintTaggedMemory

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintProcessorTyped ConfidentialTokenMintProcessorWhole
open ConfidentialTokenMintRustScalar ConfidentialTokenMintRustPoint
open ConfidentialTokenMintBitProcessor ConfidentialTokenMintRustWrites

def emptyAux (s : TypedState) (k : String) : Prop :=
  s.exponent k = none ∧ s.point k = none ∧ s.digest k = none

def count (s : TypedState) (k : String) : Nat :=
  (s.scalar.memory k).isSome.toNat + (s.exponent k).isSome.toNat +
    (s.point k).isSome.toNat + (s.digest k).isSome.toNat

def Separate (s : TypedState) : Prop := ∀ k, count s k ≤ 1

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
    (allowed : rows.all supported = _root_.Bool.true)
    (ok : runFinished ctx s rows = some final)
    (sep : Separate final) :
    (packedRun ctx (pack s) rows).map unpack = some final := by
  obtain ⟨mid, ran, finished⟩ := Option.bind_eq_some_iff.mp ok
  have same := (finishTyped_exact_tapes finished).1
  subst mid
  rw [replay allowed ran sep, Option.map_some, unpack_pack final sep]

end OpenZeppelinPort.ConfidentialTokenMintTaggedMemory
