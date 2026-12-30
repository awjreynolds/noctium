import proofs.TwoPersonRules
import proofs.CellCall

namespace TwoPersonCells
open TwoPersonRules
open EitherKeyRules (Bytes32 CodeHash context within bytesCell flagCell secretTape View viewOf Run)
open Noctium (EvalContext LedgerState)
open Noctium.Verification.NativeRelation (scalar bit)
open Noctium.EffectCall
open OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness (high low)

def nodes (s : State) : List Node :=
  [bytesCell s.A, bytesCell s.B, flagCell s.approvedA, flagCell s.approvedB]

def ledger (names : Names) (s : State) : LedgerState where
  cells := [(names.a, s.A.value), (names.b, s.B.value),
    (names.flagA, .bool s.approvedA), (names.flagB, .bool s.approvedB)]

variable {names : Names} {contract : Noctium.Contract} {approve : Noctium.Entrypoint}
  {x y z t span : Noctium.SourceSpan} {sa sb sc sd : Bool}

def Declared (names : Names) (contract : Noctium.Contract) (x y z t : Noctium.SourceSpan)
    (sa sb sc sd : Bool) : Prop :=
  contract.state = [⟨names.a, .cell (.bytes 32), sa, x⟩,
    ⟨names.b, .cell (.bytes 32), sb, y⟩, ⟨names.flagA, .cell .bool, sc, z⟩,
    ⟨names.flagB, .cell .bool, sd, t⟩]

theorem encoded (declared : Declared names contract x y z t sa sb sc sd)
    {before : LedgerState} {s : State} (stores : Stores names before s) :
    encodeState contract.state before = some (nodes s) := by
  obtain ⟨_, _, a, b, flagA, flagB⟩ := stores
  unfold Declared at declared
  rw [declared]
  have cellOf (code : Bytes32) : encodeValue (.bytes 32) code.value =
      some ⟨[scalar 32], [scalar (high code.bytes), scalar (low code.bytes)]⟩ :=
    ite_eq_left ⟨code.length, code.small⟩
  have flagOf (held : Bool) : encodeValue .bool (.bool held) = some ⟨[scalar 1], [bit held]⟩ := rfl
  unfold encodeState
  simp only [List.mapM_cons, List.mapM_nil, declShape, stored, a, b, flagA, flagB, encodeTree,
    cellOf, flagOf, Option.map_some, Option.bind_some, Option.bind_eq_bind, Option.pure_def]
  rfl

theorem tape_is (input : approve.circuit.inputs = [⟨names.code, .bytes 32, .private, span⟩])
    (code : Bytes32) : argumentTape .private approve.circuit.inputs
    (arguments names code) = secretTape code := by
  have small : ∀ byte ∈ code.bytes, byte ≤ 255 := fun byte inside =>
    Nat.le_of_lt_succ (code.small byte inside)
  have typed : code.value.as (.bytes 32) = some code.bytes := by
    simpa [Bytes32.value, Noctium.Value.as] using And.intro code.length small
  simp [input, argumentTape, arguments, typed, secretTape,
    OpenZeppelinPort.ConfidentialTokenNative.encode]

theorem one_owner {s : State} {digest : Bytes32} {who other : Owner} (apart : s.A ≠ s.B)
    (one : eligible s digest who) (two : eligible s digest other) : who = other := by
  cases who <;> cases other <;> first
    | rfl
    | exact absurd (one.1.symm.trans two.1) apart
    | exact absurd (two.1.symm.trans one.1) apart

/-- A circuit run with the same code hash agrees across settings when their curve and poseidon2 functions agree. -/
theorem runs_in_every_setting {bytes : Noctium.Verification.ArtifactBytes.Bytes} {H : CodeHash}
    {around : EvalContext} {hash : Noctium.Verification.NativeRelation.Hash} {xs : List Node}
    {run : Run} (curve : around.jubjub = (context H).jubjub)
    (poseidon : around.poseidon2 = (context H).poseidon2) :
    CellTrace.Runs bytes (within H around) hash xs run ↔
      CellTrace.Runs bytes (context H) hash xs run := by
  have row_ (w) (row : Noctium.Zkir.Constraint) :
      Noctium.Zkir.Constraint.Holds (within H around) hash w row ↔
        Noctium.Zkir.Constraint.Holds (context H) hash w row := by
    obtain ⟨⟩ := around
    cases curve
    cases poseidon
    cases row <;> rfl
  simp only [CellTrace.Runs, row_]

theorem rules_for_cells {bytes : Noctium.Verification.ArtifactBytes.Bytes}
    {publicView : List Node → List Node → View}
    (source : SourceRules names contract) (inside : approve ∈ contract.entrypoints)
    (declared : Declared names contract x y z t sa sb sc sd)
    (input : approve.circuit.inputs = [⟨names.code, .bytes 32, .private, span⟩])
    (plain : approve.circuit.outputs = []) (checked : check contract.state approve bytes = true)
    (layout : ∀ s, CellTrace.Layout bytes (nodes s) (publicView (nodes s)))
    (ledger_stores : ∀ s, Stores names (ledger names s) s) :
    Exact (TwoPersonRules.Runs bytes) := by
  have success := source.success approve inside
  have accepts := source.accepts approve inside
  intro H
  refine ⟨fun s who => publicView (nodes s) (nodes (mark s who)), ?_⟩
  intro hash s run apart
  have stores := ledger_stores s
  change CellTrace.Runs bytes (context H) hash (nodes s) run ↔ _
  rw [CellTrace.exact_call checked plain rfl (CellTrace.context_law H) rfl
    (encoded declared stores) (layout s)]
  constructor
  · rintro ⟨env, results, next, ys, ran, cells, rfl⟩
    obtain ⟨code, t, value, rfl, ⟨who, fits, rfl, rfl⟩, outputs, kept⟩ :=
      success H (context H) s _ _ _ _ stores apart ran
    cases Option.some.inj (cells.symm.trans (encoded declared kept))
    refine ⟨code, who, fits, ?_⟩
    rw [tape_is input]
    match results, outputs with
    | [(_, _)], outputs => cases outputs; rfl
  · rintro ⟨code, who, fits, rfl⟩
    obtain ⟨⟨results, next⟩, ran⟩ :=
      (accepts H (context H) s _ _ stores apart).mpr ⟨code, who, rfl, fits⟩
    obtain ⟨found, t, value, same, ⟨other, eligible_, rfl, rfl⟩, outputs, kept⟩ :=
      success H (context H) s _ _ _ _ stores apart ran
    have eq : code = found := Bytes32.ext (by
      simpa [arguments, Bytes32.value] using same)
    subst found
    cases one_owner apart fits eligible_
    refine ⟨_, results, next, _, ran, encoded declared kept, ?_⟩
    rw [tape_is input]
    match results, outputs with
    | [(_, _)], outputs => cases outputs; rfl

end TwoPersonCells
