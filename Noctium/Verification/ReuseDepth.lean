import Noctium.Verification.ReuseVisits

/-! Where a shipped program reuses a byte leaf or skips a packed zero. The sites
are every expression that a circuit or a ledger call lowers, at any depth. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ReuseSemantics ReuseLeaves ReusePacking ReuseHelpers ReuseFrame
  ReuseNarrow ReuseSplice ReuseSites ReuseShipped ReuseWhole ReuseCompiled
open ShippedRewrites (rewrittenRows)

open Noctium.Backend.Zkir.Internal (lowerBytes lowerFixedSlice lowerFixedByteAt lowerFixedConcat lowerFixedReverse
  lowerReversedBytes32ByteAt packBytes)

section Forms

variable {evaluate : Evaluator} {limit : Nat} {layout : String → Json} {final : LowerState}

/-- A byte read from leaves is a leaf, not a native `nth`. -/
theorem byteAt_visited (shipped : Shipped evaluate limit layout final) {length index : Nat}
    {value : Expr (.bytes length)} (plain : lookedThrough value = false)
    (visited : Visited layout final (.value (.bytesAt value index))) :
    ∃ env state, Here layout env state ∧
      let ready := (lowerBytes value).run state
      ready.1.packed = false →
        Interchange evaluate (rewrittenRows final.instructions) ready.2 final
          (lowerFixedByteAt length index ready.1) (nativeByteAt length index ready.1) := by
  obtain ⟨env, state, caps, here, valid, grows⟩ := visited
  exact ⟨env, state, here, byteAt_site shipped ⟨here, ⟨caps, valid⟩, grows⟩ plain⟩

/-- A byte of a reversed Bytes32 is the mirrored leaf. -/
theorem reversedByte_visited (shipped : Shipped evaluate limit layout final) {index : Nat}
    {value : Expr (.bytes 32)}
    (visited : Visited layout final (.value (.bytesAt (.reverseBytes32 value) index))) :
    ∃ env state, Here layout env state ∧
      let ready := (lowerBytes value).run state
      ready.1.packed = false →
        Interchange evaluate (rewrittenRows final.instructions) ready.2 final
          (lowerReversedBytes32ByteAt index ready.1)
          (lowerFixedReverse 32 ready.1 >>= lowerFixedByteAt 32 index) := by
  obtain ⟨env, state, caps, here, valid, grows⟩ := visited
  refine ⟨env, state, here, fun open_ => reversedByte_shipped shipped here valid ?_ open_⟩
  simp only [Part.lower, lowerExpr] at grows
  exact grows

/-- A byte of a widened byte is the byte itself or a literal zero. -/
theorem widenedByte_visited (shipped : Shipped evaluate limit layout final) {maximum index : Nat}
    {value : Expr (.uint maximum)} (narrow : maximum ≤ 255)
    (visited : Visited layout final (.value (.bytesAt (.toBytes32 (.cast .native value)) index))) :
    ∃ env state, Here layout env state ∧
      let ready := (lowerExpr value).run state
      Interchange evaluate (rewrittenRows final.instructions) ready.2 final
        (lowerFixedByteAt 32 index (widenedLeaves ready.1))
        (nativeByteAt 32 index (widenedLeaves ready.1)) := by
  obtain ⟨env, state, caps, here, valid, grows⟩ := visited
  have same : (lowerBytes (.toBytes32 (.cast .native value))).run state =
      (widenedLeaves ((lowerExpr value).run state).1, ((lowerExpr value).run state).2) := by
    simp [lowerBytes, lowerExpr, Native.isWidenedByte, narrow, widenedLeaves]
    rfl
  have whole := byteAt_shipped shipped here valid
  simp only [same] at whole
  refine ⟨env, state, here, whole ?_ rfl⟩
  simp [Part.lower, lowerExpr, Native.isWidenedByte, narrow] at grows
  exact grows

/-- A byte widened to Bytes32 is one leaf and 31 literal zeros. -/
theorem widened_visited (shipped : Shipped evaluate limit layout final) {maximum : Nat}
    {value : Expr (.uint maximum)} (narrow : maximum ≤ 255)
    (visited : Visited layout final (.bytes (.toBytes32 (.cast .native value)))) :
    ∃ env state, Here layout env state ∧
      let ready := (lowerExpr value).run state
      Interchange evaluate (rewrittenRows final.instructions) ready.2 final
        (pure (widenedLeaves ready.1) : StateM LowerState ByteOperands)
        (everyByte 32 (nativeToBytes32 ready.1)) := by
  obtain ⟨env, state, caps, here, valid, grows⟩ := visited
  have inner : value.validate caps env = .ok () := by
    simp only [Part.validate, Expr.validate, seq_ok, ite_ok, throw_ok] at valid
    grind
  refine ⟨env, state, here, widened_shipped shipped here narrow inner ?_⟩
  simp [Part.lower, lowerBytes, lowerExpr, Native.isWidenedByte, narrow] at grows
  exact grows

/-- A slice of leaves is a run of those leaves. -/
theorem slice_visited (shipped : Shipped evaluate limit layout final) {length start stop : Nat}
    {value : Expr (.bytes length)} (some_ : start < stop)
    (visited : Visited layout final (.bytes (.sliceBytes value start stop))) :
    ∃ env state, Here layout env state ∧
      let ready := (lowerBytes value).run state
      ready.1.packed = false →
        Interchange evaluate (rewrittenRows final.instructions) ready.2 final
          (lowerFixedSlice length start stop ready.1)
          (everyByte (stop - start) (nativeSlice length start stop ready.1)) := by
  obtain ⟨env, state, caps, here, valid, grows⟩ := visited
  refine ⟨env, state, here, slice_shipped shipped here valid some_ ?_⟩
  simp only [Part.lower, lowerBytes] at grows
  exact grows

/-- Joined leaves are listed in order. -/
theorem concat_visited (shipped : Shipped evaluate limit layout final) {first second : Nat}
    {left : Expr (.bytes first)} {right : Expr (.bytes second)} (some_ : 0 < first)
    (more : 0 < second) (visited : Visited layout final (.bytes (.concatBytes left right))) :
    ∃ env state, Here layout env state ∧
      let one := (lowerBytes left).run state
      let two := (lowerBytes right).run one.2
      one.1.packed = false → two.1.packed = false →
        Interchange evaluate (rewrittenRows final.instructions) two.2 final
          (lowerFixedConcat first second one.1 two.1)
          (everyByte (first + second) (nativeConcat first second one.1 two.1)) := by
  obtain ⟨env, state, caps, here, valid, grows⟩ := visited
  refine ⟨env, state, here, concat_shipped shipped here valid some_ more ?_⟩
  simp only [Part.lower, lowerBytes] at grows
  exact grows

/-- One 31-byte field of leaves is packed without its literal zeros. -/
theorem field_visited (shipped : Shipped evaluate limit layout final) {length index : Nat}
    {value : Expr (.bytes length)}
    (visited : Visited layout final (.value (.bytesField value index))) :
    ∃ env state, Here layout env state ∧
      let ready := (lowerBytes value).run state
      ready.1.packed = false →
        Interchange evaluate (rewrittenRows final.instructions) ready.2 final
          (packBytes (fieldLeaves length index ready.1.values))
          (packEvery (fieldLeaves length index ready.1.values)) := by
  obtain ⟨env, state, caps, here, valid, grows⟩ := visited
  exact ⟨env, state, here, field_site shipped ⟨here, ⟨caps, valid⟩, grows⟩⟩

end Forms

section Programs

/-- Every source expression that a circuit lowers after its inputs. An empty
byte string that is returned is lowered once more and has no fields. -/
def circuitParts (circuit : Circuit) : List Part :=
  (circuit.constraints.map fun value => .value value) ++ circuit.outputs.flatMap returnParts

/-- An accepted ordinary build of a circuit lowers each of those expressions,
and each expression inside one, on the way to the rows it ships. -/
theorem circuit_visits {evaluate : Evaluator} {limit : Nat} (rules : Rules evaluate limit)
    {circuit : Circuit} {program : Json}
    (accepted : lowerCircuit circuit ShippedRewrites.defaultRewrites = .ok program) :
    let pruned := Passes.pruneCircuit circuit
    let final := ((lowerBody pruned).run {}).2
    Native.arrayField program "instructions" = .ok (rewrittenRows final.instructions) ∧
      Shipped evaluate limit fabLayout final ∧
      ∀ whole ∈ circuitParts pruned, ∀ part, Inside part whole →
        Visited fabLayout final part := by
  intro pruned final
  obtain ⟨rows, shipped, conditions, returned⟩ := circuit_ready rules accepted
  refine ⟨rows, shipped, fun whole member part inside =>
    Visited.inside fabLayouts shipped.clean inside ?_⟩
  rcases List.mem_append.mp member with condition | field
  · obtain ⟨value, held, rfl⟩ := List.mem_map.mp condition
    obtain ⟨state, here, ⟨caps, valid⟩, grows⟩ := conditions value held
    exact ⟨_, state, caps, here, valid, grows⟩
  · obtain ⟨output, among, field⟩ := List.mem_flatMap.mp field
    obtain ⟨value, held, rfl⟩ := List.mem_map.mp field
    obtain ⟨state, here, ⟨caps, valid⟩, grows⟩ := returned output among value held
    exact ⟨_, state, caps, here, valid, grows⟩

/-- The same for a ledger call: its conditions, named values, ledger reads and
their guards, ledger operations and their guards, and returned values. -/
theorem entrypoint_visits_inside {evaluate : Evaluator} {limit : Nat}
    (rules : Rules evaluate limit) {state : List StateDecl} {entry : Entrypoint} {program : Json}
    (accepted : lowerEntrypoint state entry ShippedRewrites.defaultRewrites = .ok program) :
    let pruned := Passes.pruneEntrypoint entry
    ∃ plan, Impact.lowerLedger state pruned = .ok plan ∧
      let final := ((lowerEntrypointBody pruned plan).run {}).2
      Native.arrayField program "instructions" = .ok (rewrittenRows final.instructions) ∧
        Shipped evaluate limit fabLayout final ∧
        (wellScoped .crypto pruned plan = true →
          ∀ whole ∈ callParts pruned plan, ∀ part, Inside part whole →
            Visited fabLayout final part) := by
  intro pruned
  obtain ⟨plan, planned, rows, shipped, _⟩ := entrypoint_ready rules accepted
  exact ⟨plan, planned, rows, shipped, fun inScope whole member part inside =>
    Visited.inside fabLayouts shipped.clean inside
      (entrypoint_visits planned inScope whole member)⟩

end Programs

end Noctium.Verification.ReuseTwin
