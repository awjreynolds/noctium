import examples.openzeppelin.ShieldedRoleGate
import Noctium.Verification.ReuseDepth
import Noctium.Verification.ReuseEvaluator
import Noctium.Verification.ReuseJoins

/-! Joins with a packed side in shipped programs that this repository compiles. -/
namespace ReuseJoinsTests

-- Opening the namespace itself would activate the source DSL's keywords.
open Noctium (Ty Expr Circuit StateDecl Entrypoint Value Passes.pruneCircuit
  Passes.pruneEntrypoint)
open Lean Noctium.Backend Noctium.Verification Zkir
open ReuseSemantics ReuseLeaves ReuseBounds ReuseChunks ReuseNarrow ReuseSplice ReuseSites
  ReuseShipped ReuseTwin ReuseEvaluator
open ReuseCompiled (fabLayout)
open ShippedRewrites (defaultRewrites rewrittenRows)

open Noctium.Backend.Zkir.Internal (lowerBytes lowerFixedConcat byteChunks)

/-- One private field of 31 bytes, one name for each byte. -/
private def front : Expr (.bytes 31) := .ref "front"

/-- The 32 bytes of a field element. The compiler holds them in packed chunks. -/
private def back : Expr (.bytes 32) := .toBytes32 (.ref "number" : Expr .native)

private def joined : Expr (.bytes 63) := .concatBytes front back

private def circuit : Circuit := {
  name := "join", inputs := [{name := "front", ty := .bytes 31, visibility := .private},
    {name := "number", ty := .native, visibility := .private}]
  constraints := []
  outputs := [{name := "joined", ty := .bytes 63, value := .disclose {} joined}]}

private abbrev final : LowerState :=
  ((lowerBody (Passes.pruneCircuit circuit)).run {}).2

private def shippedRows : Option (Array Json) := do
  let program ← (lowerCircuit circuit defaultRewrites).toOption
  (Native.arrayField program "instructions").toOption

-- An ordinary build accepts the circuit, and it converts no foreign value.
#guard shippedRows.isSome
#guard decide (NoForeignBytes final)

private theorem plain : NoForeignBytes final := by decide +kernel

private theorem back_packed (state : LowerState) :
    ((lowerBytes back).run state).1.packed = true := by
  simp [back, lowerBytes, Native.isWidenedByte]
  rfl

/-- The returned value ships as if a native `concat` had joined its two sides.
The executable evaluator meets every rule, so acceptance is the one premise. -/
example {program : Json} (accepted : lowerCircuit circuit defaultRewrites = .ok program) :
    ∃ shipped env state, Native.arrayField program "instructions" = .ok shipped ∧
      Here fabLayout env state ∧
      let one := (lowerBytes front).run state
      let two := (lowerBytes back).run one.2
      Interchange nativeRows shipped two.2 final
        (lowerFixedConcat 31 32 one.1 two.1 >>= byteChunks 63)
        (nativeConcat 31 32 one.1 two.1 >>= byteChunks 63) := by
  obtain ⟨rows, shipped, visits⟩ := circuit_visits nativeRows_rules accepted
  have inside : Inside (.bytes joined) (.value (.bytesField (.disclose {} joined) 0)) := by
    refine .under (middle := .bytes (.disclose {} joined)) (.under (.whole _) ?_) ?_ <;>
      simp [Part.parts, bytesParts, valueParts]
  have visited := visits _ (by
    simp [circuitParts, circuit, Passes.pruneCircuit, returnParts, Expr.nativeCallFields]) _ inside
  obtain ⟨env, state, here, same⟩ :=
    join_visited shipped nativeRows_lengths plain (by decide) (by decide) visited
  exact ⟨_, env, state, rows, here, same (by simp [back_packed])⟩

/-- Rows of one operation in the ordinary build. -/
private def count (op : String) : Option Nat :=
  return ((← shippedRows).toList.filterMap opcode).countP (· == op)

-- No row builds or joins a byte string. The one conversion splits the field element.
#guard ["concat", "bytes_from_natives", "slice", "to_bytes"].map count ==
  [some 0, some 0, some 0, some 1]

private def number : Nat := 2 ^ 250 + 7 * 2 ^ 100 + 41

/-- The chunks the ordinary build returns for the front bytes 1 to 31. -/
private def returned : Option (List Value) := do
  let rows := (← shippedRows).toList
  let start : Machine := {privateStream := List.range' 1 31 ++ [number]}
  let machine ← (start.run rows).toOption
  let texts ← rows.findSome? fun raw =>
    if opcode raw == some "output" then (raw.getObjValAs? (List String) "vals").toOption else none
  texts.mapM (readText machine.values)

private def bytes : List Nat :=
  List.range' 1 31 ++ (List.range 32).map fun index => number / 256 ^ index % 256

-- They are the chunks of the 63 joined bytes. An `output` row lists the last chunk first.
#guard returned == some (chunkValues bytes).reverse

private abbrev foreignTy : Ty := .foreign (.scalar .secp256k1)

private def foreignBytes : Expr (.bytes 32) := .foreignToBytes (.ref "secret" : Expr foreignTy)

/-- The bytes of a foreign scalar. Nothing bounds the length its row returns, so
the theorems leave this program out. -/
private def foreignCircuit : Circuit := {
  name := "foreign", inputs := [{name := "secret", ty := foreignTy, visibility := .private}]
  constraints := []
  outputs := [{name := "bytes", ty := .bytes 32, value := .disclose {} foreignBytes}]}

#guard (lowerCircuit foreignCircuit defaultRewrites).isOk
#guard !decide (NoForeignBytes ((lowerBody (Passes.pruneCircuit foreignCircuit)).run {}).2)

/-! A ledger call of this repository that hashes six fixed bytes joined to an encoded leaf. -/

private abbrev state : List StateDecl := OpenZeppelinPort.ShieldedRoleGate.ShieldedRoleGate.state

private def action : Option Entrypoint :=
  OpenZeppelinPort.ShieldedRoleGate.ShieldedRoleGate.entrypoints.head?

/-- Lengths of the two sides of every join inside some expressions. -/
private partial def joins (parts : List Part) : List (Nat × Nat) :=
  parts.flatMap fun part => (match part with
    | .bytes (@Expr.concatBytes left right _ _) => [(left, right)]
    | _ => []) ++ joins part.parts

private def inspect : Option (List (Nat × Nat) × _root_.Bool × _root_.Bool) := do
  let entry ← action
  let _ ← (lowerEntrypoint state entry defaultRewrites).toOption
  let entry := Passes.pruneEntrypoint entry
  let plan ← (Impact.lowerLedger state entry).toOption
  let final := ((lowerEntrypointBody entry plan).run {}).2
  return ((joins (callParts entry plan)).eraseDups, wellScoped .crypto entry plan,
    decide (NoForeignBytes final))

-- The call holds a join of 6 and 32 bytes, and it meets both decidable premises.
#guard inspect.any fun (sides, inScope, plain) => sides.contains (6, 32) && inScope && plain

/-- What the theorem says about such a call. The evaluator is any that meets the
rules, with 32 bytes from a persistent hash. `nativeRows` gives no hash result,
so on this call it would accept nothing. -/
example {evaluate : Evaluator} {limit : Nat} (rules : Rules evaluate limit)
    (lengths : Lengths evaluate) {entry : Entrypoint} {program : Json} {whole : Part}
    {left : Expr (.bytes 6)} {right : Expr (.bytes 32)}
    (accepted : lowerEntrypoint state entry defaultRewrites = .ok program) :
    ∃ plan, Impact.lowerLedger state (Passes.pruneEntrypoint entry) = .ok plan ∧
      let final := ((lowerEntrypointBody (Passes.pruneEntrypoint entry) plan).run {}).2
      (wellScoped .crypto (Passes.pruneEntrypoint entry) plan = true → NoForeignBytes final →
        whole ∈ callParts (Passes.pruneEntrypoint entry) plan →
        Inside (.bytes (.concatBytes left right)) whole →
        ∃ env state, Here fabLayout env state ∧
          let one := (lowerBytes left).run state
          let two := (lowerBytes right).run one.2
          (one.1.packed || two.1.packed) = true →
            Interchange evaluate (rewrittenRows final.instructions) two.2 final
              (lowerFixedConcat 6 32 one.1 two.1 >>= byteChunks 38)
              (nativeConcat 6 32 one.1 two.1 >>= byteChunks 38)) := by
  obtain ⟨plan, planned, _, shipped, visits⟩ := entrypoint_visits_inside rules accepted
  exact ⟨plan, planned, fun inScope plain member inside =>
    join_visited shipped lengths plain (by decide) (by decide) (visits inScope _ member _ inside)⟩

/-- info: 'Noctium.Verification.ReuseTwin.operand_visited'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms operand_visited

/-- info: 'Noctium.Verification.ReuseTwin.join_visited'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms join_visited

/-- info: 'Noctium.Verification.ReuseEvaluator.nativeRows_lengths'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nativeRows_lengths

end ReuseJoinsTests
