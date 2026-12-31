import proofs.EffectCallDecides
import examples.Owned.Contract
import tests.EffectCallOrder

namespace Noctium.OwnedReplay

open Lean Verification NativeRelation EffectCall OpenZeppelinPort.ConfidentialTokenNative

def transfer := Mine.entrypoints[1]'(by decide)
def mint := Mine.entrypoints[0]'(by decide)

variable {bytes : ArtifactBytes.Bytes} {ctx : EvalContext} {state : LedgerState}
  {xs : List Node} {out : Outcome}

theorem transfer_iff_source (checked : check Mine.state transfer bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState Mine.state state = some xs) :
    Accepted bytes ctx hash xs state.events out ↔ Called Mine.state transfer ctx state out :=
  iff_source checked modulus law hash encoded

theorem mint_iff_source (checked : check Mine.state mint bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState Mine.state state = some xs) :
    Accepted bytes ctx hash xs state.events out ↔ Called Mine.state mint ctx state out :=
  iff_source checked modulus law hash encoded

#print axioms transfer_iff_source
#print axioms mint_iff_source
#print axioms locate_sound
#print axioms calm_eval
#print axioms accepted_unshared

run_cmd do
  for root in [``transfer_iff_source, ``mint_iff_source, ``locate_sound, ``calm_eval, ``accepted_unshared] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

private def replace (row : Json) (key : String) (value : Json) : Except String Json := do
  return .obj ((← row.getObj?).insert key value)

private def faults (bytes : ArtifactBytes.Bytes) : Except String Unit := do
  let json ← ArtifactBytes.parse bytes
  let rows ← Backend.Native.arrayField json "instructions"
  let find := fun (op : String) (key : String) (value : Json) => do
    let some i := rows.findIdx? fun r =>
      (r.getObjValAs? String "op").toOption == some op && (r.getObjVal? key).toOption == some value
      | throw s!"missing {op} with {key} = {value}"
    pure i
  let i ← find "less_than" "a" "%input_held"
  let cmp := rows[i]!
  let a ← cmp.getObjVal? "a"
  let b ← cmp.getObjVal? "b"
  let width ← cmp.getObjValAs? Nat "bits"
  let k ← find "constrain_bits" "val" a
  let j ← find "test_eq" "a" (← cmp.getObjVal? "output")
  let eq := rows[j]!
  let h ← find "assert" "cond" (← eq.getObjVal? "output")
  unless b == .str "%input_amount" && width == 32 && (← eq.getObjVal? "b") == .str "0x00" do
    throw "unexpected transfer comparison"
  let some parts := compileParts (← circuitRows bytes) Mine.state transfer | throw "missing parts"
  let some (Effect.require condition) := transfer.effects[3]? | throw "missing balance assertion"
  let binds := (parts.slices.take 3).reverse.flatMap Slice.binds ++ parts.inputs.binds
  let verify := fun (name : String) (changed : Array Json) (dropped : _root_.Bool) => do
    let copy := (← replace json "instructions" (.arr changed)).compress.toUTF8.data.toList
    let steps ← circuitRows copy
    if check Mine.state transfer copy then throw s!"accepted {name}"
    unless (locate (steps.take h) fuel binds condition).isSome == dropped &&
        (compileEffect steps Mine.state binds (.require condition)).isNone do
      throw s!"unexpected refusal for {name}"
  verify "short width" (rows.set! i (← replace cmp "bits" (toJson (width - 1)))) Bool.false
  verify "swapped operands" (rows.set! i (← replace (← replace cmp "a" b) "b" a)) Bool.false
  verify "inverted result" (rows.set! j (← replace eq "b" "0x01")) Bool.false
  verify "missing range" (rows.eraseIdx! k) Bool.false
  verify "other range" (rows.set! k (← replace rows[k]! "val" b)) Bool.false
  verify "missing assertion" (rows.eraseIdx! h) Bool.true

private def reversedGuard (dir : System.FilePath) : IO Unit := do
  let some call := EffectCallOrder.entrypoints.find? (·.name == "repeated")
    | throw (IO.userError "missing repeated")
  let decls := EffectCallOrder.state
  let bytes := (← IO.FS.readBinFile (dir / "EffectCallOrder.repeated.zkir")).data.toList
  unless check decls call bytes do throw (IO.userError "repeated comparison refused")
  IO.ofExcept do
    let json ← ArtifactBytes.parse bytes
    let rows ← Backend.Native.arrayField json "instructions"
    let find := fun (op : String) (key : String) (value : Json) => do
      let some i := rows.findIdx? fun r =>
        (r.getObjValAs? String "op").toOption == some op && (r.getObjVal? key).toOption == some value
        | throw s!"missing {op} with {key} = {value}"
      pure i
    let some other := rows.findIdx? (fun r =>
      (r.getObjValAs? String "op").toOption == some "impact" &&
      ((r.getObjValAs? String "guard").toOption.getD "").startsWith "%v")
      | throw "missing repeated comparison guard"
    let guardRow ← find "test_eq" "output" (← rows[other]!.getObjVal? "guard")
    let i ← find "less_than" "output" (← rows[guardRow]!.getObjVal? "a")
    let compared := rows[i]!
    let reversed ← replace (← replace compared "a" (← compared.getObjVal? "b")) "b"
      (← compared.getObjVal? "a")
    let copy := (← replace json "instructions" (.arr (rows.set! i reversed))).compress.toUTF8.data.toList
    let steps ← circuitRows copy
    let some p := compileParts steps decls call | throw "unrelated source refusal"
    if tied steps p.items (steps.filterMap impactRow) || check decls call copy then
      throw "shared an Impact guard with reversed comparison operands"
  IO.println "PASS reversed Impact guard"

deriving instance BEq for Node

private def guarded (bytes : ArtifactBytes.Bytes) : IO Unit := do
  let call := EffectCallOrder.entrypoints[0]'(by decide)
  let decls := EffectCallOrder.state
  unless check decls call bytes do throw (IO.userError "guarded comparison refused")
  let json ← IO.ofExcept (ArtifactBytes.parse bytes)
  let rows ← IO.ofExcept (Backend.Native.arrayField json "instructions")
  for (op, other) in [("or", "xor"), ("xor", "or"), ("not", "neg")] do
    let some i := rows.findIdx? (fun r => (r.getObjValAs? String "op").toOption == some op)
      | throw (IO.userError s!"missing {op}")
    let changed ← IO.ofExcept (replace rows[i]! "op" (.str other))
    let altered ← IO.ofExcept (replace json "instructions" (.arr (rows.set! i changed)))
    let copy := altered.compress.toUTF8.data.toList
    unless (circuitRows copy).isOk && !check decls call copy do
      throw (IO.userError s!"wrong refusal for {op} changed to {other}")
  let context : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  for enabled in [Bool.false, Bool.true] do
    for overrideFlag in [Bool.false, Bool.true] do
      for flip in [Bool.false, Bool.true] do
        for right in [0, 1, 2] do
          let env : EvalEnv := [("enabled", .bool enabled), ("left", .uint 65535 1),
            ("right", .uint 65535 right), ("overrideFlag", .bool overrideFlag), ("flip", .bool flip)]
          let result := outcome decls call context (initial decls) env
          let lt := decide (1 < right)
          unless offers call.circuit.inputs env &&
              result.isSome == (!enabled || lt || (overrideFlag != flip)) do
            throw (IO.userError s!"wrong guarded outcome {enabled} {right} {overrideFlag} {flip}")
          if let some accepted := result then
            let expected : LedgerState := {cells := [("result", .bool (enabled && !flip))]}
            unless encodeState decls expected == some accepted.state do
              throw (IO.userError "wrong guarded write")
  IO.println "PASS guarded order, OR, XOR and NOT across 24 inputs and three opcode faults"

private def checkBindings (dir : System.FilePath) : IO Unit := do
  let mut refused := []
  for name in ["boundLeft", "boundRight"] do
    let some call := EffectCallOrder.entrypoints.find? (·.name == name)
      | throw (IO.userError s!"missing {name}")
    let bytes := (← IO.FS.readBinFile (dir / s!"EffectCallOrder.{name}.zkir")).data.toList
    let rows ← IO.ofExcept (Backend.Native.arrayField (← IO.ofExcept (ArtifactBytes.parse bytes)) "instructions")
    let ops := rows.toList.filterMap fun r => (r.getObjValAs? String "op").toOption
    unless ops.contains "xor" && !ops.contains "not" && (circuitRows bytes).isOk do
      throw (IO.userError s!"{name} did not emit typed XOR")
    unless check EffectCallOrder.state call bytes do refused := name :: refused
  unless refused.isEmpty do throw (IO.userError s!"typed XOR refused {refused}")
  IO.println "PASS let-bound true on each side of XOR"

private def checkOrder : IO Unit := do
  let a := Operand.immediate zero
  let b := Operand.immediate one
  let rows : List Zkir.Constraint := [.lessThan a b 1 "%t1", .lessThan a b 1 "%t2",
    .testEq (.reference "%t2") a "%g2", .select (.reference "%g2") b a "%v",
    .testEq (.reference "%t1") a "%g1"]
  unless ordered [] rows && ordered [] (shareGuards rows) do
    throw (IO.userError "guard sharing introduced a forward reference")
  IO.println "PASS earlier select keeps its available guard"

def run (dir : System.FilePath) : IO Unit := do
  for call in [transfer, mint] do
    let bytes := (← IO.FS.readBinFile (dir / s!"Mine.{call.name}.zkir")).data.toList
    let start ← IO.monoNanosNow
    unless check Mine.state call bytes do throw (IO.userError s!"{call.name} refused")
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"PASS Owned.{call.name} {bytes.length} bytes in {elapsed} ns"
    if call.name == "transfer" then
      IO.ofExcept (faults bytes)
      IO.println "PASS short width, swapped operands, inverted result, missing and wrong range, dropped assertion"
  guarded (← IO.FS.readBinFile (dir / "EffectCallOrder.compare.zkir")).data.toList
  reversedGuard dir
  checkBindings dir
  checkOrder

end Noctium.OwnedReplay

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected an artifact directory")
  Noctium.OwnedReplay.run dir
