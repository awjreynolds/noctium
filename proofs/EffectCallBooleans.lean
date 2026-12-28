import proofs.ConfidentialTokenNativeSteps

/-! Typed Boolean rows. The compiler lowers `boolAnd` to rows over wires of the ZKIR type Bool:
two Bool constants, a selection between them for each operand, `and`, and an `encode` that
returns the result to the field. Each of these rows has the same constraint as a field row when
a Bool wire is read as zero or one, so this decoder gives it that field row. The names of the
Bool wires are kept apart from the field wires, and neither can be used as the other. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation Verification.NativeRelationJson
open OpenZeppelinPort OpenZeppelinPort.ConfidentialTokenNative
open ConfidentialTokenMintRelation (Context defineWire fieldOperands)
open Lean (Json)

private def flagWire (flags : List String) (name : String) : Except String Operand := do
  ensure (flags.contains name) s!"'{name}' is not a Bool wire"
  return .reference name

private def flagPair (flags : List String) (raw : Json) : Except String (Operand × Operand) := do
  let #[left, right] ← arrayField raw "inputs" | throw "expected two Bool operands"
  return (← flagWire flags (← left.getStr?), ← flagWire flags (← right.getStr?))

/-- Whether a row reads or defines a Bool wire. -/
private def boolean (flags : List String) (raw : Json) : _root_.Bool :=
  let reads key := match stringField raw key with
    | .ok name => flags.contains name
    | .error _ => Bool.false
  match stringField raw "op" with
  | .ok "load_constant" | .ok "and" | .ok "or" | .ok "xor" | .ok "not" => Bool.true
  | .ok "cond_select" => reads "a" || reads "b"
  | .ok "encode" => reads "input"
  | _ => Bool.false

/-- The field row with the constraint of one Bool row, and the wires defined after it. -/
def decodeBoolean (ctx : Context) (flags : List String) (raw : Json) :
    Except String (Option (List Step × Context × List String)) := do
  unless boolean flags raw do return none
  let define := fun (step : String → List Step) => do
    let dst ← stringField raw "output"
    ensure (validIdentifier dst && !flags.contains dst && (ctx.lookup dst).isNone)
      s!"invalid or repeated wire '{dst}'"
    return some (step dst, ctx, dst :: flags)
  match ← stringField raw "op" with
  | "load_constant" =>
    exactFields raw ["op", "type", "encoding", "output"]
    ensure ((← stringField raw "type") == "Bool") "unsupported constant type"
    let #[value] ← arrayField raw "encoding" | throw "a Bool constant has one field"
    let value ← decodeImmediate (← value.getStr?)
    ensure (value ≤ 1) "a Bool constant is zero or one"
    define fun dst => [instr (.add (.immediate (scalar value)) (.immediate zero) dst)]
  | "cond_select" =>
    exactFields raw ["op", "bit", "a", "b", "output"]
    let bit ← decodeOperandField raw "bit"
    fieldOperands ctx [bit]
    let yes ← flagWire flags (← stringField raw "a")
    let no ← flagWire flags (← stringField raw "b")
    define fun dst => [instr (.select bit yes no dst)]
  | "not" =>
    let .not a dst ← decodeInstruction raw | throw "invalid negation"
    fieldOperands ctx [a]
    ensure (!flags.contains dst) s!"invalid or repeated wire '{dst}'"
    return some ([instr (.select a (.immediate zero) (.immediate one) dst)],
      ← defineWire ctx .field dst, flags)
  | "and" | "or" | "xor" =>
    exactFields raw ["op", "inputs", "output"]
    let (left, right) ← flagPair flags raw
    let op ← stringField raw "op"
    define fun dst =>
      if op == "and" then [instr (.mul left right dst)]
      else if op == "or" then [instr (.select left (.immediate one) right dst)]
      else
        let eq := "xor:" ++ dst
        [instr (.testEq left right eq),
          instr (.select (.reference eq) (.immediate zero) (.immediate one) dst)]
  | "encode" =>
    exactFields raw ["op", "input", "outputs"]
    let value ← flagWire flags (← stringField raw "input")
    let #[target] ← arrayField raw "outputs" | throw "an encoded Bool has one field"
    let dst ← target.getStr?
    ensure (!flags.contains dst) s!"invalid or repeated wire '{dst}'"
    return some ([instr (.add value (.immediate zero) dst)], ← defineWire ctx .field dst, flags)
  | op => throw s!"unsupported Bool row '{op}'"

end Noctium.EffectCall
