import Noctium.Verification.ScalarCache

namespace Noctium.CacheArtifactReaders

open Backend Verification NativeRelation NativeRelationJson

private def checkHit (emit : StateM Zkir.LowerState String) (opcode : String)
    (inputs : List String) (operands : List Operand) (expected : Instruction) :
    Except String Unit := do
  let (first, state) := emit.run {}
  let (second, reused) := emit.run state
  unless first == "%v0" && second == first && validIdentifier second &&
      state.expressions == [((opcode, inputs, none), first)] &&
      reused.expressions == state.expressions && reused.instructions == state.instructions &&
      reused.next == 1 do throw s!"wrong cache hit for {opcode}"
  unless (← inputs.mapM fun text => decodeOperand (.str text)) == operands &&
      (← decodeOperand (.str second)) == .reference first do throw s!"wrong operands for {opcode}"
  unless (← reused.instructions.toList.mapM decodeInstruction) == [expected] do
    throw s!"wrong cached instruction for {opcode}"

def check : Except String Unit := do
  let a := "%input_a"
  let b := "%input_b"
  let x := Operand.reference a
  let y := Operand.reference b
  let flag := Operand.reference "%input_flag"
  let left : Expr .native := .ref "a"
  let right : Expr .native := .ref "b"
  checkHit (Zkir.binary "add" a b) "add" [a, b] [x, y] (.add x y "%v0")
  checkHit (Zkir.binary "mul" a b) "mul" [a, b] [x, y] (.mul x y "%v0")
  checkHit (Zkir.binary "test_eq" a b) "test_eq" [a, b] [x, y] (.testEq x y "%v0")
  checkHit (Zkir.unary "neg" a) "neg" [a] [x] (.neg x "%v0")
  checkHit (Zkir.unary "not" "%input_flag") "not" ["%input_flag"] [flag] (.not flag "%v0")
  checkHit (Zkir.lowerExpr (.select (.ref "flag") left right)) "cond_select"
    ["%input_flag", a, b] [flag, x, y] (.select flag x y "%v0")
  let fields := [Operand.immediate (scalar 257), x, y]
  checkHit (Zkir.lowerExpr (.poseidon2 257 left right)) "transient_hash"
    ["0x0101", a, b] fields (.hash fields "%v0")

end Noctium.CacheArtifactReaders
