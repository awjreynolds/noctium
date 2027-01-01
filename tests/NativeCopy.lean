import Noctium.Backend.Zkir
import Noctium.Frontend
import Noctium.Semantics

open scoped Noctium

noctium_circuit copyInput where
  private amount : Native
  private payload : Bytes32
  public enabled : Bool
  public expected : Native
  let copied : Native := copyValue(amount)
  assert copied == expected, "copied does not match expected"
  assert copyValue(secp256k1Base(2)) == secp256k1Base(2), "check failed: copyValue(secp256k1Base(2)) == secp256k1Base(2)"
  output released : Native := disclose(copied)
end

noctium_contract NativeCopy where
  cell stored : Native
  entry store uses copyInput where
    if copyValue(enabled) then {
      write stored := released
    } else {}
    return copiedByte : UInt 8 := disclose(copyValue(byteAt(copyValue(payload), 31)))
    return copiedEnabled : Bool := copyValue(enabled)
  end
end

example (ctx : Noctium.EvalContext) (env : Noctium.EvalEnv) (value : Noctium.Expr ty) :
    (Noctium.Expr.copyValue value).eval ctx env = value.eval ctx env := by
  simp only [Noctium.Expr.eval]

#guard match (Noctium.Disclosure.circuit {
  name := "undisclosedCopy"
  inputs := [{name := "secret", ty := .native, visibility := .private}]
  outputs := [{name := "result", ty := .native, value := .copyValue (.ref "secret")}]
}) with
  | .error e => e.message == "undisclosed private parameter 'secret' at <typed-ir>:1:1 reaches public output 'result'; use disclose(...) for the released value"
  | .ok _ => _root_.Bool.false

noctium_circuit ImpossibleInput where
  public amount : UInt 8
end

noctium_contract CopiedZeroBound where
  cell stored : UInt 8
  entry store uses ImpossibleInput where
    assert amount < copyValue(cast(UInt 8, 0)), "amount is below zero"
    write stored := amount
  end
end

#guard CopiedZeroBound.entrypoints.any fun store =>
  match Noctium.Backend.Zkir.lowerEntrypoint CopiedZeroBound.state store with
  | .error refusal =>
    refusal.message.endsWith "asserted less_than has an impossible zero bound"
  | .ok _ => _root_.Bool.false
