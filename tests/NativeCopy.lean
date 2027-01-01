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

noctium_circuit FlaggedInput where
  public amount : UInt 8
  public flag : Bool
end

noctium_contract CopiedZeroBound where
  cell stored : UInt 8
  entry copied uses ImpossibleInput where
    assert amount < copyValue(cast(UInt 8, 0)), "amount is below zero"
    write stored := amount
  end
  entry copiedFirst uses FlaggedInput where
    assert amount < select(flag, copyValue(cast(UInt 8, 0)), cast(UInt 8, 0)), "amount is below zero"
    write stored := amount
  end
  entry copiedLast uses FlaggedInput where
    assert amount < select(flag, cast(UInt 8, 0), copyValue(cast(UInt 8, 0))), "amount is below zero"
    write stored := amount
  end
  entry copiedOutside uses FlaggedInput where
    assert amount < copyValue(select(flag, copyValue(cast(UInt 8, 0)), cast(UInt 8, 0))), "amount is below zero"
    write stored := amount
  end
end

noctium_contract SelectedBound where
  cell stored : UInt 8
  entry store uses FlaggedInput where
    assert amount < select(flag, copyValue(cast(UInt 8, 0)), cast(UInt 8, 5)), "amount is too large"
    write stored := amount
  end
end

noctium_witness_circuit ZeroInput where
  public amount : UIntRange 1
  public flag : Bool
end

noctium_contract ZeroInputBound where
  cell stored : UIntRange 1
  entry same uses ZeroInput where
    assert amount < amount, "amount is below itself"
    write stored := amount
  end
  entry selected uses ZeroInput where
    assert amount < select(flag, amount, cast(UIntRange 1, 0)), "amount is below zero"
    write stored := amount
  end
end

private def compiles (contract : Noctium.Contract) (entrypoint : Noctium.Entrypoint) :
    Except String Unit :=
  match Noctium.Backend.Zkir.lowerEntrypoint contract.state entrypoint with
  | .error refusal => .error refusal.message
  | .ok _ => .ok ()

#guard CopiedZeroBound.entrypoints.length == 4

#guard CopiedZeroBound.entrypoints.all fun store =>
  match compiles CopiedZeroBound store with
  | .error message => message.endsWith "asserted less_than has an impossible zero bound"
  | .ok _ => _root_.Bool.false

#guard SelectedBound.entrypoints.length == 1

#guard SelectedBound.entrypoints.all fun store => (compiles SelectedBound store).isOk

#guard ZeroInputBound.entrypoints.length == 2

#guard ZeroInputBound.entrypoints.all fun store => (compiles ZeroInputBound store).isOk
