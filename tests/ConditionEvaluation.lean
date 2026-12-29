import Noctium.Frontend
import Noctium.Testing

open Noctium
open scoped Noctium

noctium_circuit conditionInputs where
  public a : UInt 8
  public b : UInt 8
end

noctium_contract ConditionEvaluation where
  cell total : UInt 8
  map seen : UInt 8 => UInt 8
  constructor(first : UInt 8, second : UInt 8) where
    initialize total := first
    if sub(first, second) < 5 then { } else { }
  end
  entry compare uses conditionInputs where
    if sub(a, b) < 5 then { } else { }
    write total := a
  end
end

noctium_contract ConditionWithAction where
  cell total : UInt 8
  map seen : UInt 8 => UInt 8
  constructor(first : UInt 8, second : UInt 8) where
    initialize total := first
    if sub(first, second) < 5 then { insert seen[first] := second } else { }
  end
  entry compare uses conditionInputs where
    write total := a
  end
end

noctium_contract NestedCondition where
  cell total : UInt 8
  constructor(first : UInt 8, second : UInt 8) where
    initialize total := first
    if first < 100 then { if sub(first, second) < 5 then { } else { } } else { }
  end
  entry compare uses conditionInputs where
    if a < 100 then { if sub(a, b) < 5 then { } else { } } else { }
    write total := a
  end
end

private def deployed (contract : Contract) (first second : Nat) : Except String LedgerState :=
  (contract.constructor.getD {}).run Testing.context
    [("first", .uint 255 first), ("second", .uint 255 second)] contract.state

private def called (contract : Contract) (first second : Nat) : Except String (EvalEnv × LedgerState) := do
  let some target := contract.entrypoints[0]? | throw "missing entry"
  target.run Testing.context [("a", .uint 255 first), ("b", .uint 255 second)]
    {cells := [("total", .uint 255 0)], maps := [("seen", [])]}

private def underflows : Except String α → _root_.Bool
  | .ok _ => _root_.Bool.false
  | .error reason => reason == "unsigned subtraction underflow"

#guard (called ConditionEvaluation 9 3).isOk
#guard (called ConditionEvaluation 4 3).isOk
#guard underflows (called ConditionEvaluation 3 4)
#guard (deployed ConditionEvaluation 9 3).isOk
#guard underflows (deployed ConditionEvaluation 3 4)
#guard (deployed ConditionWithAction 9 3).isOk
#guard underflows (deployed ConditionWithAction 3 4)
#guard (deployed NestedCondition 9 3).isOk
#guard underflows (deployed NestedCondition 3 4)
#guard (deployed NestedCondition 100 200).isOk
#guard (called NestedCondition 9 3).isOk
#guard underflows (called NestedCondition 3 4)
#guard (called NestedCondition 100 200).isOk
