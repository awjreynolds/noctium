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

noctium_uint_type Amount := UInt 8

noctium_circuit amounts where
  public a : Amount
  public b : Amount
end

noctium_circuit unusedAmounts where
  public a : Amount
  public b : Amount
  let same : Bool := eq(add(a, b), a)
end

noctium_witness_circuit readableAmounts where
  public a : Amount
  public b : Amount
  if eq(add(a, b), a) then
  end
end

noctium_contract NamedOverflow where
  cell total : UInt 8
  map seen : UInt 8 => UInt 8
  constructor(first : Amount, second : Amount) where
    initialize total := 0
    if eq(add(first, second), first) then { } else { }
  end
  entry empty uses amounts where
    if eq(add(a, b), a) then { } else { }
    write total := 1
  end
  entry withWrite uses amounts where
    if eq(add(a, b), a) then { write total := 1 } else { }
  end
  entry product uses amounts where
    if eq(mul(a, b), a) then { } else { }
    write total := 1
  end
  entry unusedLocal uses amounts where
    let same := eq(add(a, b), a)
    write total := 1
  end
  entry inactive uses amounts where
    if a < b then { if eq(add(a, b), a) then { } else { } } else { }
    write total := 1
  end
  entry core uses unusedAmounts where
    write total := 1
  end
  entry readable uses readableAmounts where
    write total := 1
  end
end

noctium_contract NamedOverflowWithInsert where
  cell total : UInt 8
  map seen : UInt 8 => UInt 8
  constructor(first : Amount, second : Amount) where
    initialize total := 0
    if eq(add(first, second), first) then { insert seen[1] := 1 } else { }
  end
  entry empty uses amounts where
    write total := 1
  end
end

/--
error: a constructor local requires a total expression
-/
#guard_msgs in
noctium_contract NamedOverflowInLocal where
  cell total : UInt 8
  constructor(first : Amount, second : Amount) where
    initialize total := 0
    let same := eq(add(first, second), first)
  end
  entry empty uses amounts where
    write total := 1
  end
end

private def deployed (contract : Contract) (first second : Nat) : Except String LedgerState :=
  (contract.constructor.getD {}).run Testing.context
    [("first", .uint 255 first), ("second", .uint 255 second)] contract.state

private def called (contract : Contract) (first second : Nat) (index := 0) : Except String (EvalEnv × LedgerState) := do
  let some target := contract.entrypoints[index]? | throw "missing entry"
  target.run Testing.context [("a", .uint 255 first), ("b", .uint 255 second)]
    {cells := [("total", .uint 255 0)], maps := [("seen", [])]}

private def refuses (wanted : String) : Except String α → _root_.Bool
  | .ok _ => _root_.Bool.false
  | .error reason => reason == wanted

private def underflows (result : Except String α) : _root_.Bool :=
  refuses "unsigned subtraction underflow" result

private def overflows (result : Except String α) : _root_.Bool :=
  refuses "scalar conversion exceeds unsigned bound" result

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

#guard (deployed NamedOverflow 3 1).isOk
#guard overflows (deployed NamedOverflow 255 1)
#guard (deployed NamedOverflowWithInsert 3 1).isOk
#guard overflows (deployed NamedOverflowWithInsert 255 1)
#guard (List.range 7).all fun index => (called NamedOverflow 3 1 index).isOk
#guard [0, 1, 3, 5, 6].all fun index => overflows (called NamedOverflow 255 1 index)
#guard overflows (called NamedOverflow 128 2 2)
#guard (called NamedOverflow 255 1 4).isOk
#guard overflows (called NamedOverflow 100 200 4)
