import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit setupView where
end

noctium_contract ConstructorLoops where
  counter total
  map slots : Native => Native
  set members : UInt 16
  cell saved : UInt 16
  constructor(amount : UInt 16, enabled : Bool) where
    initialize saved := amount
    read saved as delta
    increment total by 2
    decrement total by 1
    read total as current
    assert eq(current, 1), "counter order"
    reset total
    insert members[delta]
    member members[delta] as found
    assert found, "missing member"
    remove members[delta]
    member members[delta] as gone
    assert eq(gone, false), "member survived removal"
    insert members[delta]
    reset members
    member members[delta] as retained
    assert eq(retained, false), "member survived reset"
    insert slots[7] := 4
    read slots[7] as stored
    assert eq(stored, 4), "wrong map value"
    remove slots[7]
    for i in 1 ..< 4 do
      let squared := mul(i, i)
      insert slots[i] := squared
      if enabled then { bump(delta) } else { increment total by 1 }
    end
    bump(delta)
  end
  noctium_function bump(n : UInt 16) : Unit where
    increment total by n
  end
  entry inspect uses setupView where
    read total as count
    read slots[3] as last
    size slots as n
    return number : UInt 64 := count
    return square : Native := last
    return entries : UInt 64 := n
  end
end

#guard (ConstructorLoops.validate Capabilities.source).isOk
#guard (ConstructorLoops.constructor.map (·.actions.length)) == some 30

/-- ledger iteration budget exceeded -/
#guard_msgs (substring := true) in
noctium_contract TooManySteps where
  counter total
  constructor() where
    for i in 0 ..< 16385 do increment total by 1 end
  end
  entry inspect uses setupView where read total as count end
end

/-- unsupported constructor operation -/
#guard_msgs (substring := true) in
noctium_contract HiddenCheckpoint where
  counter total
  constructor() where
    for i in 0 ..< 0 do checkpoint end
  end
  entry inspect uses setupView where read total as count end
end

/--
@ +5:15...44
error: use ite(condition, yes, no) here instead of if condition then yes else no
-/
#guard_msgs (positions := true) in
noctium_contract WordConditional where
  counter total
  constructor() where
    for i in 0 ..< 1 do
      let x := if true then sub(2, 1) else 0
      increment total by 1
    end
  end
  entry inspect uses setupView where read total as count end
end

/-- unknown Noctium value 'i' -/
#guard_msgs (substring := true) in
noctium_contract EscapedIteration where
  cell saved : Native
  constructor() where
    for i in 1 ..< 2 do end
    initialize saved := i
  end
  entry inspect uses setupView where read saved as n end
end

#guard match ConstructorLoops.constructor with
  | some ctor => (ctor.actions.filter fun action => match action with
      | .counterIncrement step => step.guard.isSome
      | _ => Bool.false).length == 6
  | none => Bool.false

set_option hygiene false in
local macro "setup " name:ident " where " steps:nlconstructorinit* " done" : command => `(
  noctium_contract $name where
    cell total : UInt 16
    cell limit : UInt 16
    map seen : UInt 16 => Bool
    counter notes
    constructor(amount : UInt 16) where
      $steps*
    end
    noctium_function note(n : UInt 16) : Unit where
      read total as current
      increment notes by current
    end
    entry inspect uses setupView where read total as value end
  end)

/-- a step above reads 'total', but `initialize total` runs before every step -/
#guard_msgs (substring := true) in
setup ReadBeforeInitialize where
  read total as first
  insert seen[first] := true
  initialize total := amount done

/-- a step above reads 'total', but `initialize total` runs before every step -/
#guard_msgs (substring := true) in
setup BranchReadBeforeInitialize where
  if eq(amount, 1) then { read total as first  insert seen[first] := true } else { }
  initialize total := amount done

/-- a step above reads 'total', but `initialize total` runs before every step -/
#guard_msgs (substring := true) in
setup FunctionReadBeforeInitialize where
  note(amount)
  initialize total := amount done

setup InitializeBeforeRead where
  initialize total := amount
  read total as first
  insert seen[first] := true done

setup InitializeOtherAfterRead where
  read total as first
  insert seen[first] := true
  initialize limit := amount done
