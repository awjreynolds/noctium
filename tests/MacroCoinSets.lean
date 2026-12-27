import Noctium.Compiler

open Lean Elab Command
open scoped Noctium
open Noctium

noctium_circuit heldInputs where
  private flag : Bool
  private owner : Bytes32
end

noctium_circuit offeredInputs where
  private offered : OfferedCoin
  private owner : Bytes32
end

noctium_contract DirectSet where
  cell pot : Coin
  set bag : Coin
  tree bags : Bytes32 => Set Coin

  entry insertHeld uses heldInputs where
    read pot as held
    insert bag[held]
  end

  entry insertHeldWhen uses heldInputs where
    read pot as held
    when disclose(flag) insert bag[held]
  end

  entry removeHeld uses heldInputs where
    read pot as held
    remove bag[held]
  end

  entry removeHeldWhen uses heldInputs where
    read pot as held
    when disclose(flag) remove bag[held]
  end

  entry memberHeld uses heldInputs where
    read pot as held
    member bag[held] as present
    assert present, "present must hold"
  end

  entry memberHeldWhen uses heldInputs where
    read pot as held
    when disclose(flag) member bag[held] as present
  end

  entry insertNested uses heldInputs where
    read pot as held
    insert bags[disclose(owner)][held]
  end

  entry removeNestedWhen uses heldInputs where
    read pot as held
    when disclose(flag) remove bags[disclose(owner)][held]
  end
end

set_option hygiene false in
/-- `DirectSet` under a given name, as the output of a macro. -/
macro "make_coin_set " name:ident : command => `(
  noctium_contract $name where
    cell pot : Coin
    set bag : Coin
    tree bags : Bytes32 => Set Coin

    entry insertHeld uses heldInputs where
      read pot as held
      insert bag[held]
    end

    entry insertHeldWhen uses heldInputs where
      read pot as held
      when disclose(flag) insert bag[held]
    end

    entry removeHeld uses heldInputs where
      read pot as held
      remove bag[held]
    end

    entry removeHeldWhen uses heldInputs where
      read pot as held
      when disclose(flag) remove bag[held]
    end

    entry memberHeld uses heldInputs where
      read pot as held
      member bag[held] as present
      assert present, "present must hold"
    end

    entry memberHeldWhen uses heldInputs where
      read pot as held
      when disclose(flag) member bag[held] as present
    end

    entry insertNested uses heldInputs where
      read pot as held
      insert bags[disclose(owner)][held]
    end

    entry removeNestedWhen uses heldInputs where
      read pot as held
      when disclose(flag) remove bags[disclose(owner)][held]
    end
  end)

make_coin_set MacroSet

private inductive SetUse where
  | inserts | removes | asks
  deriving BEq, Repr

private def setUse? : Effect → Option SetUse
  | .setInsertRecord .. => some .inserts
  | .removeRecordSet .. => some .removes
  | .memberRecordSet .. => some .asks
  | _ => none

private def setUses (contract : Contract) : List (String × List (SetUse × _root_.Bool)) :=
  contract.entrypoints.map fun form =>
    (form.name, (form.effects.zip form.effectGuards).filterMap fun (effect, guard) =>
      (setUse? effect).map (·, guard.isSome))

private def expectedUses : List (String × List (SetUse × _root_.Bool)) :=
  let always := _root_.Bool.false
  let guarded := _root_.Bool.true
  [("insertHeld", [(.inserts, always)]), ("insertHeldWhen", [(.inserts, guarded)]),
    ("removeHeld", [(.removes, always)]), ("removeHeldWhen", [(.removes, guarded)]),
    ("memberHeld", [(.asks, always)]), ("memberHeldWhen", [(.asks, guarded)]),
    ("insertNested", [(.inserts, always)]), ("removeNestedWhen", [(.removes, guarded)])]

#guard setUses DirectSet == expectedUses
#guard setUses MacroSet == expectedUses

private def lowered (contract : Contract) : Except String (List String) :=
  contract.entrypoints.mapM fun form => do
    let form := Passes.pruneEntrypoint form
    let (plan, circuit) ←
      (Backend.Zkir.lowerPrunedEntrypoint contract.state form).mapError (·.message)
    let plan ← Compiler.nativePlanJsonChecked .current `Compared contract.state
      contract.constructor form plan
    pure ((circuit.compress ++ plan.compress).replace contract.name "Compared")

private def sameLowering (direct fromMacro : Contract) : _root_.Bool :=
  match lowered direct, lowered fromMacro with
  | .ok left, .ok right => !left.isEmpty && left == right
  | .error _, _ | _, .error _ => _root_.Bool.false

#guard sameLowering DirectSet MacroSet

noctium_contract DirectReceived where
  set bag : Coin
  tree bags : Bytes32 => Set Coin

  entry keep uses offeredInputs arguments [offered, owner] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert bag[coin]
  end

  entry keepNested uses offeredInputs arguments [offered, owner] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert bags[disclose(owner)][coin]
  end
end

set_option hygiene false in
/-- `DirectReceived` under a given name, as the output of a macro. -/
macro "make_received_set " name:ident : command => `(
  noctium_contract $name where
    set bag : Coin
    tree bags : Bytes32 => Set Coin

    entry keep uses offeredInputs arguments [offered, owner] where
      receiveCoin(disclose(offered), nativeToken()) as coin
      insert bag[coin]
    end

    entry keepNested uses offeredInputs arguments [offered, owner] where
      receiveCoin(disclose(offered), nativeToken()) as coin
      insert bags[disclose(owner)][coin]
    end
  end)

make_received_set MacroReceived

#guard sameLowering DirectReceived MacroReceived

set_option hygiene false in
/-- A contract that removes a received coin from a Set instead of storing it. -/
macro "make_unstored_coin " name:ident : command => `(
  noctium_contract $name where
    set bag : Coin

    entry lose uses offeredInputs arguments [offered, owner] where
      receiveCoin(disclose(offered), nativeToken()) as coin
      remove bag[coin]
    end
  end)

/-- coin 'coin' is not used on every path -/
#guard_msgs (substring := true) in
make_unstored_coin MacroUnstored

local syntax "archive" nlpath : nleffect
local syntax "insert" nlpath "twice" : nleffect
local syntax "when" nlexpr "archive" nlpath : nleffect

/-- a Coin state supports insert, write, pushFront, read, head, member, remove -/
#guard_msgs (substring := true) in
noctium_contract UnknownOperation where
  cell pot : Coin
  set bag : Coin

  entry call uses heldInputs where
    read pot as held
    archive bag[held]
  end
end

/-- a Coin state supports insert, write, pushFront, read, head, member, remove -/
#guard_msgs (substring := true) in
noctium_contract UnknownInsert where
  cell pot : Coin
  set bag : Coin

  entry call uses heldInputs where
    read pot as held
    insert bag[held] twice
  end
end

/-- a Coin state supports insert, write, pushFront, read, head, member, remove -/
#guard_msgs (substring := true) in
noctium_contract UnknownGuarded where
  cell pot : Coin
  set bag : Coin

  entry call uses heldInputs where
    read pot as held
    when disclose(flag) archive bag[held]
  end
end
