import Noctium.Frontend
import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit initializationInputs where
end

noctium_contract DefaultInitialization where
  sealed cell amount : UInt 8
  sealed cell flag : Bool
  sealed cell label : OpaqueString
  cell marker : Native

  entry inspect uses initializationInputs where
    read amount as observedAmount
    read flag as observedFlag
    write marker := 37
    return result : UInt 8 := observedAmount
    return enabled : Bool := observedFlag
  end
end

-- The constructor resolves the outer helper from an inner scope.
namespace InitializationLibrary

def seedState : Helpers.Declaration := {
  id := ⟨0, 0⟩
  name := "seedState"
  parameters := [⟨"x", .native⟩]
  body := [
    .writeCell "marker" .native (.binary .add (.ref "x") (.native 1)),
    .writeMap "entries" .native .native (.ref "x") (.ref "x"),
    .return none]
}

end InitializationLibrary

def initializeProgram : Helpers.Program := {
  scopes := [{id := 0}, {id := 1, parent := some 0}]
  declarations := [InitializationLibrary.seedState, {
    id := ⟨1, 0⟩
    name := "setup"
    parameters := [⟨"seed", .native⟩]
    body := [.evaluate (.call "seedState" [.ref "seed"]), .return none]}]
  exports := [{
    name := "setup", target := ⟨1, 0⟩,
    inputs := [{name := "seed", ty := .native, visibility := .public}]}]
}

noctium_circuit helperInspection where
  public key : Native
end

noctium_contract HelperInitialization where
  sealed cell marker : Native
  sealed map entries : Native => Native
  constructor from initializeProgram entry "setup"

  entry inspect uses helperInspection where
    read marker as observed
    read entries[key] as stored
    return result : Native := observed
    return value : Native := stored
  end
end

noctium_private_state SetupWallet where
  cell saved : Native
end

noctium_witness chooseInitial(seed : Native) : Native

noctium_witness_circuit initializeWallet where
  public seed : Native
  public enabled : Bool
  let selected : Native := if enabled then witness chooseInitial(seed) else 0
  stage SetupWallet.saved := selected
  output released : Native := disclose(selected)
end

noctium_contract PrivateInitialization where
  sealed cell marker : Native
  sealed cell flag : Bool
  constructor(seed : Native, enabled : Bool) where
    let chosen : Native := witness initializeWallet
    initialize marker := chosen
  end

  entry inspect uses initializationInputs where
    read marker as observed
    read flag as untouched
    return result : Native := observed
    return defaultFlag : Bool := untouched
  end
end

#guard (DefaultInitialization.validate Capabilities.source).isOk
#guard ({DefaultInitialization with «constructor» := none} : Contract).validate Capabilities.source |>.isOk
#guard match DefaultInitialization.constructor with
  | some ctor => ctor.initializers.isEmpty && ctor.actions.isEmpty
  | none => Bool.false
#guard (HelperInitialization.validate Capabilities.source).isOk
#guard (PrivateInitialization.validate Capabilities.source).isOk
#guard HelperInitialization.entrypoints.map (·.name) == ["inspect"]
#guard match HelperInitialization.constructor with
  | some {initializers := [{state := "marker", ..}],
          actions := [.mapInsert {state := "entries", ..}], ..} => Bool.true
  | _ => Bool.false

-- The same declarations remain subject to the contract seal when called
-- from an exported entry, even in a branch whose condition is false.
private def unauthorized (body : List Helpers.Statement) (includeHelper : _root_.Bool := Bool.true) : _root_.Bool :=
  let program := {initializeProgram with
    declarations := (if includeHelper then [InitializationLibrary.seedState] else []) ++ [{
      id := ⟨1, 0⟩, name := "setup", parameters := [⟨"seed", .native⟩], body}]}
  match Helpers.compileEntrypointFor program "setup" HelperInitialization.state with
  | .error diagnostic => diagnostic.message == "sealed state 'marker' cannot be written"
  | .ok _ => _root_.Bool.false

#guard unauthorized [.evaluate (.call "seedState" [.ref "seed"])]
#guard unauthorized [.branch (.bool Bool.false) [.evaluate (.call "seedState" [.ref "seed"])] []]
#guard unauthorized [.writeCell "marker" .native (.native 1)] Bool.false
#guard unauthorized [.branch (.bool Bool.false) [.writeCell "marker" .native (.native 1)] []] Bool.false

private def returningProgram : Helpers.Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "bad", result := .scalar .native,
    body := [.return (some (.native 1))]}]
  exports := [{name := "bad", target := ⟨0, 0⟩}]
}

#guard match Helpers.compileConstructor returningProgram "bad" [] with
  | .error diagnostic => diagnostic.message == "constructor helper must return Unit"
  | .ok _ => Bool.false

/-- error: duplicate constructor declaration -/
#guard_msgs in
noctium_contract DuplicateInitialization where
  sealed cell marker : Native
  sealed map entries : Native => Native
  constructor() where end
  constructor from initializeProgram entry "setup"
end

/-- error: constructor witness requires matching public scalar parameters -/
#guard_msgs in
noctium_contract MismatchedInitialization where
  sealed cell marker : Native
  constructor(seed : Bool, enabled : Bool) where
    let chosen : Native := witness initializeWallet
    initialize marker := chosen
  end
end

private def helperRejection (before : Helpers.Statement) (expected : String) : _root_.Bool :=
  let program := {initializeProgram with
    declarations := [{
      id := ⟨1, 0⟩, name := "setup", parameters := [⟨"seed", .native⟩],
      body := [before, .writeCell "marker" .native (.ref "seed"), .return none]}]}
  match Helpers.compileConstructor program "setup" HelperInitialization.state with
  | .error diagnostic => diagnostic.message == expected
  | .ok _ => _root_.Bool.false

#guard helperRejection (.assert (.bool Bool.false))
  "constructor helper supports only total expressions and ledger writes"
#guard helperRejection (.bind "ignored" (.scalar (.uint 7)) (.cast (.uint 7) (.ref "seed")))
  "constructor helper supports only total expressions and ledger writes"
#guard helperRejection (.readCell "marker" "seen" .native)
  "constructor helper supports only total expressions and ledger writes"
#guard helperRejection (.writeMap "entries" .native .native (.ref "seed") (.native 7))
  "constructor Cell writes must precede Map actions"

/-- error: duplicate constructor witness binding -/
#guard_msgs in
noctium_contract DuplicateConstructorBinding where
  sealed cell marker : Native
  constructor(seed : Native, enabled : Bool) where
    let seed : Native := witness initializeWallet
    initialize marker := seed
  end
end

/-- error: constructor witness result type mismatch -/
#guard_msgs in
noctium_contract WrongConstructorResult where
  sealed cell flag : Bool
  constructor(seed : Native, enabled : Bool) where
    let chosen : Bool := witness initializeWallet
    initialize flag := chosen
  end
end
