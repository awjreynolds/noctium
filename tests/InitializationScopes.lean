import Noctium.Frontend

open scoped Noctium
open Noctium

def setupFromRoot : Helpers.Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "initializeRoot",
    body := [.writeCell "marker" .native (.native 7), .return none]}]
  exports := [{name := "setup", target := ⟨0, 0⟩}]
}

namespace LocalInitialization

def setupFromRoot : Helpers.Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "initializeLocal",
    body := [.writeCell "marker" .native (.native 9), .return none]}]
  exports := [{name := "setup", target := ⟨0, 0⟩}]
}

noctium_contract ScopedInitialization where
  sealed cell marker : Native
  constructor from _root_.setupFromRoot entry "setup"
end

#guard match ScopedInitialization.constructor with
  | some {initializers := [{value := .scalar (.native 7), ..}], ..} => Bool.true
  | _ => Bool.false

end LocalInitialization

noctium_circuit sealedTreeInputs where
  public owner : Bytes32
  public key : Native
end

noctium_contract SealedTreeInitialization where
  sealed tree values : Bytes32 => Native => Native
  constructor(owner : Bytes32, key : Native, value : Native) where
    insert values[owner] := emptyMap
    insert values[owner][key] := value
  end

  entry inspect uses sealedTreeInputs where
    read values[owner][key] as stored
    return result : Native := stored
  end
end

#guard (SealedTreeInitialization.validate Capabilities.source).isOk
#guard SealedTreeInitialization.state.all (·.sealed)

noctium_field_type SetupAmount := Field
noctium_field_type SetupCount := Field

def wrongSetupUnit : Helpers.Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "setup", parameters := [⟨"seed", .native⟩],
    nominalFieldParameters := [("seed", "SetupCount")],
    body := [.writeCell "marker" .native (.ref "seed"), .return none]}]
  exports := [{
    name := "setup", target := ⟨0, 0⟩,
    inputs := [{name := "seed", ty := .native, visibility := .public}]}]
}

/-- error: nominal Field values require an explicit cast and must match the target type -/
#guard_msgs in
noctium_contract WrongNominalSetup where
  sealed cell marker : SetupAmount
  constructor from wrongSetupUnit entry "setup"
end

def sharedSetup : Helpers.Program := {
  ledger := [{name := "marker", kind := .cell .native, «sealed» := Bool.true}]
  declarations := [
    {id := ⟨0, 0⟩, name := "setup", body := [
      .writeCell "marker" .native (.native 7), .return none]},
    {id := ⟨0, 1⟩, name := "inspect", result := .scalar .native, body := [
      .readCell "marker" "seen" .native, .return (some (.ref "seen"))]},
    {id := ⟨0, 2⟩, name := "disabled", body := [
      .branch (.bool Bool.false) [.evaluate (.call "setup" [])] [], .return none]}]
  exports := [
    {name := "setup", target := ⟨0, 0⟩},
    {name := "inspect", target := ⟨0, 1⟩},
    {name := "disabled", target := ⟨0, 2⟩}]
}

noctium_contract SharedInitialization where
  sealed cell marker : Native
  sealed cell extra : OpaqueString
  constructor from sharedSetup entry "setup"
  entry inspect from sharedSetup entry "inspect" end
end

#guard (SharedInitialization.validate Capabilities.source).isOk
#guard (Helpers.compileEntrypointFor sharedSetup "inspect" SharedInitialization.state).isOk
#guard match Helpers.compileEntrypointFor sharedSetup "disabled" SharedInitialization.state with
  | .error d => d.message == "sealed state 'marker' cannot be written"
  | .ok _ => Bool.false

noctium_witness chooseAmount(seed : SetupAmount) : SetupAmount
noctium_witness_circuit requiresAmount where
  public seed : SetupAmount
  let selected := witness chooseAmount(seed)
  output answer : SetupAmount := disclose(selected)
end

noctium_contract MatchingAmount where
  sealed cell amount : SetupAmount
  constructor(seed : SetupAmount) where
    let chosen : SetupAmount := witness requiresAmount
    initialize amount := chosen
  end
end

#guard (MatchingAmount.validate Capabilities.source).isOk

/-- error: constructor witness requires matching public scalar parameters -/
#guard_msgs in
noctium_contract CrossedAmount where
  sealed cell amount : SetupAmount
  constructor(seed : SetupCount) where
    let chosen : SetupAmount := witness requiresAmount
    initialize amount := chosen
  end
end

/-- error: constructor witness result type mismatch -/
#guard_msgs in
noctium_contract ErasedAmount where
  sealed cell amount : Native
  constructor(seed : SetupAmount) where
    let chosen : Native := witness requiresAmount
    initialize amount := chosen
  end
end

noctium_uint_type SetupUnits := UInt 8
noctium_uint_type SetupIndex := UInt 8
noctium_witness chooseUnits(seed : SetupUnits) : SetupUnits
noctium_witness_circuit requiresUnits where
  public seed : SetupUnits
  let selected := witness chooseUnits(seed)
  output answer : SetupUnits := disclose(selected)
end

/-- error: constructor witness requires matching public scalar parameters -/
#guard_msgs in
noctium_contract CrossedUnits where
  sealed cell units : SetupUnits
  constructor(seed : SetupIndex) where
    let chosen : SetupUnits := witness requiresUnits
    initialize units := chosen
  end
end

noctium_interface SetupInterface where
  entry update accepts [amount : UInt 8] yields [stored : UInt 8]
end

noctium_witness chooseAddress(seed : Bytes32) : Native
noctium_witness_circuit requiresAddress where
  public seed : Bytes32
  let selected := witness chooseAddress(seed)
  output answer : Native := disclose(selected)
end

/-- error: constructor witness requires matching public scalar parameters -/
#guard_msgs in
noctium_contract ErasedReference where
  sealed cell marker : Native
  constructor(seed : ContractRef SetupInterface) where
    let chosen : Native := witness requiresAddress
    initialize marker := chosen
  end
end

noctium_contract MatchingUnits where
  sealed cell units : SetupUnits
  constructor(seed : SetupUnits) where
    let chosen : SetupUnits := witness requiresUnits
    initialize units := chosen
  end
end

#guard (MatchingUnits.validate Capabilities.source).isOk

/-- error: constructor witness result type mismatch -/
#guard_msgs in
noctium_contract ErasedUnits where
  sealed cell units : UInt 8
  constructor(seed : SetupUnits) where
    let chosen : UInt 8 := witness requiresUnits
    initialize units := chosen
  end
end
