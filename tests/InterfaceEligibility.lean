import Noctium.Frontend

open scoped Noctium
open Noctium.Helpers

-- A unit callback has no result fields. Checking only the ABI misses the dependency.
def methodSource : Program := {
  witnesses := [{name := "ping", operation := "noctium.ping.v1", capability := "ping", result := .unit}]
  declarations := [
    {id := ⟨0, 0⟩, name := "invokePing", result := .unit,
     body := [.evaluate (.witnessCall "ping-site" "ping" []), .return none]},
    {id := ⟨0, 1⟩, name := "forward", result := .unit,
     body := [.evaluate (.call "invokePing" []), .return none]},
    {id := ⟨0, 2⟩, name := "plain", result := .unit, body := [.return none]}]
  exports := [{name := "direct", target := ⟨0, 0⟩}, {name := "indirect", target := ⟨0, 1⟩},
              {name := "plain", target := ⟨0, 2⟩}]
}

noctium_witness_circuit directMethod from methodSource entry "direct"
noctium_witness_circuit indirectMethod from methodSource entry "indirect"
noctium_witness_circuit plainMethod from methodSource entry "plain"

noctium_interface PingInterface where
  entry ping accepts [] yields []
end

noctium_contract DirectTarget where
  entry ping uses directMethod where end
end

noctium_contract IndirectTarget where
  entry ping uses indirectMethod where end
end

noctium_contract IndependentTarget where
  entry ping uses plainMethod where end
  entry extra uses directMethod where end
end

noctium_implements IndependentTarget implements PingInterface

/-- error: entry 'ping' depends on a witness or private state -/
#guard_msgs (substring := true) in
noctium_implements DirectTarget implements PingInterface

/-- error: entry 'ping' depends on a witness or private state -/
#guard_msgs (substring := true) in
noctium_implements IndirectTarget implements PingInterface

noctium_contract StructuredTarget where
  entry ping from methodSource entry "indirect" end
end

/-- error: entry 'ping' depends on a witness or private state -/
#guard_msgs (substring := true) in
noctium_implements StructuredTarget implements PingInterface

noctium_witness_circuit shadowMethod from methodSource entry "plain"

namespace Nested
noctium_witness_circuit shadowMethod from methodSource entry "direct"

noctium_contract ShadowTarget where
  entry ping uses shadowMethod where end
end

/-- error: entry 'ping' depends on a witness or private state -/
#guard_msgs (substring := true) in
noctium_implements ShadowTarget implements PingInterface

noctium_contract ShadowArgumentsTarget where
  entry ping uses shadowMethod arguments [] where end
end

/-- error: entry 'ping' depends on a witness or private state -/
#guard_msgs (substring := true) in
noctium_implements ShadowArgumentsTarget implements PingInterface
end Nested

noctium_private_state Vault where
  cell active : Bool
end

noctium_witness_circuit vaultMethod where
  read private Vault.active as wasActive
  assert wasActive, "wasActive must hold"
  stage Vault.active := false
end

noctium_contract VaultTarget where
  entry ping uses vaultMethod where end
end

/-- error: entry 'ping' depends on a witness or private state -/
#guard_msgs (substring := true) in
noctium_implements VaultTarget implements PingInterface

noctium_witness_circuit echoedMethod where
  private amount : UInt 8
  output echoed : UInt 8 := disclose(amount)
end

noctium_contract EchoTarget where
  entry echo uses echoedMethod arguments [amount] where
    return stored : UInt 8 := echoed
  end
end

noctium_interface EchoInterface where
  entry echo accepts [value : UInt 8] yields [result : UInt 8]
end

noctium_implements EchoTarget implements EchoInterface

namespace Nested
def methodSource : Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "withInput", result := .unit,
    parameters := [⟨"extra", .bool⟩], body := [.return none]}]
  exports := [{name := "plain", target := ⟨0, 0⟩, inputs := [{name := "extra", ty := .bool, visibility := .private}]}]
}

noctium_witness_circuit ExplicitRoot from _root_.methodSource entry "plain"
noctium_contract RootTarget where
  entry ping from _root_.methodSource entry "plain" end
end

#guard ExplicitRoot.inputs.isEmpty
#guard RootTarget.entrypoints.all (·.circuit.inputs.isEmpty)
noctium_implements RootTarget implements PingInterface
end Nested

-- Module entry names and their specialized circuit names need not agree.
def modulePingProgram : Noctium.Helpers.Specialization.Program := {
  base := {witnesses := methodSource.witnesses}
  declarations := [{
    id := ⟨0, 0⟩, name := "invokePing",
    body := [.evaluate (.witnessCall "ping" "ping" []), .return none]}]
  exports := [{name := "method", target := ⟨0, 0⟩}]}

def modulePingRoot : Noctium.Modules.Definition := {
  members := [
    {id := 0, name := "invoke", kind := .witness, sourceExport? := some {
      program := `modulePingProgram, exportName := "method"}},
    {id := 1, name := "dispatch", kind := .entrypoint, visibility := .«public»}]
  entrypoints := [{«member» := 1, name := "dispatch", circuit := .localMember 0}]
  exports := [{name := "ping", target := .localMember 1}]}

noctium_module from modulePingRoot
def modulePingRequest : Noctium.Modules.Request := {sourceName := `modulePingRoot, arguments := []}
noctium_module_contract ModulePing from modulePingRequest

/-- error: entry 'ping' depends on a witness or private state -/
#guard_msgs (substring := true) in
noctium_implements ModulePing implements PingInterface

def hosted (entryName : String) («sealed» : _root_.Bool) : Option _root_.Bool :=
  let ledger := [{name := "kept", kind := .cell (.uint 255), «sealed»}]
  (Noctium.Witness.prepareStateEntrypoint methodSource entryName ledger).toOption.map (·.2.isSome)

#guard [Bool.false, Bool.true].map (hosted "plain") == [some Bool.false, some Bool.false]
#guard [Bool.false, Bool.true].map (hosted "direct") == [some Bool.true, some Bool.true]
#guard [Bool.false, Bool.true].map (hosted "indirect") == [some Bool.true, some Bool.true]
#guard [Bool.false, Bool.true].map (hosted "absent") == [none, none]

def brokenElsewhere : Program := {methodSource with
  exports := methodSource.exports ++ [{name := "lost", target := ⟨0, 9⟩}]}

#guard [Bool.false, Bool.true].all fun «sealed» =>
  match Noctium.Witness.prepareStateEntrypoint brokenElsewhere "plain"
    [{name := "kept", kind := .cell (.uint 255), «sealed»}] with
  | .error diagnostic => diagnostic.message == "unknown helper declaration identity"
  | .ok _ => Bool.false
