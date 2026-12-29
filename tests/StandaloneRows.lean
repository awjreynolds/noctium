import Noctium

open scoped Noctium
open Noctium.Helpers.Specialization

def storedProgram : Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "keep", values := [("value", .native)], result := .native
    body := [.return (some (.ref "value"))]}]
  exports := [{name := "keep", target := ⟨0, 0⟩, inputs := [
    {name := "value", type := .native, visibility := .«public»}]}]}

def storedModule : Noctium.Modules.Definition := {
  members := [
    {id := 0, name := "saved", kind := .state, visibility := .«public»,
     stateSchema? := some (.cell .native)},
    {id := 1, name := "keepCircuit", kind := .circuit,
     sourceExport? := some {program := `storedProgram, exportName := "keep"}},
    {id := 2, name := "keep", kind := .entrypoint, visibility := .«public»}]
  entrypoints := [{
    «member» := 2
    name := "keep"
    circuit := .localMember 1
    effects := [{effect := .writeCellOutput (.localMember 0) "result"}]}]
  exports := [
    {name := "saved", target := .localMember 0},
    {name := "keep", target := .localMember 2}]}

noctium_module from storedModule
def storedRequest : Noctium.Modules.Request := {sourceName := `storedModule, arguments := []}
noctium_module_contract Stored from storedRequest

noctium_circuit bounded where
  public low : UInt 8
  public high : UInt 8
  assert boolNot(eq(low, high)), "low equals high"
end

noctium_contract Range where
  cell last : UInt 8
  entry move uses bounded where
    read last as before
    assert eq(before, low), "low is not the last value"
    write last := high
  end
end

noctium_migration Widened where
  prior last : UInt 8

  next last : UInt 16 := last
end

noctium_circuit difference where
  public left : UInt 8
  public right : UInt 8
  output rest : UInt 8 := assert(boolNot(eq(left, right)), "nothing is left", sub(left, right))
end

noctium_contract Subtract where
  cell saved : UInt 8
  entry take uses difference where
    write saved := rest
  end
end
