import Noctium.Frontend

open Noctium
open scoped Noctium

def importedDiagnosticSource : Modules.Definition := {
  members := [
    {id := 0, name := "Count", kind := .type, visibility := .public,
      typeTemplate? := some {
        source := {}
        value := .uint (.literal 255)
        nominalUInt? := some {name := "ImportedTypeVisibilityDiagnostic.Count", maximum := 255}}},
    {id := 1, name := "Secret", kind := .type,
      typeTemplate? := some {source := {}, value := .native}}]
  exports := [{name := "Count", target := .localMember 0}]}

noctium_module from importedDiagnosticSource

def importedDiagnosticSelected : Modules.Definition := {
  imports := [{
    viewName := "public"
    target := `importedDiagnosticSource
    selections := [{sourceName := "Count", localName := "LocalCount"}]}]}

noctium_module from importedDiagnosticSelected

def importedDiagnosticRequest : Modules.Request := {
  sourceName := `importedDiagnosticSelected, arguments := []}

noctium_module_type LocalCount from importedDiagnosticRequest with "public", "LocalCount"

noctium_witness_circuit echo where
  public count : LocalCount
  output echoed : LocalCount := count
end

noctium_contract Codec where
  entry echo uses echo where
    return result : LocalCount := echoed
  end
end

