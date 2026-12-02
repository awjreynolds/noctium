import Noctium.Frontend
import Noctium.Modules

open Noctium
open Noctium.Helpers.Specialization
open scoped Noctium

def importViewRightProgram : Program := {
  declarations := [{
    id := ⟨0, 0⟩, name := "offset", values := [("value", .native)], result := .native,
    body := [.return (some (.binary .add (.ref "value") (.native 5)))]}]
  exports := [{
    name := "offset", target := ⟨0, 0⟩,
    inputs := [{name := "value", type := .native, visibility := .public}]}]}

def importViewRightModule : Modules.Definition := {
  members := [{
    id := 0, name := "offset", kind := .circuit, visibility := .public,
    sourceExport? := some {program := `importViewRightProgram, exportName := "offset"}}]
  exports := [{name := "offset", target := .localMember 0}]}

noctium_module from importViewRightModule
