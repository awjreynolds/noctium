import Noctium.Frontend
import Noctium.Modules

open Noctium
open Noctium.Helpers.Specialization
open scoped Noctium

def selectedCircuitSourceProgram : Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "selected", values := [("value", .native)], result := .native,
      body := [.return (some (.binary .add (.ref "value") (.native 3)))]},
    {id := ⟨0, 1⟩, name := "hidden", values := [("value", .native)], result := .native,
      body := [.return (some (.binary .add (.ref "value") (.native 99)))]}]
  exports := [
    {name := "selected", target := ⟨0, 0⟩,
      inputs := [{name := "value", type := .native, visibility := .public}]},
    {name := "hidden", target := ⟨0, 1⟩,
      inputs := [{name := "value", type := .native, visibility := .public}]}]}

def selectedCircuitLibraryModule : Modules.Definition := {
  members := [
    {id := 0
     name := "selected"
     kind := .circuit
     visibility := .«public»
     sourceExport? := some {
       program := `selectedCircuitSourceProgram
       exportName := "selected"}},
    {id := 1
     name := "hidden"
     kind := .circuit
     visibility := .«private»
     sourceExport? := some {
       program := `selectedCircuitSourceProgram
       exportName := "hidden"}}]
  exports := [{name := "selected", target := .localMember 0}]}

noctium_module from selectedCircuitLibraryModule
