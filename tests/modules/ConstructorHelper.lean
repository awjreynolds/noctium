import Noctium.Frontend
import Noctium.Modules

open Noctium
open Noctium.Helpers.Specialization
open Noctium.Modules
open scoped Noctium

def moduleSetupProgram : Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "set", values := [("seed", .native)], result := .unit, body := [.return]},
    {id := ⟨0, 1⟩, name := "get", result := .unit, body := [.return]}]
  exports := [
    {name := "set", target := ⟨0, 0⟩,
     inputs := [{name := "seed", type := .native, visibility := .«public»}]},
    {name := "get", target := ⟨0, 1⟩}]
}

-- The owning module exposes operations, never the sealed slot.
def moduleSetupOwner : Definition := {
  members := [
    {id := 0, name := "slot", kind := .state, «sealed» := Bool.true, stateKind? := some (.cell .native)},
    {id := 1, name := "setCircuit", kind := .circuit, sourceExport? := some {
      program := `moduleSetupProgram, exportName := "set"}},
    {id := 2, name := "set", kind := .entrypoint, visibility := .«public»},
    {id := 3, name := "getCircuit", kind := .circuit, sourceExport? := some {
      program := `moduleSetupProgram, exportName := "get"}},
    {id := 4, name := "get", kind := .entrypoint, visibility := .«public»}]
  entrypoints := [
    {«member» := 2, name := "set", circuit := .localMember 1,
     effects := [{effect := .writeCell (.localMember 0) .native (.ref "seed")}]},
    {«member» := 4, name := "get", circuit := .localMember 3,
     cellReturns := [{name := "result", state := .localMember 0}]}]
  exports := [
    {name := "set", target := .localMember 2},
    {name := "get", target := .localMember 4}]
}

noctium_module from moduleSetupOwner

def moduleSetupRoot : Definition := {
  imports := [{
    viewName := "owned", target := `moduleSetupOwner,
    selections := [
      {sourceName := "set", localName := "setup"},
      {sourceName := "get", localName := "read"}]}]
  exports := [{name := "inspect", target := .importedMember "owned" "read"}]
}

noctium_module from moduleSetupRoot

def moduleSetupRequest : Request := {
  sourceName := `moduleSetupRoot, arguments := []
  constructorHelper? := some (.importedMember "owned" "setup")
}

noctium_module_contract ModuleInitialization from moduleSetupRequest

#guard (ModuleInitialization.validate Capabilities.source).isOk
#guard ModuleInitialization.entrypoints.map (·.name) == ["inspect"]
#guard match ModuleInitialization.state, ModuleInitialization.constructor with
  | [field], some {parameters := [{name := "seed", ..}], initializers := [init], ..} =>
    field.sealed && init.state == field.name
  | _, _ => Bool.false

private def aliasPlan : Except Diagnostic ModuleContractPlan := do
  let registry ← ({} : Registry).register `moduleSetupOwner moduleSetupOwner
  let registry ← registry.register `moduleSetupRoot {moduleSetupRoot with
    exports := moduleSetupRoot.exports ++ [
      {name := "alias", target := .importedMember "owned" "setup"}]}
  let expansion ← expand registry `moduleSetupRoot []
  expansion.contractPlan expansion.root [] moduleSetupRequest.constructorHelper?

#guard match aliasPlan with
  | .error diagnostic => diagnostic.message == "constructor helper cannot also be a callable entrypoint"
  | .ok _ => Bool.false

-- Rebuilding the module must use the resolved root request, registry and
-- source program even if all three names are shadowed at the use site.
namespace LocalModule

def moduleSetupProgram : Program := {}
def moduleSetupRoot : Definition := {}
def moduleSetupRequest : Request := {sourceName := `LocalModule.moduleSetupRoot, arguments := []}

noctium_module_contract ScopedModuleInitialization from _root_.moduleSetupRequest

#guard match ScopedModuleInitialization.constructor with
  | some {parameters := [{name := "seed", ..}], initializers := [_], ..} => Bool.true
  | _ => Bool.false

end LocalModule
