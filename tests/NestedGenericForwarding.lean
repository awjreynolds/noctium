import Noctium.Frontend
import Noctium.Compiler

open scoped Noctium
open Noctium.Helpers.Specialization

private def pair : GenericType := .tuple [.parameter "T", .uint (.parameter "N")]

private def source : Program := {
  declarations := [
    { id := ⟨0, 0⟩, name := "wrapper",
      parameters := [⟨"T", .type⟩, ⟨"N", .natural⟩],
      values := [("value", .parameter "T"), ("bound", .uint (.parameter "N"))],
      result := pair,
      body := [.return (some (.call ⟨0, 1⟩
        [.type (.parameter "T"), .natural (.parameter "N")]
        [.ref "value", .ref "bound"]))] },
    { id := ⟨0, 1⟩, name := "nested",
      parameters := [⟨"U", .type⟩, ⟨"M", .natural⟩],
      values := [("value", .parameter "U"), ("bound", .uint (.parameter "M"))],
      result := .tuple [.parameter "U", .uint (.parameter "M")],
      body := [.return (some (.composite
        (.tuple [.parameter "U", .uint (.parameter "M")])
        [.ref "value", .ref "bound"]))] }
  ]
  exports := [
    { name := "field", target := ⟨0, 0⟩,
      arguments := [.type .native, .natural (.literal 15)],
      inputs := [⟨"value", .native, .public, {}⟩,
        ⟨"bound", .uint (.literal 15), .public, {}⟩] },
    { name := "boolean", target := ⟨0, 0⟩,
      arguments := [.type .bool, .natural (.literal 63)],
      inputs := [⟨"value", .bool, .public, {}⟩,
        ⟨"bound", .uint (.literal 63), .public, {}⟩] }
  ]
}

noctium_generic_circuit fieldForward from source entry "field"
noctium_generic_circuit boolForward from source entry "boolean"

noctium_contract NestedGenericForwarding where
  entry fieldForward from fieldForward.specializedProgram entry "field" end
  entry boolForward from boolForward.specializedProgram entry "boolean" end
end
