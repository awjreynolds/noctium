import Noctium.Compiler

open scoped Noctium
open Noctium.Helpers.Specialization

private def invalidSource : Program := {
  declarations := [
    { id := ⟨0, 0⟩, name := "wrapper",
      parameters := [⟨"T", .type⟩, ⟨"N", .natural⟩],
      values := [("value", .parameter "T"), ("bound", .uint (.parameter "N"))],
      result := .parameter "T",
      body := [.return (some (.call ⟨0, 1⟩
        [.natural (.parameter "N"), .type (.parameter "T")]
        [.ref "value", .ref "bound"]))] },
    { id := ⟨0, 1⟩, name := "nested",
      parameters := [⟨"U", .type⟩, ⟨"M", .natural⟩],
      values := [("value", .parameter "U"), ("bound", .uint (.parameter "M"))],
      result := .parameter "U", body := [.return (some (.ref "value"))] }
  ]
  exports := [
    { name := "invalid", target := ⟨0, 0⟩,
      arguments := [.type .native, .natural (.literal 15)],
      inputs := [⟨"value", .native, .public, {}⟩,
        ⟨"bound", .uint (.literal 15), .public, {}⟩] }
  ]
}

noctium_generic_circuit invalidForward from invalidSource entry "invalid"
