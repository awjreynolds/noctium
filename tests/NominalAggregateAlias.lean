import Noctium.Frontend
import Noctium.Compiler

open scoped Noctium
open Noctium.Helpers.Specialization

private def element : GenericType := .uint (.literal 65535)
private def raw : GenericType := .vector (.literal 3) element
private def transparent : GenericType := .alias "Vectors.Triple" [.type element]
private def triple : GenericType := .alias "Vectors.V3U16" [.natural (.literal 3)]
private def other : GenericType := .alias "Vectors.Other" []
private def wrapped : GenericType := .alias "Vectors.Wrapped" []

private def source (argument : Term) (expected : GenericType := triple) : Program := {
  aliases := [
    {id := "Vectors.Triple", parameters := [⟨"T", .type⟩], value := .vector (.literal 3) (.parameter "T")}
  ]
  nominalAliases := [
    {id := "Vectors.V3U16", parameters := [⟨"N", .natural⟩], value := .vector (.parameter "N") element},
    {id := "Vectors.Other", value := raw},
    {id := "Vectors.Wrapped", value := triple},
    {id := "Vectors.Tagged", parameters := [⟨"T", .type⟩], value := raw}
  ]
  declarations := [
    {id := ⟨0, 0⟩, name := "forward", values := [("items", transparent), ("position", .native)],
     result := raw, body := [
      .bind "selected" expected (.call ⟨0, 1⟩ [.type expected] [argument]),
      .assert (.eq (.index (.ref "selected") (.ref "position"))
        (.project (.ref "selected") (.vectorIndex 1))),
      .return (some (if expected == raw then .ref "selected" else .cast transparent (.ref "selected")))]},
    {id := ⟨0, 1⟩, name := "identity", parameters := [⟨"T", .type⟩],
     values := [("value", .parameter "T")], result := .parameter "T",
     body := [.return (some (.ref "value"))]}
  ]
  exports := [
    {name := "forward", target := ⟨0, 0⟩,
     inputs := [⟨"items", raw, .public, {}⟩, ⟨"position", .native, .public, {}⟩]}
  ]
}

private def roundTrip := source (.cast triple (.cast other (.ref "items")))

#guard (specialize roundTrip "forward").isOk
#guard (specialize (source (.cast transparent (.ref "items")) raw) "forward").isOk
#guard (specialize (source (.cast wrapped (.ref "items")) wrapped) "forward").isOk
#guard (specialize (source (.cast triple (.cast wrapped (.ref "items")))) "forward").isOk
#guard (specialize (source (.cast triple (.cast triple (.ref "items")))) "forward").isOk
#guard (specialize (source (.ref "items") raw) "forward").isOk
#guard (specialize (source (.cast triple (.cast raw (.cast other (.ref "items"))))) "forward").isOk

-- Widening uses the element subtype relation across the whole vector.
private def widened : Program :=
  {roundTrip with declarations := roundTrip.declarations.map fun decl =>
    if decl.name != "forward" then decl else
      let wide := GenericType.alias "Vectors.Triple" [.type (.uint (.literal 4294967295))]
      {decl with result := wide, body := [.return (some (.cast wide (.cast triple (.ref "items"))))]}}

#guard (specialize widened "forward").isOk
#guard (specialize (source (.cast triple (.cast (.tuple [element, element, element])
  (.cast other (.ref "items"))))) "forward").isOk

private def rejected (argument : Term) (expected : GenericType := triple) : String :=
  match specialize (source argument expected) "forward" with
  | .ok _ => "accepted"
  | .error diagnostic => diagnostic.message

#guard (rejected (.ref "items")).contains "no compatible helper overload"
#guard (rejected (.cast other (.ref "items"))).contains "no compatible helper overload"
#guard (rejected (.cast triple (.ref "items")) raw).contains "no compatible helper overload"
#guard (rejected (.project (.cast wrapped (.ref "items")) (.field "value"))).contains
  "projection kind/type mismatch"
#guard (rejected (.cast (.vector (.literal 3) .native)
  (.cast triple (.ref "items")))).contains "cast type mismatch"
#guard (rejected (.cast (.vector (.literal 3) (.uint (.literal 255)))
  (.cast triple (.ref "items")))).contains "cast type mismatch"
#guard (rejected (.cast (.alias "Vectors.V3U16" [.natural (.literal 2)]) (.ref "items"))).contains
  "cast type mismatch"
#guard (rejected (.composite triple [.native 0, .native 1, .native 2])).contains "explicit cast"
-- Different specializations retain distinct identities even if the parameter
-- does not change any of the three underlying UInt16 fields.
#guard (rejected (.cast (.alias "Vectors.Tagged" [.type .native]) (.ref "items"))
  (.alias "Vectors.Tagged" [.type .bool])).contains "no compatible helper overload"

private def compareWith (right : Term) : Term :=
  let left := Term.cast triple (.ref "items")
  .ite (.eq left right) left left

#guard (specialize (source (compareWith (.cast triple (.ref "items")))) "forward").isOk
#guard (rejected (compareWith (.ref "items"))).contains "equality"
#guard (rejected (compareWith (.cast other (.ref "items")))).contains "equality"

-- Generic nominal aliases cannot circumvent the scalar alias checks.
#guard match specializeTypeWithEnvironment {} {nominalAliases := [{id := "Invalid", value := element}]}
    [] [] (.alias "Invalid" []) with
  | .error error => error.message.contains "require a composite type"
  | .ok _ => Bool.false

-- Reusing an existing declaration name across the two alias classes is ambiguous.
#guard match specialize {roundTrip with nominalAliases := roundTrip.aliases} "forward" with
  | .error error => error.message.contains "duplicate generic type declaration identity"
  | .ok _ => Bool.false

noctium_generic_circuit nominalRoundTrip from roundTrip entry "forward"

noctium_contract NominalAggregateAlias where
  entry forward from nominalRoundTrip.specializedProgram entry "forward" end
end
