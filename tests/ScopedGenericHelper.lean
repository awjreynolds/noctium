import Noctium.Frontend
import Noctium.Compiler

open scoped Noctium
open Noctium.Helpers.Specialization

namespace ScopedGenericHelper

noctium_witness observe(left : Native, right : Native) : Native

private def u8 : GenericType := .uint (.literal 255)
private def u16 : GenericType := .uint (.literal 65535)
private def pair : GenericType := .tuple [u8, u16]

private def source (firstArguments : List Term) : Program := {
  base := {witnesses := [observe.__witnessSignature]}
  declarations := [
    {id := ⟨0, 0⟩, name := "observeValue",
      parameters := [{name := "T", kind := .type}],
      values := [("left", .native), ("right", .native)], result := .parameter "T",
      body := [.return (some (.cast (.parameter "T")
        (.witnessCall "observe" "ScopedGenericHelper.observe" [.ref "left", .ref "right"])))]},
    {id := ⟨0, 1⟩, name := "compare",
      values := [("small", u8), ("wide", u16)], result := pair,
      body := [
        .branch (.bool Bool.true) [
          .bind "first" u8 (.call ⟨0, 0⟩ [.type u8] firstArguments),
          .assert (.eq (.ref "first") (.ref "small")),
          .branch (.bool Bool.true) [
            .bind "second" u16 (.call ⟨0, 0⟩ [.type u16]
              [.cast .native (.ref "wide"), .cast .native (.ref "small")]),
            .assert (.eq (.ref "second") (.ref "wide")),
            .return (some (.composite pair
              [.disclose {} (.ref "first"), .disclose {} (.ref "second")]))] []] [],
        .return (some (.composite pair [.uint (.literal 255) 0, .uint (.literal 65535) 0]))
      ]}
  ]
  exports := [{
    name := "compare"
    target := ⟨0, 1⟩
    inputs := [
      {name := "small", type := u8, visibility := .public},
      {name := "wide", type := u16, visibility := .public}]
  }]
}

private def scopedSource := source [.cast .native (.ref "small"), .cast .native (.ref "wide")]
private def wrongArity := source [.cast .native (.ref "small")]

noctium_witness_circuit scopedCompare from generic(scopedSource) entry "compare"

/-- error: no compatible helper overload -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsMissingArgument from generic(wrongArity) entry "compare"

end ScopedGenericHelper

noctium_contract ScopedGenericHelper where
  entry compare from ScopedGenericHelper.scopedCompare.specializedProgram entry "compare" end
end

-- The kernel sees the bounded inputs and flattened tuple without running specialization.
example : ScopedGenericHelper.scopedCompare.name = "ScopedGenericHelper.scopedCompare" := rfl
example : ScopedGenericHelper.scopedCompare.inputs.map (·.ty) =
    [.uint 255, .uint 65535, .native, .native] := rfl
example : ScopedGenericHelper.scopedCompare.outputs.map (fun o => (o.name, o.ty)) =
    [("result.0", .native), ("result.1", .native)] := rfl
example : ScopedGenericHelper.scopedCompare.constraints.length = 6 := rfl
