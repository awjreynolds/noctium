import Noctium.IR.Contract

namespace Noctium.CallContinuation

def claim (site : CallContinuation) : Effect :=
  .claimContractCall site.target (.bytes32Literal (EntryPointHash.hash site.method))
    (.disclose site.span (.transientHash (.ref site.opening ::
      (site.arguments ++ site.resume).flatMap fun field => field.value.nativeCallFields)))

def privateInputs (sites : List CallContinuation) : List Input :=
  sites.flatMap inputs

theorem inputs_order (before after : List CallContinuation) (site : CallContinuation) :
    privateInputs (before ++ site :: after) =
      privateInputs before ++ site.inputs ++ privateInputs after := by
  simp [privateInputs]

theorem claim_order (site : CallContinuation) :
    site.claim = .claimContractCall site.target (.bytes32Literal (EntryPointHash.hash site.method))
      (.disclose site.span (.transientHash (.ref site.opening ::
        (site.arguments.flatMap fun field => field.value.nativeCallFields) ++
        (site.resume.flatMap fun field => field.value.nativeCallFields)))) := by
  simp [CallContinuation.claim, List.flatMap_append]

theorem claims_order (sites : List CallContinuation) :
    sites.map claim = sites.map fun site =>
      Effect.claimContractCall site.target (.bytes32Literal (EntryPointHash.hash site.method))
        (.disclose site.span (.transientHash (.ref site.opening ::
          (site.arguments.flatMap fun field => field.value.nativeCallFields) ++
          (site.resume.flatMap fun field => field.value.nativeCallFields)))) := by
  exact List.map_congr_left fun site _ => site.claim_order

theorem projection_binding (site : CallContinuation) (i : Nat) (name wire : String) (ty : Ty)
    (field : site.results[i]? = some (name, ty)) (binding : site.wires[i]? = some wire) :
    site.resume[i]? = some {name, ty, value := .ref wire, span := site.span} ∧
    site.inputs[i + 1]? = some {name := wire, ty, visibility := .private, span := site.span} := by
  have pair : (site.results.zip site.wires)[i]? = some ((name, ty), wire) :=
    List.getElem?_zip_eq_some.mpr ⟨field, binding⟩
  constructor
  · simp only [resume, List.getElem?_map, pair, Option.map_some]
  · simp only [inputs, List.getElem?_cons_succ, List.getElem?_map, pair, Option.map_some]

end Noctium.CallContinuation
