import Noctium.IR

namespace Noctium.CallContinuation

def privateInputs (sites : List CallContinuation) : List Input :=
  sites.flatMap inputs

theorem inputs_order (before after : List CallContinuation) (site : CallContinuation) :
    privateInputs (before ++ site :: after) =
      privateInputs before ++ site.inputs ++ privateInputs after := by
  simp [privateInputs]

theorem claims_order (sites : List CallContinuation) :
    sites.map claim = sites.map fun site =>
      Effect.claimContractCall site.target (.bytes32Literal (EntryPointHash.hash site.method))
        (.disclose site.span (.transientHash (.ref site.opening ::
          (site.arguments.flatMap fun field => field.value.nativeCallFields) ++
          (site.resume.flatMap fun field => field.value.nativeCallFields)))) := by
  exact List.map_congr_left fun site _ => site.claim_order

end Noctium.CallContinuation
