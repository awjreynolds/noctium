import proofs.ConfidentialTokenMintCircuit
import Noctium.Verification.GenericStateAliases

namespace OpenZeppelinPort.ConfidentialTokenOutputFrame

open Noctium ConfidentialTokenMintSupply
open Verification.GenericStateAliases

private theorem output_names (ctx : EvalContext) (env out : EvalEnv) (outputs : List Output)
    (run : MintTrace.evalOutputs ctx env outputs = .ok out) :
    out.map Prod.fst = outputs.map Output.name := by
  induction outputs generalizing out with
  | nil => cases run; rfl
  | cons resultDecl tail ih =>
    unfold MintTrace.evalOutputs at run
    rw [List.mapM_cons] at run
    obtain ⟨binding, head, rest⟩ := MintTrace.bind_ok run
    obtain ⟨value, _, bound⟩ := MintTrace.bind_ok head
    obtain ⟨results, evaluated, doneEval⟩ := MintTrace.bind_ok rest
    cases bound
    cases doneEval
    exact congrArg (List.cons resultDecl.name) (ih results evaluated)

private theorem input_schema (ctx : EvalContext) (c : Circuit) (env out : EvalEnv)
    (success : c.run ctx env = .ok out) :
    c.validate (evaluationCapabilities ctx) = .ok () ∧
    ∀ binding ∈ env, ∃ input ∈ c.inputs, input.name = binding.1 := by
  unfold Circuit.run at success
  dsimp only at success
  split at success
  · contradiction
  next checked valid =>
    cases checked
    refine ⟨valid, ?_⟩
    split at success
    · contradiction
    obtain ⟨⟨⟩, declared, _⟩ := MintTrace.bind_ok success
    refine forIn_extract _ (fun binding : String × Value =>
      ∃ input ∈ c.inputs, input.name = binding.1) env ?_ declared
    intro binding step accepted
    cases found : c.inputs.any (·.name == binding.1) with
    | «false» =>
      simp [found] at accepted
      contradiction
    | «true» =>
      obtain ⟨input, belongs, eq⟩ := List.any_eq_true.mp found
      refine ⟨?_, input, belongs, eq_of_beq eq⟩
      simpa [found, Pure.pure, Except.pure] using accepted.symm

/-- A successful circuit only produces declared output names, disjoint from
every binding admitted by the input schema. -/
theorem input_unshadowed (ctx : EvalContext) (c : Circuit) (env out : EvalEnv) (name : String)
    (success : c.run ctx env = .ok out) (present : env.lookup name ≠ none) :
    (out ++ env).lookup name = env.lookup name := by
  obtain ⟨valid, declared⟩ := input_schema ctx c env out success
  have scope := (validated_output_scope _ c valid).2
  have names := output_names ctx env out c.outputs (MintTrace.outputs_ok success)
  have unused : out.lookup name = none := by
    refine List.lookup_eq_none_iff.mpr ?_
    intro pair belongs
    apply bne_iff_ne.mpr
    intro same
    have mem : name ∈ c.outputs.map Output.name := by
      rw [← names]
      exact List.mem_map.mpr ⟨pair, belongs, same.symm⟩
    obtain ⟨resultDecl, listed, rfl⟩ := List.mem_map.mp mem
    apply present
    refine List.lookup_eq_none_iff.mpr ?_
    intro binding provided
    obtain ⟨input, memberInput, eq⟩ := declared binding provided
    rw [← eq]
    exact List.lookup_eq_none_iff.mp (scope resultDecl listed) (input.name, input.ty)
      (List.mem_map.mpr ⟨input, memberInput, rfl⟩)
  rw [List.lookup_append, unused]
  rfl

end OpenZeppelinPort.ConfidentialTokenOutputFrame
