import proofs.ConfidentialTokenMintNativeBalance
import proofs.ConfidentialTokenMintNativeMemo
import proofs.ConfidentialTokenMintNativeReads
import proofs.ConfidentialTokenMintImpactGroups
import proofs.ConfidentialTokenMintAssignment

namespace OpenZeppelinPort.ConfidentialTokenMintTranscript

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeMemo ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintNativeCredit ConfidentialTokenMintSupply
open ConfidentialTokenMintImpactGroups ConfidentialTokenMintAssignment

/-- The host supplies the observed call, input streams and padded public
statement. Recover the seven circuit results from the statement. Instantiate
Impact independently, then compare all fields and group boundaries. -/
def instantiateTranscript (ctx : EvalContext) (plan : ConfidentialTokenMintImpactPlan.Plan)
    (args : List Scalar) (streams : InputStreams) (groups : Groups) : Option (List Concrete) := do
  let outputs ← readOutputs groups
  let env ← ConfidentialTokenMintNativeReads.bind plan args streams.publicValues outputs
  let (ops, emitted) ← project ctx env plan
  guard (emitted = groups)
  return ops

def results (w : Witness) :=
  mintCircuitOutputs (next1 w) (next2 w) (memoPoint w) (w.native "%v116").val

/-- Accepted transcripts bind the reads and all seven output wires in the same
environment. The ordered trace retains inactive widths. The last six operations
use the same mathematical sum as the full assignment. This concerns operand
evaluation and public groups, prior to ledger execution. -/
theorem agreement {zkir impact : ArtifactBytes.Bytes}
    (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (guards : ConfidentialTokenMintNativeGuards.check zkir = Bool.true)
    {p : MintProgram} (decoded : decode (ArtifactBytes.tree zkir) = .ok p)
    {plan : ConfidentialTokenMintImpactPlan.Plan}
    (planDecoded : ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree impact) = .ok plan)
    {ctx : EvalContext} {hash : Hash} {w : Witness} {args : List Scalar}
    {streams : InputStreams} {groups : Groups} {ops : List Concrete}
    (valid : validAssignment ctx hash p w args streams groups = Bool.true)
    (matched : instantiateTranscript ctx plan args streams groups = some ops) :
    let env := ConfidentialTokenMintNativeReads.environment w.native (results w)
    let old := (w.native "%input_oldSupply").val
    let value := (w.native "%input_value").val
    Satisfies ctx hash p w args streams groups ∧
    Trace ctx env plan.operations ops groups ∧ groups.length = 75 ∧
    (∀ term ∈ plan.guards, evaluate ctx env term = some (.bool Bool.true)) ∧
    old + value ≤ uint128Max ∧ (w.native "%v137").val = old + value ∧
    ∃ first, evaluateOperations ctx env (plan.operations.take 54) = some first ∧
      ops = first ++ (ConfidentialTokenMintNativeSupply.supplyOps
        (scalar old) (scalar (old + value))).map Concrete.scalar := by
  have sat := (validAssignment_iff ..).mp valid
  have out : readOutputs groups = some (results w) := checked_output_bindings guards decoded sat
  obtain ⟨bound, _, widths⟩ :=
    ConfidentialTokenMintNativeReads.checked_bind reads decoded planDecoded sat (results w)
  simp only [ConfidentialTokenMintNativeReads.check, Bool.and_eq_true_iff] at reads
  obtain ⟨⟨⟨meaning, schedule⟩, _⟩, _⟩ := reads
  obtain ⟨_, _, sum, _⟩ := checked_observations meaning decoded sat
  let env := ConfidentialTokenMintNativeReads.environment w.native (results w)
  have projection : project ctx env plan = some (ops, groups) := by
    unfold instantiateTranscript at matched
    rw [out] at matched
    simp only [Option.bind_eq_bind, Option.bind_some, bound] at matched
    cases h : project ctx env plan with
    | none => simp [env] at h; simp [h] at matched
    | some pair =>
      obtain ⟨items, emitted⟩ := pair
      unfold env at h
      simp [h, guard] at matched
      split at matched
      · rename_i eq
        cases matched
        rw [eq]
      · contradiction
  obtain ⟨evaluated, _, _, count⟩ := checked_agreement schedule planDecoded projection sat
  obtain ⟨supply, amount⟩ := ConfidentialTokenMintNativeReads.supply_lookup w.native (results w)
  obtain ⟨passed, fits, rest⟩ := checked_suffix schedule planDecoded ctx env sat.modulus _ _
    supply amount widths.supply widths.amount evaluated
  exact ⟨sat, project_trace projection, count, passed, fits, sum, rest⟩

end OpenZeppelinPort.ConfidentialTokenMintTranscript
