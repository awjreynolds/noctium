import proofs.ConfidentialTokenMintGroupAgreement
import proofs.ConfidentialTokenMintPostEncoding
import proofs.ConfidentialTokenMintMachineLaws

namespace OpenZeppelinPort.ConfidentialTokenMintPreservation
open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply ConfidentialTokenMintSoundness
open ConfidentialTokenMintCompleteness ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeMemo (readOutputs)
open ConfidentialTokenMintPlanEvaluation (trace actualOps actualOps_trace)
open ConfidentialTokenMintImpactMachine (Ledger execute encode byteKey)
open ConfidentialTokenMintSourceInputs (reconstruct environment)
open ConfidentialTokenMintTranscript (results)

variable {zkir impact : ArtifactBytes.Bytes} {p : ConfidentialTokenMintRelation.MintProgram}
    {ctx : EvalContext} {hash : Hash} {w : Witness} {args : List Scalar}
    {streams : InputStreams} {groups : List (List Scalar)}
    {state : LedgerState} {ms : Option (List (List Value))} {old : Option Nat} {before : Ledger}

/-- Start from the encoded source ledger. A satisfying assignment whose reads
match the account determines both the actual source transition and the same
projected successor after executing the active native operations. -/
theorem execution
    (verified : ConfidentialTokenMintSoundness.check zkir impact = Bool.true)
    (program : (ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode = .ok p)
    (sat : Satisfies ctx hash p w args streams groups)
    (matched : Matched state w ms old)
    (encoded : encode state = some before) :
    ∃ env outputs next after,
      reconstruct args streams = some env ∧ readOutputs groups = some outputs ∧
      mintEntry.run ctx env state = .ok (outputs, next) ∧ encode next = some after ∧
      execute before (actualOps w.native) = some ⟨after, (trace w.native).reads⟩ := by
  obtain ⟨env, outputs, next, inputs, reported, run, sum, _, _, _, frame⟩ :=
    native_to_source verified program sat matched.account matched.supplyCell
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at verified
  obtain ⟨⟨⟨reads, credit⟩, _⟩, guards⟩ := verified
  obtain ⟨parsed, _, _, _, _, _, _, _, _⟩ := ConfidentialTokenMintNativeReads.check_sound reads
  rw [parsed] at program
  change ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok p at program
  obtain ⟨_, layout, _⟩ := ConfidentialTokenMintNativeGuards.check_sound guards program
  have facts := (ConfidentialTokenMintNativeGuards.checked_guards guards program sat).1
  obtain ⟨root, previous, ledger, memo, slots, ready⟩ :=
    ConfidentialTokenMintRootEncoding.ready facts matched encoded
  obtain ⟨size, range⟩ := ConfidentialTokenMintNativeReads.recipient_valid layout sat
  have valid : byteKey (trace w.native).recipient = Bool.true := by
    simp only [trace, byteKey, size, beq_self_eq_true, Bool.true_and, List.all_eq_true,
      decide_eq_true_eq]
    exact range
  have meaning := (ConfidentialTokenMintNativeCredit.check_sound credit).1
  obtain ⟨_, _, _, bounded, _⟩ := checked_observations meaning program sat
  have fits : (w.native "%input_oldSupply").val + (w.native "%input_value").val ≤ uint128Max := by
    unfold uint128Max
    omega
  have total : (w.native "%v137").val ≤ uint128Max := by rw [sum]; exact fits
  rw [(ConfidentialTokenMintSourceInputs.checked_inputs reads program sat).1] at inputs
  rw [ConfidentialTokenMintNativeMemo.checked_output_bindings guards program sat] at reported
  cases inputs
  cases reported
  obtain ⟨written, pushed, advanced⟩ :=
    ConfidentialTokenMintUpdates.updates (w := w) (streams := streams) sat.modulus
      matched.account.history matched.supplyCell fits run
  have post := ConfidentialTokenMintPostEncoding.post (t := trace w.native) slots valid memo
    ready total frame written pushed advanced
  refine ⟨_, _, next, _, ConfidentialTokenMintSourceInputs.checked_inputs reads program sat |>.1,
    ConfidentialTokenMintNativeMemo.checked_output_bindings guards program sat, run, post, ?_⟩
  rw [ledger, actualOps_trace]
  exact ConfidentialTokenMintMachineLaws.execute_trace ready

open ConfidentialTokenMintTranscript (instantiateTranscript)
open ConfidentialTokenMintInputCompleteness (Inputs)

/-- Source success alone supplies an encodable successor and its execution. -/
theorem source_execution
    (verified : ConfidentialTokenMintSoundness.check zkir impact = Bool.true)
    (program : (ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode = .ok p)
    {plan : ConfidentialTokenMintImpactPlan.Plan}
    (planBytes : (ArtifactBytes.parse impact).bind ConfidentialTokenMintImpactPlan.decode = .ok plan)
    (laws : ConfidentialTokenMintOracles.Laws ctx) (hash : Hash) (i : Inputs)
    (outputs : EvalEnv) {next : LedgerState}
    (history : MintHistory state i.recipient ms old)
    (room : (ms.getD []).length < 2 ^ 64 - 1)
    {supply : Scalar}
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (supplyBound : supply.val ≤ uint128Max)
    (encoded : encode state = some before)
    (success : mintEntry.run ctx i.source state = .ok (outputs, next)) :
    ∃ after, encode next = some after ∧
    ∃ w groups ops,
      Satisfies ctx hash p w i.arguments (i.streams w) groups ∧
      Matched state w ms old ∧
      reconstruct i.arguments (i.streams w) = some i.source ∧
      readOutputs groups = some outputs ∧
      instantiateTranscript ctx plan i.arguments (i.streams w) groups = some ops ∧
      execute before ops = some ⟨after, (trace w.native).reads⟩ := by
  have gates := verified
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at gates
  obtain ⟨⟨⟨reads, _⟩, _⟩, guards⟩ := gates
  obtain ⟨parsed, parsedPlan, _⟩ := ConfidentialTokenMintNativeReads.check_sound reads
  have decoded := program
  rw [parsed] at decoded
  rw [parsedPlan] at planBytes
  obtain ⟨w, groups, sat, matched, input, out, _⟩ :=
    source_to_native verified program laws hash history room supplyCell supplyBound success
  have projected := ConfidentialTokenMintGroupAgreement.checked_transcript
    reads guards decoded planBytes sat
  obtain ⟨_, _, _, _, src, obs, run, post, machine⟩ :=
    execution verified program sat matched encoded
  rw [input] at src
  rw [out] at obs
  cases src
  cases obs
  rw [success] at run
  cases run
  exact ⟨_, post, w, groups, _, sat, matched, input, out, projected, machine⟩

/-- Bind the circuit, padded statement, active operations, exact reads and
successor to one assignment and one pair of decoded artifacts. No ledger
execution or source success appears among the premises of this equivalence. -/
theorem mint_preservation
    (verified : ConfidentialTokenMintSoundness.check zkir impact = Bool.true)
    (program : (ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode = .ok p)
    {plan : ConfidentialTokenMintImpactPlan.Plan}
    (planBytes : (ArtifactBytes.parse impact).bind ConfidentialTokenMintImpactPlan.decode = .ok plan)
    (laws : ConfidentialTokenMintOracles.Laws ctx) (hash : Hash) (i : Inputs)
    (outputs : EvalEnv) (after : Ledger)
    (history : MintHistory state i.recipient ms old)
    (room : (ms.getD []).length < 2 ^ 64 - 1)
    {supply : Scalar}
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (supplyBound : supply.val ≤ uint128Max)
    (encoded : encode state = some before) :
    (∃ next, mintEntry.run ctx i.source state = .ok (outputs, next) ∧ encode next = some after) ↔
    ∃ w groups ops,
      Satisfies ctx hash p w i.arguments (i.streams w) groups ∧
      Matched state w ms old ∧
      reconstruct i.arguments (i.streams w) = some i.source ∧
      readOutputs groups = some outputs ∧
      instantiateTranscript ctx plan i.arguments (i.streams w) groups = some ops ∧
      execute before ops = some ⟨after, (trace w.native).reads⟩ := by
  have originalPlan := planBytes
  have gates := verified
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at gates
  obtain ⟨⟨⟨reads, _⟩, _⟩, guards⟩ := gates
  obtain ⟨parsed, parsedPlan, _⟩ := ConfidentialTokenMintNativeReads.check_sound reads
  have decoded := program
  rw [parsed] at decoded
  rw [parsedPlan] at planBytes
  constructor
  · rintro ⟨next, success, successor⟩
    obtain ⟨_, post, evidence⟩ := source_execution verified program originalPlan laws hash i
      outputs history room supplyCell supplyBound encoded success
    rw [successor] at post
    cases post
    exact evidence
  · rintro ⟨w, groups, ops, sat, matched, input, out, projected, machine⟩
    obtain ⟨_, _, next, _, src, obs, run, post, executed⟩ :=
      execution verified program sat matched encoded
    rw [input] at src
    rw [out] at obs
    cases src
    cases obs
    rw [ConfidentialTokenMintGroupAgreement.checked_transcript reads guards decoded planBytes sat]
      at projected
    cases projected
    rw [machine] at executed
    cases executed
    exact ⟨next, run, post⟩

end OpenZeppelinPort.ConfidentialTokenMintPreservation
