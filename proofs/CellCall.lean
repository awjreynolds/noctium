import proofs.CheckCall
import proofs.CellConstant
import proofs.CellRule
import proofs.CellView

namespace CellTrace

open Noctium (Contract Effect Entrypoint Expr Ty)
open Noctium.EffectCall
open Noctium.Verification

def constantBytes : {ty : Ty} → Expr ty → Bool
  | _, .bytes32Literal _ => true
  | _, .disclose _ (.bytes32Literal _) => true
  | _, _ => false

def joinedConstant (slots : List Slot) (number : Nat) : Effect → Option String
  | .writeCell name ty value =>
    let isWire := fun
      | .reference _ => true
      | .immediate _ => false
    if constantBytes value && slots.any (fun s =>
        s.writing && s.tag == 32 && s.operands.any isWire) then
      some s!"{stepName number (.writeCell name ty value)}: a constant Bytes32 is not covered"
    else none
  | _ => none

def supported (contract : Contract) (call : Entrypoint) (bytes : ArtifactBytes.Bytes) :
    Except String Unit := do
  let limit := Noctium.Backend.Impact.rootSegmentLength
  if contract.state.length > limit then
    throw s!"the contract has {contract.state.length} state fields. At most {limit} are covered"
  if let some output := call.circuit.outputs.head? then
    throw s!"public circuit output '{output.name}'"
  if let some input := call.circuit.inputs.find? (·.visibility != .private) then
    throw s!"public circuit input '{input.name}'"
  let slots ← plan contract.state call []
  let .ok rows := unsharedRows bytes | throw "the bytes are no circuit"
  let slots := ((plan contract.state call rows).toOption).getD slots
  if let some reason := (call.effects.zipIdx 1).findSome? fun (effect, number) =>
      joinedConstant slots number effect then throw reason

end CellTrace

macro "observed" : tactic => `(tactic| (
  rw [Noctium.EffectCall.fast.Noctium.EffectCall.observable.equal]
  decide +kernel))

namespace CellTrace
open Lean Elab Command

def needsRestating (contract entry bytes : Ident) : CommandElabM Bool := do
  let saved ← get
  elabCommand (← `(command| diagnose_call $contract $entry against $bytes))
  let failed := (← get).messages.hasErrors
  set saved
  if failed then liftTermElabM do
    let value ← Meta.whnf (← Term.elabTerm (← `(CellTrace.constant $entry)) none)
    return value.isConstOf ``Bool.true
  else return false

end CellTrace

elab "prove_cell_call " contract:ident entry:ident " against " bytes:ident
    " on " state:term " using " nodes:ident : command => do
  let checked := Lean.mkIdent `checked
  let layout := Lean.mkIdent `layout
  let publicView := Lean.mkIdent `publicView
  let exactCall := Lean.mkIdent `exactCall
  let scope ← `(command| run_cmd do
    if let .error reason := CellTrace.supported $contract $entry $bytes then
      throwError "cell call refused: {reason}.")
  let entryCheck ← `(command|
    theorem $(Lean.mkIdent `entry_is_exported) : $entry ∈ ($contract).entrypoints := by
      unfold $entry
      exact List.getElem_mem _)
  CellTrace.runUntilError #[scope, entryCheck]
  if (← get).messages.hasErrors then return
  let restating ← CellTrace.needsRestating contract entry bytes
  let compared ← if restating then `((CellTrace.restated $entry)) else `($entry)
  let exact_ ← if restating then
      `(CellTrace.exact_restated $checked (by observed) (by observed) (by rfl))
    else `(CellTrace.exact_call $checked)
  let kernel ← `(command| check_call $checked for $contract $compared against $bytes)
  let trace ← `(command| derive_cell_view $contract $entry against $bytes on $state using $nodes)
  let ctx := Lean.mkIdent `ctx
  let hash := Lean.mkIdent `hash
  let before := Lean.mkIdent `before
  let run := Lean.mkIdent `run
  let result ← `(command|
    theorem $exactCall (s : $state) {$ctx : Noctium.EvalContext}
        {$hash : Noctium.Verification.NativeRelation.Hash} {$before : Noctium.LedgerState}
        {$run : EitherKeyRules.Run} (modulus : ($ctx).modulus = Noctium.Field.modulus)
        (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates $ctx)
        (empty : ($before).events = [])
        (encoded : Noctium.EffectCall.encodeState ($contract).state $before = some ($nodes s)) :
        CellTrace.Runs $bytes $ctx $hash ($nodes s) $run ↔
          ∃ env results next ys, ($entry).run $ctx env $before = .ok (results, next) ∧
            Noctium.EffectCall.encodeState ($contract).state next = some ys ∧
            $run = ⟨Noctium.EffectCall.argumentTape .private ($entry).circuit.inputs env,
              CellTrace.holds ys, results.flatMap (fun r => Noctium.EffectCall.valueFields r.2),
              $publicView ($nodes s) ys⟩ :=
      $exact_ rfl modulus law empty encoded ($layout s))
  CellTrace.runUntilError #[kernel, trace, result]
