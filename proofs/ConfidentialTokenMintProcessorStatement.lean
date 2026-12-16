import proofs.ConfidentialTokenMintVMReverse
import proofs.ConfidentialTokenMintPreviewClaim
import proofs.ConfidentialTokenMintProcessorCredit
import proofs.ConfidentialTokenMintProcessorSchedule
import proofs.ConfidentialTokenMintProcessorReplay

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorStatement

open Noctium Noctium.Verification NativeRelation AtomicPair
open ImpactCallPreview ImpactNoopPreview
open ConfidentialTokenMintSupply
open ConfidentialTokenMintRelation (MintProgram)
open ConfidentialTokenMintProcessorTyped (TypedState observe)
open ConfidentialTokenMintProcessorSound (checked_run_satisfies)
open ConfidentialTokenMintProcessorReplay (partialStart runFinished_replays_partial_impact)
open ConfidentialTokenMintProcessorCredit (Accepted Linked Account Transition accepted_transition)
open ConfidentialTokenMintProcessorPair (agreed_inputs)
open ConfidentialTokenMintPreview (statement program activeGroups)
open ConfidentialTokenMintCaller (Request evaluateClaim bindings claimEffect mintSelector)
open ConfidentialTokenMintPair (Intent)
open ConfidentialTokenMintRustImpactRefinement (rustImpactRows)
open ConfidentialTokenMintImpactMachine (Ledger)

/-- Native metadata and the pre-preview partition are external. The
binding and commitment are computed rather than supplied as fields. -/
structure Preview (intent : Intent) (final : TypedState) where
  cost : ImpactPreviewGas.CostModel
  metadata : ImpactPreviewBinding.Metadata
  call : CallTranscripts (List Scalar)
  after : CallTranscripts (PreviewEntry (List Scalar))
  serialized : ImpactBindingInput.SerializedInputs
  address : metadata.address.data.toList.map UInt8.toNat = intent.token.address
  name : metadata.entryPoint = mintEntry.name.toUTF8
  partitioned : program call.guaranteed ++ program call.fallible =
    activeGroups final.scalar.groups final.scalar.skips
  previewed : previewCall cost call final.scalar.skips = some after
  encoded : ImpactPreviewBinding.serialize metadata after = some serialized

variable {G : Type} {ctx : EvalContext} {zkir impact : ArtifactBytes.Bytes}
  {p : MintProgram} {initial final : TypedState} {args active : List Scalar}
  {streams : InputStreams} {intent : Intent} {req : Request} {digest : Nat}
  {s : Snapshot LedgerState LedgerState} {id : IntentId} {count : Nat}

/-- Compare the complete vector, including both header fields, with the
Impact replay reading the typed processor's actual partial memory. -/
def Bound (ctx : EvalContext) (p : MintProgram) (initial final : TypedState)
    (args active : List Scalar) (req : Request) (digest : Nat)
    (view : Preview intent final) : Prop :=
  let binding := ImpactBindingInput.bindingInput view.serialized
  let header := [binding, scalar digest]
  let fields := header ++ final.scalar.groups.flatten
  p.rows.length = 317 ∧ fields.length = 300 ∧ final.scalar.skips.length = 75 ∧
  (program view.call.guaranteed ++ program view.call.fallible).flatten = active ∧
  evaluateClaim ctx (bindings req intent.token.address) claimEffect =
    .ok ⟨intent.token.address, mintSelector, (scalar digest).val⟩ ∧
  statement ctx intent args view.cost view.metadata view.call final.scalar.skips = some fields ∧
  ∃ r, rustImpactRows (partialStart initial final header) p.rows = some r ∧
    r.memory = final.scalar.memory ∧ r.cursor = active.length ∧
    r.piSkips = final.scalar.skips ∧ r.pis = fields

theorem accepted_statement (hash : Hash)
    (run : Accepted ctx zkir impact p initial final args streams active)
    (link : Linked ctx intent req digest final streams s id count)
    (view : Preview intent final) :
    Bound ctx p initial final args active req digest view := by
  have modulus := link.valid.modulus
  obtain ⟨rows, _, _, sat, _, _⟩ := checked_run_satisfies p ctx hash initial final args streams active
    run.checked run.decoded modulus run.admitted run.ran
  obtain ⟨scan, width, skips⟩ := ConfidentialTokenMintProcessorSchedule.checked_run_schedule
    run.verified run.decoded modulus run.admitted run.ran
  have gates := run.verified
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at gates
  obtain ⟨opening, recipient, amount⟩ := agreed_inputs link.same
  obtain ⟨committed, claim⟩ := ConfidentialTokenMintPreviewClaim.checked_communication_eq_claim
    (intent := intent) gates.1.1.1 run.decoded sat link.valid recipient amount opening link.nonzero
  have vector := ConfidentialTokenMintPreview.statement_eq scan width skips view.address
    view.name committed view.partitioned view.previewed view.encoded
  let header := [ImpactBindingInput.bindingInput view.serialized, scalar digest]
  obtain ⟨r, replay, consumed, fields, skipEq, memory⟩ :=
    runFinished_replays_partial_impact header run.ran
  rw [run.admitted.activeTape] at consumed
  refine ⟨rows, ?_, skips, ?_, claim, vector, r, replay, memory, consumed, skipEq, fields⟩
  · simp [width]
  · rw [view.partitioned]
    exact (ConfidentialTokenMintPreview.scan_schedule scan).1

/-- Any differing header or payload fails exact statement equality. This
compares fields before proof verification, without assuming hash injectivity. -/
theorem statement_iff {view : Preview intent final}
    (bound : Bound ctx p initial final args active req digest view)
    (binding commitment : Scalar) (payload : List Scalar) :
    statement ctx intent args view.cost view.metadata view.call final.scalar.skips =
        some ([binding, commitment] ++ payload) ↔
      binding = ImpactBindingInput.bindingInput view.serialized ∧
      commitment = scalar digest ∧ payload = final.scalar.groups.flatten := by
  rw [bound.2.2.2.2.2.1]
  simp [eq_comm]

/-- For one admitted execution, the same arguments, tapes and final wire
memory determine the public statement and the exact atomic ledger update.
The host authenticates the snapshot and supplies the final decision.
This theorem concerns the typed fragment and the modeled Impact branch. -/
theorem checked_mint (model : MintJubjubModel ctx G) (hash : Hash)
    {ms : Option (List (List Value))} {old : Option Nat} {before : Ledger}
    {oldAmount secret : Nat}
    (run : Accepted ctx zkir impact p initial final args streams active)
    (account : Account model s.callee final ms old oldAmount secret before)
    (link : Linked ctx intent req digest final streams s id count)
    (view : Preview intent final) :
    ConfidentialTokenMintNativeMeaning.Satisfies ctx hash p (observe final)
      args streams final.scalar.groups ∧
    Bound ctx p initial final args active req digest view ∧
    Transition model impact final args streams intent req s id count oldAmount secret before := by
  have sat := (checked_run_satisfies p ctx hash initial final args streams active
    run.checked run.decoded link.valid.modulus run.admitted run.ran).2.2.2.1
  exact ⟨sat, accepted_statement hash run link view, accepted_transition model hash run account link⟩

/-- Start with execution of the tagged insertion model. The cryptographic
interface laws, bounded initial memory, account and link premises remain
explicit. No checked typed execution or output assignment is assumed. -/
theorem packed_mint (model : MintJubjubModel ctx G) (hash : Hash)
    {ms : Option (List (List Value))} {old : Option Nat} {before : Ledger}
    {oldAmount secret : Nat}
    (verified : ConfidentialTokenMintSoundness.check zkir impact = Bool.true)
    (checked : ConfidentialTokenMintProcessorWhole.checkedArtifact zkir = Bool.true)
    (decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok p)
    (admitted : ConfidentialTokenMintProcessorSound.Admission p initial args streams active)
    (empty : ∀ k, ConfidentialTokenMintTaggedMemory.emptyAux initial k)
    (inside : ConfidentialTokenMintWireStep.Bound initial p.arguments)
    (laws : ConfidentialTokenMintVMReverse.OracleLaws ctx)
    (ran : ConfidentialTokenMintVMReverse.finished ctx initial p.rows = some final)
    (account : Account model s.callee final ms old oldAmount secret before)
    (link : Linked ctx intent req digest final streams s id count)
    (view : Preview intent final) :
    ConfidentialTokenMintNativeMeaning.Satisfies ctx hash p (observe final)
      args streams final.scalar.groups ∧
    Bound ctx p initial final args active req digest view ∧
    Transition model impact final args streams intent req s id count oldAmount secret before := by
  have sep : ConfidentialTokenMintTaggedMemory.Separate initial := by
    intro k
    obtain ⟨he, hp, hd⟩ := empty k
    cases h : initial.scalar.memory k <;>
      simp [ConfidentialTokenMintTaggedMemory.count, h, he, hp, hd]
  have typed := ConfidentialTokenMintVMReverse.to_checked decoded laws
    (ConfidentialTokenMintVMValues.initial empty) sep inside ran
  exact checked_mint model hash (p := p) (initial := initial) (active := active)
    (zkir := zkir) ⟨verified, checked, decoded, admitted, typed⟩ account link view

end OpenZeppelinPort.ConfidentialTokenMintProcessorStatement
