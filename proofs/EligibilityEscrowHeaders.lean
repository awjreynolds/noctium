import proofs.EligibilityEscrowPair
import proofs.EligibilityEscrowPreview

namespace Noctium.EligibilityEscrowHeaders

open Verification NativeRelation ImpactCallPreview ImpactNoopPreview
open EligibilityEscrowPair EligibilityEscrowPreview
open EscrowVaultAddress (high low)

structure Call where
  cost : ImpactPreviewGas.CostModel
  metadata : ImpactPreviewBinding.Metadata
  before : CallTranscripts (List Scalar)

def rebuild (c : Call) (count : Nat) (communication : Scalar) : Option (List Scalar) := do
  let after ← previewCall c.cost c.before (List.replicate count none)
  let header ← ImpactPreviewBinding.header c.metadata after communication
  ImpactCallStatement.publicInputs id header after

structure Preview (c : Call) (groups : Groups) where
  after : CallTranscripts (PreviewEntry (List Scalar))
  serialized : ImpactBindingInput.SerializedInputs
  partitioned : program c.before.guaranteed ++ program c.before.fallible = groups
  previewed : previewCall c.cost c.before (List.replicate groups.length none) = some after
  encoded : ImpactPreviewBinding.serialize c.metadata after = some serialized

theorem rebuilt {c : Call} {groups : Groups} (p : Preview c groups)
    (bound : 2 + groups.flatten.length + groups.length ≤ ImpactCallStatement.maxPublicInputs)
    (digest : Scalar) :
    rebuild c groups.length digest =
      some (ImpactBindingInput.bindingInput p.serialized :: digest :: groups.flatten) := by
  unfold rebuild
  rw [p.previewed]
  exact statement_eq p.partitioned p.previewed p.encoded bound digest

def payout (s : State) (e : Evidence) : Groups :=
  EscrowVaultExecution.transcript (high s.address) (low s.address) e.selector e.digest
    e.funded e.previous e.recipient

/-- The registry receives two ordered arguments. The vault has no call
arguments. Its three private inputs never enter its own communication header. -/
def communication (ctx : EvalContext) (opening : Scalar) (args : List Scalar) : Option Scalar := do
  guard (opening ≠ zero)
  let d ← (ctx.transientHash (opening.val :: args.map Fin.val)).toOption
  guard (d < Field.modulus)
  return scalar d

def linked (ctx : EvalContext) (q : Request) (s : State) (vaultAddress : EscrowVaultAddress.Address)
    (vaultOpening : Scalar) (caller child : Call) : Option (List Scalar × List Scalar) := do
  guard (caller.metadata.parentPedersen.data = child.metadata.parentPedersen.data)
  guard (caller.metadata.address.data.toList.map UInt8.toNat = vaultAddress.bytes)
  guard (child.metadata.address.data.toList.map UInt8.toNat = s.address.bytes)
  guard (caller.metadata.entryPoint.data = "release".toUTF8.data)
  guard (child.metadata.entryPoint.data = "authorize".toUTF8.data)
  let parentDigest ← communication ctx vaultOpening []
  let childDigest ← communication ctx q.opening [q.beneficiary, q.tag]
  return (← rebuild caller 27 parentDigest, ← rebuild child 12 childDigest)

structure Identities (caller child : Call) (s : State) (vaultAddress : EscrowVaultAddress.Address) : Prop where
  shared : caller.metadata.parentPedersen = child.metadata.parentPedersen
  callerAddress : caller.metadata.address.data.toList.map UInt8.toNat = vaultAddress.bytes
  childAddress : child.metadata.address.data.toList.map UInt8.toNat = s.address.bytes
  release : caller.metadata.entryPoint = "release".toUTF8
  authorize : child.metadata.entryPoint = "authorize".toUTF8

theorem linked_statements {ctx : EvalContext} {h : Hash} {a : Artifacts} {q : Request}
    {s : State} {e : Evidence} {caller child : Call} {vaultAddress : EscrowVaultAddress.Address}
    (agreement : Agreement ctx h q) (verified : Verified a h q s e)
    (identities : Identities caller child s vaultAddress)
    (v : Preview caller (payout s e)) (r : Preview child e.groups)
    (vaultOpening vaultDigest : Scalar) (callerNonzero : vaultOpening ≠ zero)
    (childNonzero : q.opening ≠ zero)
    (hashed : ctx.transientHash [vaultOpening.val] = .ok vaultDigest.val) :
    linked ctx q s vaultAddress vaultOpening caller child =
      some (ImpactBindingInput.bindingInput v.serialized :: vaultDigest :: (payout s e).flatten,
        ImpactBindingInput.bindingInput r.serialized :: e.digest :: e.groups.flatten) := by
  have digest := ((EscrowVaultOperation.preservation a.vaultChecked h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    verified.release).2.2.1
  have registry := (native_successors agreement verified).2.2.2.2.2.2.transcript
  have rl : e.groups.length = 12 := by rw [registry]; rfl
  have rb : 2 + e.groups.flatten.length + e.groups.length ≤ ImpactCallStatement.maxPublicInputs := by
    rw [registry]; exact (by decide : 2 + 38 + 12 ≤ 2^16)
  have vl : (payout s e).length = 27 := rfl
  have vb : 2 + (payout s e).flatten.length + (payout s e).length ≤
      ImpactCallStatement.maxPublicInputs := by exact (by decide : 2 + 85 + 27 ≤ 2^16)
  have left := rebuilt v vb vaultDigest
  have right := rebuilt r rb e.digest
  rw [vl] at left
  rw [rl] at right
  have transient := agreement.transient
  rw [← digest] at transient
  have canon (x : Scalar) : scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simp [linked, identities.shared, identities.callerAddress, identities.childAddress,
    identities.release, identities.authorize, communication, guard, callerNonzero,
    childNonzero, hashed, transient, Except.toOption, canon, left, right]

end Noctium.EligibilityEscrowHeaders
