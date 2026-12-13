import proofs.ConfidentialTokenMintNativeCredit
import proofs.ConfidentialTokenMintNativeGuards

namespace OpenZeppelinPort.ConfidentialTokenMintNativeBalance

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintNativeCredit ConfidentialTokenMintNativeGuards
open ConfidentialTokenMintSupply

def readKey (w : Witness) := coordinates w "%input_recipientKey_x" "%input_recipientKey_y"
def readFirst (w : Witness) := coordinates w "%input_previousPending_c1x" "%input_previousPending_c1y"
def readSecond (w : Witness) := coordinates w "%input_previousPending_c2x" "%input_previousPending_c2y"

/-- Bind the decryption premises to ledger read wires, independently of the
claimed circuit inputs. No source run or intermediate witness generation is
assumed. The ledger still needs to authenticate the read tape. -/
theorem native_balance {bytes : ArtifactBytes.Bytes} {p : MintProgram}
    (creditChecked : ConfidentialTokenMintNativeCredit.check bytes = Bool.true)
    (guardsChecked : ConfidentialTokenMintNativeGuards.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    {ctx : EvalContext} {hash : Hash} {w : Witness} {args : List Scalar}
    {streams : InputStreams} {groups : List (List Scalar)}
    (sat : Satisfies ctx hash p w args streams groups)
    {G : Type} (model : MintJubjubModel ctx G) (secret oldAmount : Nat)
    (key : model.point (readKey w) = model.encode secret)
    (prior : model.decrypt secret (readFirst w) (readSecond w) = model.encode oldAmount)
    (covered : oldAmount ≤ (w.native "%input_oldSupply").val) :
    let amount := (w.native "%input_value").val
    let newSupply := (w.native "%v137").val
    args[2]? = some (w.native "%input_value") ∧
    PublicGuards streams.publicValues ∧
    newSupply = (w.native "%input_oldSupply").val + amount ∧
    oldAmount + amount ≤ newSupply ∧ newSupply ≤ uint128Max ∧
    model.decrypt secret (next1 w) (next2 w) = model.encode (oldAmount + amount) ∧
    oldAmount + amount < Jubjub.scalarOrder ∧
    ∀ candidate, candidate ≤ uint128Max →
      model.decrypt secret (next1 w) (next2 w) = model.encode candidate →
        candidate = oldAmount + amount := by
  obtain ⟨g, tape⟩ := checked_guards guardsChecked decoded sat
  have meaning := (ConfidentialTokenMintNativeCredit.check_sound creditChecked).1
  obtain ⟨arguments, _, sum, bound, _⟩ := checked_observations meaning decoded sat
  have credit := checked_mint_credit creditChecked decoded sat
  unfold readKey coordinates at key
  rw [g.keyX, g.keyY] at key
  unfold readFirst readSecond coordinates at prior
  rw [g.previous1X, g.previous1Y, g.previous2X, g.previous2Y] at prior
  have fits : (w.native "%v137").val ≤ uint128Max := by unfold uint128Max; omega
  have balance := Nat.add_le_add_right covered (w.native "%input_value").val
  rw [← sum] at balance
  exact ⟨by rw [arguments]; rfl, tape, sum, balance, fits,
    mint_credit_decrypts model credit key prior (Nat.le_trans balance fits)⟩

end OpenZeppelinPort.ConfidentialTokenMintNativeBalance
