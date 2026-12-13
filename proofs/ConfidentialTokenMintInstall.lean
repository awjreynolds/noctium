import proofs.ConfidentialTokenMintGuardCompleteness
import proofs.ConfidentialTokenMintMemoCompleteness

namespace OpenZeppelinPort.ConfidentialTokenMintInstall

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenMintInputCompleteness (Inputs)
open ConfidentialTokenMintCreditCompleteness (CreditData)
open ConfidentialTokenMintMemoCompleteness (MemoData)

/-- The final two scalar outputs. The checked arithmetic proof supplies
the non-wrapping sum and the strict comparison for a successful mint. -/
private def supplyWires (i : Inputs) (supply : Scalar) : Witness where
  native := fun name => match name with
    | "%v137" => scalar (supply.val + i.value)
    | "%v138" => one
    | _ => zero
  point := fun _ => (0, 0)
  digest := fun _ => []
  exponent := fun _ => ⟨0, by decide⟩

/-- The guard section reads the key, pending coordinates, epoch and address
from the installed input lanes. Reinstall the same inputs on the outside so
the source declaration order fixes all three input streams. -/
def construct (i : Inputs) (d : CreditData) (m : MemoData)
    (memos epochs : _root_.Bool) (supply : Scalar) : Witness :=
  let input := i.install d.amountPoint (supplyWires i supply)
  let guards := ConfidentialTokenMintGuardCompleteness.extend input memos epochs supply
  let memo := ConfidentialTokenMintMemoCompleteness.install i m guards
  let credit := ConfidentialTokenMintCreditCompleteness.install i d memo
  let seed := ConfidentialTokenMintSeedCompleteness.install i d.epochDigest credit
  i.install d.amountPoint seed

private theorem seed_frame (name : String)
    (memberOf : name ∈ ConfidentialTokenMintSeedCompleteness.nativeNames) :
    name ∉ ConfidentialTokenMintInputCompleteness.nativeNames := by
  have disjoint : ∀ n ∈ ConfidentialTokenMintSeedCompleteness.nativeNames,
      n ∉ ConfidentialTokenMintInputCompleteness.nativeNames := by decide +kernel
  exact disjoint name memberOf

private theorem seed_bound (i : Inputs) (d : CreditData) (base : Witness) :
    ConfidentialTokenMintSeedCompleteness.Bound i d.epochDigest
      (i.install d.amountPoint (ConfidentialTokenMintSeedCompleteness.install i d.epochDigest base)) := by
  apply (ConfidentialTokenMintSeedCompleteness.installed i d.epochDigest base).transfer
  · intro n hn
    exact (ConfidentialTokenMintInputCompleteness.native_frame (seed_frame n hn)).symm
  · intro n _
    rfl

/-- All five sections and both supply wires refer to one concrete witness.
This construction depends on the private seed length only. Validity of
the oracle responses and source arithmetic is proved separately. -/
theorem installed (i : Inputs) (d : CreditData) (m : MemoData)
    (memos epochs : _root_.Bool) (supply : Scalar) (size : i.seed.length = 32) :
    let w := construct i d m memos epochs supply
    ConfidentialTokenMintInputCompleteness.Bound i d.amountPoint w ∧
    ConfidentialTokenMintSeedCompleteness.Bound i d.epochDigest w ∧
    ConfidentialTokenMintCreditCompleteness.Bound i d w ∧
    ConfidentialTokenMintMemoCompleteness.Bound i m w ∧
    ConfidentialTokenMintGuardCompleteness.Bound w.native memos epochs supply ∧
    w.native "%v137" = scalar (supply.val + i.value) ∧ w.native "%v138" = one := by
  unfold construct
  refine ⟨ConfidentialTokenMintInputCompleteness.installed _ _ _ size, seed_bound i d _,
    ?_, ?_, ?_, rfl, rfl⟩
  all_goals constructor <;> rfl

end OpenZeppelinPort.ConfidentialTokenMintInstall
