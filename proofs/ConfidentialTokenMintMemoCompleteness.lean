import proofs.ConfidentialTokenMintMemoTrace
namespace OpenZeppelinPort.ConfidentialTokenMintMemoCompleteness

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintNativeMeaning ConfidentialTokenMintRelation
open ConfidentialTokenMintInputCompleteness (Inputs Bounds packed)
open ConfidentialTokenMintCreditCompleteness (CreditData low high)
open ConfidentialTokenMintNativeMemo (pointBytes memoDomain)
open ConfidentialTokenMintSupply ConfidentialTokenMintSupply.MintTrace


def nativeNames := ["%v102", "%v103", "%v105", "%v106", "%v108", "%v109", "%v114", "%v115", "%v116"]
def pointNames := ["%v100", "%v101"]
def digestNames := ["%v104", "%v107"]

def install (i : Inputs) (m : MemoData) (base : Witness) : Witness :=
  { base with
    native := fun n => if n ∈ nativeNames then
      match n with
      | "%v102" => scalar (m.shared.1)
      | "%v103" => scalar (m.shared.2)
      | "%v105" => scalar (low m.pointDigest)
      | "%v106" => scalar (high m.pointDigest)
      | "%v108" => scalar (low m.maskDigest)
      | "%v109" => scalar (high m.maskDigest)
      | "%v114" => scalar (m.ephemeral.1)
      | "%v115" => scalar (m.ephemeral.2)
      | "%v116" => scalar (i.value + low m.maskDigest)
      | _ => base.native n
      else base.native n
    point := fun n => if n ∈ pointNames then
      match n with
      | "%v100" => m.ephemeral
      | "%v101" => m.shared
      | _ => base.point n
      else base.point n
    digest := fun n => if n ∈ digestNames then
      match n with
      | "%v104" => m.pointDigest
      | "%v107" => m.maskDigest
      | _ => base.digest n
      else base.digest n
  }

variable {i : Inputs} {d : CreditData} {m : MemoData} {ctx : EvalContext} {base w : Witness}

theorem native_frame {n : String} (outside : n ∉ nativeNames) :
    (install i m base).native n = base.native n := ite_eq_right outside
theorem point_frame {n : String} (outside : n ∉ pointNames) :
    (install i m base).point n = base.point n := ite_eq_right outside
theorem digest_frame {n : String} (outside : n ∉ digestNames) :
    (install i m base).digest n = base.digest n := ite_eq_right outside

structure Bound (i : Inputs) (m : MemoData) (w : Witness) : Prop where
  h102 : w.native "%v102" = scalar (m.shared.1)
  h103 : w.native "%v103" = scalar (m.shared.2)
  h105 : w.native "%v105" = scalar (low m.pointDigest)
  h106 : w.native "%v106" = scalar (high m.pointDigest)
  h108 : w.native "%v108" = scalar (low m.maskDigest)
  h109 : w.native "%v109" = scalar (high m.maskDigest)
  h114 : w.native "%v114" = scalar (m.ephemeral.1)
  h115 : w.native "%v115" = scalar (m.ephemeral.2)
  h116 : w.native "%v116" = scalar (i.value + low m.maskDigest)
  h100 : w.point "%v100" = m.ephemeral
  h101 : w.point "%v101" = m.shared
  h104 : w.digest "%v104" = m.pointDigest
  h107 : w.digest "%v107" = m.maskDigest

theorem installed (i : Inputs) (m : MemoData) (base : Witness) : Bound i m (install i m base) := by
  constructor <;> rfl

theorem Bound.congr (b : Bound i m w)
    (n : ∀ k ∈ nativeNames, base.native k = w.native k)
    (p : ∀ k ∈ pointNames, base.point k = w.point k)
    (h : ∀ k ∈ digestNames, base.digest k = w.digest k) : Bound i m base := by
  constructor <;> first | rw [n _ (by decide)] | rw [p _ (by decide)] | rw [h _ (by decide)]
  all_goals cases b; assumption
