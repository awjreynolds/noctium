import proofs.ConfidentialTokenBurnDerivation
import proofs.ConfidentialTokenBurnPrivateTape
import proofs.ConfidentialTokenMintSeedCompleteness
import proofs.ConfidentialTokenMintCreditCompleteness

namespace OpenZeppelinPort.ConfidentialTokenBurn.DigestWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest preimage)
open ConfidentialTokenMintNativeMemo (low31)
open ConfidentialTokenMintCreditCompleteness (low high maskScalar)
open ConfidentialTokenMintSeedCompleteness (unpack)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeDerivation (domain skTag)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeBytes (Block)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.PrivateInputs (Octets)
open OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape (Inputs Assigned)
open OpenZeppelinPort.ConfidentialTokenBurn.Derivation (secretRows seedRows debitTag)
open OpenZeppelinPort.ConfidentialTokenBurn.Circuit (secret seed)

structure Hashes where
  secret : List Nat
  seed : List Nat

def secretMessage (i : Inputs) : List Nat :=
  domain "ElGamal:secretToScalar" ++ i.opening.toList.map UInt8.toNat

def seedMessage (i : Inputs) : List Nat :=
  i.randomness.toList.map UInt8.toNat ++ domain "debit_balance"

structure Ready (ctx : EvalContext) (i : Inputs) (h : Hashes) : Prop where
  secretHash : ctx.persistentHash32 (secretMessage i) = .ok h.secret
  validSecret : ValidDigest h.secret
  seedHash : ctx.persistentHash32 (seedMessage i) = .ok h.seed
  validSeed : ValidDigest h.seed

def nativeNames : List String := ["%v133", "%v134", "%v202", "%v203"]
def digestNames : List String := ["%v132", "%v201"]
def exponentNames : List String := ["%v135", "%v204"]

/-- Overlay the two hash answers, their native limbs, and their scalar casts.
    The point lane is inherited from the base witness definitionally. -/
def install (h : Hashes) (base : Witness) : Witness :=
  { base with
    native := fun n => if n ∈ nativeNames then
      match n with
      | "%v133" => scalar (low h.secret)
      | "%v134" => scalar (high h.secret)
      | "%v202" => scalar (low h.seed)
      | "%v203" => scalar (high h.seed)
      | _ => base.native n else base.native n
    digest := fun n => if n ∈ digestNames then
      match n with
      | "%v132" => h.secret
      | _ => h.seed else base.digest n
    exponent := fun n => if n ∈ exponentNames then
      match n with
      | "%v135" => maskScalar h.secret
      | _ => maskScalar h.seed else base.exponent n }

structure Bound (h : Hashes) (w : Witness) : Prop where
  secretDigest : w.digest "%v132" = h.secret
  secretLow : w.native "%v133" = scalar (low31 h.secret)
  secretHigh : w.native "%v134" = scalar (high h.secret)
  secretExponent : w.exponent "%v135" = maskScalar h.secret
  seedDigest : w.digest "%v201" = h.seed
  seedLow : w.native "%v202" = scalar (low31 h.seed)
  seedHigh : w.native "%v203" = scalar (high h.seed)
  seedExponent : w.exponent "%v204" = maskScalar h.seed

theorem installed (h : Hashes) (base : Witness) : Bound h (install h base) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [install, nativeNames, digestNames, exponentNames, low, low31]

variable {ctx : EvalContext} {hash : NativeRelation.Hash}
  {i : Inputs} {h : Hashes} {w : Witness}

theorem native_frame {n : String} (outside : n ∉ nativeNames) :
    (install h w).native n = w.native n := by
  simp [install, outside]

theorem digest_frame {n : String} (outside : n ∉ digestNames) :
    (install h w).digest n = w.digest n := by
  simp [install, outside]

theorem exponent_frame {n : String} (outside : n ∉ exponentNames) :
    (install h w).exponent n = w.exponent n := by
  simp [install, outside]

theorem point_frame (n : String) : (install h w).point n = w.point n := rfl

theorem constraints (assigned : Assigned i w) (bound : Bound h w)
    (ready : Ready ctx i h) :
    ∀ row ∈ secretRows ++ seedRows,
      OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation.Holds ctx hash w row := by
  have secretPacked :=
    OpenZeppelinPort.ConfidentialTokenBurnFrom.PrivateTape.packed assigned.opening ctx hash
  have seedPacked :=
    OpenZeppelinPort.ConfidentialTokenBurnFrom.PrivateTape.packed assigned.randomness ctx hash
  have secretDomain :
      preimage [.bytes32] [zero, skTag] = some (domain "ElGamal:secretToScalar") := by rfl
  have seedDomain :
      preimage [.bytes32] [zero, debitTag] = some (domain "debit_balance") := by rfl
  have secretPreimage := ConfidentialTokenMintNativeSeed.prepend_atom secretDomain secretPacked
  have seedPreimage := ConfidentialTokenMintNativeSeed.prepend_atom seedPacked seedDomain
  simp only [secretRows, seedRows, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have digestValid : ValidDigest (w.digest "%v132") := by
      rw [bound.secretDigest]
      exact ready.validSecret
    exact ⟨_, secretPreimage,
      ready.secretHash.trans (congrArg Except.ok bound.secretDigest.symm), digestValid⟩
  · simp only [OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation.Holds,
      ConfidentialTokenMintNativeMeaning.Holds, bound.secretDigest, bound.secretLow,
      bound.secretHigh]
    exact ⟨ready.validSecret, unpack ready.validSecret⟩
  · simp only [OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation.Holds,
      ConfidentialTokenMintNativeMeaning.Holds, Operand.read,
      bound.secretExponent, bound.secretLow]
    have small := (ConfidentialTokenMintInputCompleteness.packed ready.validSecret).1
    change low31 h.secret % Jubjub.scalarOrder =
      (scalar (low31 h.secret)).val % Jubjub.scalarOrder
    have canonical : (scalar (low31 h.secret)).val = low31 h.secret :=
      scalar_no_wrap (low31 h.secret) (Nat.lt_trans small (by decide))
    rw [canonical]
  · have digestValid : ValidDigest (w.digest "%v201") := by
      rw [bound.seedDigest]
      exact ready.validSeed
    exact ⟨_, seedPreimage,
      ready.seedHash.trans (congrArg Except.ok bound.seedDigest.symm), digestValid⟩
  · simp only [OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation.Holds,
      ConfidentialTokenMintNativeMeaning.Holds, bound.seedDigest, bound.seedLow,
      bound.seedHigh]
    exact ⟨ready.validSeed, unpack ready.validSeed⟩
  · simp only [OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation.Holds,
      ConfidentialTokenMintNativeMeaning.Holds, Operand.read,
      bound.seedExponent, bound.seedLow]
    have small := (ConfidentialTokenMintInputCompleteness.packed ready.validSeed).1
    change low31 h.seed % Jubjub.scalarOrder =
      (scalar (low31 h.seed)).val % Jubjub.scalarOrder
    have canonical : (scalar (low31 h.seed)).val = low31 h.seed :=
      scalar_no_wrap (low31 h.seed) (Nat.lt_trans small (by decide))
    rw [canonical]
  · intro _
    trivial

end OpenZeppelinPort.ConfidentialTokenBurn.DigestWitness
