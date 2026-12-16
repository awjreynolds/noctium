import proofs.ConfidentialTokenBurnCompleteWitness
import proofs.ConfidentialTokenBurnPrepareCurve

namespace OpenZeppelinPort.ConfidentialTokenBurn.Prepare

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest)
open ConfidentialTokenMintCreditCompleteness (maskScalar)
open ConfidentialTokenBurnFrom.FullCircuit (Satisfies)
open PrivateTape (Inputs)
open Reads (Values)
open DebitWitness (Amount)
open DigestWitness (Hashes secretMessage seedMessage)

structure Result where
  address : List Nat
  hashes : Hashes
  curve : CurveWitness.Curve

def digest (ctx : EvalContext) (input : List Nat) : Option (List Nat) :=
  match ctx.persistentHash32 input with
  | .error _ => none
  | .ok bs => if bs.length == 32 && bs.all (· < 256) then some bs else none

variable {ctx : EvalContext} {i : Inputs} {v : Values} {res : Result}

theorem digest_iff {input bs : List Nat} :
    digest ctx input = some bs ↔ ctx.persistentHash32 input = .ok bs ∧ ValidDigest bs := by
  unfold digest
  cases h : ctx.persistentHash32 input with
  | error => simp
  | ok ds =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, Except.ok.injEq]
    split <;> simp_all [ValidDigest] <;> grind

def prepare (ctx : EvalContext) (i : Inputs) (v : Values) : Option Result := do
  let addr ← digest ctx (i.identity.toList.map UInt8.toNat)
  let secret ← digest ctx (secretMessage i)
  let seed ← digest ctx (seedMessage i)
  let curve ← PrepareCurve.prepare ctx i v (maskScalar secret) (maskScalar seed)
  return ⟨addr, ⟨secret,seed⟩, curve⟩

theorem prepared (ok : prepare ctx i v = some res) :
    CallerWitness.Ready ctx i res.address ∧ DigestWitness.Ready ctx i res.hashes ∧
    GuardWitness.Ready ctx (maskScalar res.hashes.secret) (maskScalar res.hashes.seed)
      (CurveWitness.key v) ∧
    CurveWitness.Ready ctx i v (maskScalar res.hashes.secret) (maskScalar res.hashes.seed)
      res.curve := by
  simp only [prepare, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨addr, a, secret, b, seed, d, c, valid, rfl⟩ := ok
  exact ⟨⟨(digest_iff.mp a).1,(digest_iff.mp a).2⟩,
    ⟨(digest_iff.mp b).1,(digest_iff.mp b).2,(digest_iff.mp d).1,(digest_iff.mp d).2⟩,
    PrepareCurve.prepared valid⟩

def build (i : Inputs) (s : Amount) (v : Values) (res : Result) (base : Witness) :=
  CompleteWitness.build i s res.address res.hashes v res.curve base

theorem satisfies_iff {bytes : ArtifactBytes.Bytes}
    (checked : CompleteWitness.check bytes = Bool.true) (ok : prepare ctx i v = some res)
    (s : Amount) (base : Witness) (hash : Hash) :
    Circuit.decodeBytes bytes = .ok NativeProgram.expected ∧
    (Satisfies ctx hash NativeProgram.expected (build i s v res base)
       (CompleteWitness.streams i s res.address v) ↔
       ctx.modulus = Field.modulus ∧ i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val) := by
  obtain ⟨caller, answers, guards, curve⟩ := prepared ok
  exact CompleteWitness.construct_iff checked caller answers guards curve s base hash

/-- Exercise the wiring with a small additive group. This oracle does not
establish correspondence with native Jubjub. -/
private def exampleOracle : JubjubOracle :=
  { pointValid := fun _ => .ok ()
    fromCoordinates := fun x y => .ok (x,y)
    mulGenerator := fun k => .ok (k % 101,0)
    mul := fun p k => .ok (p.1 * k % 101,0)
    add := fun p q => .ok ((p.1 + q.1) % 101,0)
    neg := fun p => .ok ((101 - p.1) % 101,0) }

def exampleContext (i : Inputs) (address : List Nat) : EvalContext :=
  let dig := fun (n : Nat) => n :: List.replicate 31 0
  { modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused",
    persistentHash32 := fun x =>
      if x == List.replicate 32 0 then .ok address
      else if x == secretMessage i then .ok (dig 2)
      else if x == seedMessage i then .ok (dig 3)
      else .error "unexpected hash preimage"
    jubjub := exampleOracle }

#eval show IO Unit from do
  let z := Vector.replicate 32 (0 : UInt8)
  let i : Inputs := ⟨2,z,Vector.replicate 32 7,12,Vector.replicate 32 9⟩
  let v : Values := ⟨scalar 2,zero,scalar 5,zero,scalar 22,zero⟩
  let address := List.range 32
  let dig := fun (n : Nat) => n :: List.replicate 31 0
  let ctx := exampleContext i address
  let some res := prepare ctx i v | throw <| IO.userError "failed direct burn preparation"
  let base : Witness := ⟨fun _ => one, fun _ => (1,2), fun _ => ⟨0, by decide⟩, fun _ => []⟩
  let w := build i 17 v res base
  unless res.address == address && w.point "%v207" == (2,0) && w.point "%v211" == (14,0) &&
      (w.native "%v138").val == 10 && (w.native "%v252").val == 15 &&
      Circuit.publicNames.map w.native == ReadCircuit.publicTape address v (scalar 17) &&
      Circuit.privateNames.map w.native == PrivateTape.tape i do
    throw <| IO.userError "incorrect direct burn assignment"
  let badHash := fun (msg bs : List Nat) =>
    {ctx with persistentHash32 := fun x => if x == msg then Except.ok bs else ctx.persistentHash32 x}
  let wrong := fun (n : Nat) => if n == 10 then Except.ok (11,0) else exampleOracle.mulGenerator n
  for bad in [prepare ctx {i with balance := 11} v, prepare ctx i {v with kx := one},
      prepare (badHash (List.replicate 32 0) [1]) i v,
      prepare (badHash (secretMessage i) (dig 256)) i v,
      prepare (badHash (seedMessage i) (dig 0)) i v,
      prepare {ctx with jubjub := {exampleOracle with mulGenerator := wrong}} i v,
      prepare {ctx with jubjub := {exampleOracle with pointValid := fun _ => .error "bad"}} i v,
      prepare {ctx with jubjub := {exampleOracle with neg := fun _ => .error "bad"}} i v] do
    if bad.isSome then throw <| IO.userError "invalid direct burn preparation"
  IO.println "Direct burn prepared both tapes and rejected eight invalid oracle or record cases"

end OpenZeppelinPort.ConfidentialTokenBurn.Prepare
