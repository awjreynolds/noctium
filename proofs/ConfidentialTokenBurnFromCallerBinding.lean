import proofs.ConfidentialTokenBurnFromCallerWitness

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.CallerBinding

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest preimage)
open ConfidentialTokenMintSeedCompleteness (digest_preimage)
open ConfidentialTokenMintCreditCompleteness (low high)
open NativeDerivation (sh sl)
open NativeEscrow (KeyAgreement)
open CallerWitness (Digests Ready Bound)
open PrivateInputs (Inputs)

def limbs (xs : List Nat) := [scalar (high xs), scalar (low xs)]

private theorem high_eq {xs : List Nat} (valid : ValidDigest xs) :
    NativeRelationJson.littleEndianValue (xs.drop 31) = high xs := by
  have size := valid.1
  have pos : 31 < xs.length := by omega
  rw [List.drop_eq_getElem_cons pos, List.drop_eq_nil_of_le (by omega),
    high, List.getElem?_eq_getElem pos]
  simp [NativeRelationJson.littleEndianValue]

theorem limbs_injective {xs ys : List Nat} (left : ValidDigest xs) (right : ValidDigest ys)
    (eq : limbs xs = limbs ys) : xs = ys := by
  have a : preimage [.bytes32] (limbs xs) = some xs := digest_preimage left
  have b : preimage [.bytes32] (limbs ys) = some ys := digest_preimage right
  rw [eq] at a
  exact Option.some.inj (a.symm.trans b)

variable {w : Witness} {i : Inputs} {ctx : EvalContext} {d : Digests}
  {spender : List Nat} {streams : InputStreams}

theorem wires (bound : Bound d w) : Relation.caller.map w.native = limbs d.caller := by
  have a := bound.wires sh (scalar (high d.caller)) (List.mem_cons_self ..)
  have b := bound.wires sl (scalar (low d.caller)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  change [w.native sh, w.native sl] = _
  rw [a,b]
  rfl

theorem agreement_iff (bound : Bound d w) (valid : ValidDigest d.caller)
    (external : ValidDigest spender) :
    KeyAgreement w.native "spenderId" spender ↔ spender = d.caller := by
  rw [KeyAgreement, high_eq external]
  change w.native sh = scalar (high spender) ∧ w.native sl = scalar (low spender) ↔ _
  have pair : [w.native sh, w.native sl] = limbs d.caller := wires bound
  constructor
  · rintro ⟨a,b⟩
    rw [a,b] at pair
    exact limbs_injective external valid pair
  · rintro rfl
    simpa [limbs] using pair

theorem public_iff (inputs : Streams.Bound streams w.native) (bound : Bound d w)
    (valid : ValidDigest d.caller) (external : ValidDigest spender) :
    (streams.publicValues.drop 2).take 2 = limbs spender ↔ spender = d.caller := by
  rw [inputs.publicInputs]
  change Relation.caller.map w.native = limbs spender ↔ _
  rw [wires bound]
  exact ⟨fun h => limbs_injective external valid h.symm, fun h => by rw [h]⟩

def agrees (xs : List Nat) (publicValues : List Scalar) : _root_.Bool :=
  xs.length == 32 && xs.all (· < 256) && ((publicValues.drop 2).take 2 == limbs xs)

theorem agrees_iff (inputs : Streams.Bound streams w.native) (bound : Bound d w)
    (valid : ValidDigest d.caller) :
    agrees spender streams.publicValues = Bool.true ↔ spender = d.caller := by
  simp only [agrees, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨v,h⟩ => (public_iff inputs bound valid v).mp h,
    fun h => ⟨h.symm ▸ valid, (public_iff inputs bound valid (h.symm ▸ valid)).mpr h⟩⟩

theorem checked_caller {bytes : ArtifactBytes.Bytes} (checked : CallerWitness.check bytes = Bool.true)
    (resolved : CallerWitness.resolve ctx i = .ok d)
    (s : DebitWitness.Amount) (base : Witness) (hash : Hash) (address : List Nat) :
    let w := CallerWitness.build i s d base
    let streams := PrivateTape.streams i (DebitWitness.arithmetic i s (CallerWitness.install d base))
    let returns := (FullCircuit.outputs NativeProgram.expected).flatMap
      (fun args => args.map (·.read w.native))
    (agrees address streams.publicValues = Bool.true ∧
      (∀ row ∈ FullCircuit.pick NativeProgram.expected CallerWitness.covered,
        Relation.Holds ctx hash w row)) ↔
    address = d.caller ∧ i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val ∧
      KeyAgreement w.native "spenderId" address ∧ returns = limbs address := by
  have ready := CallerWitness.resolve_iff.mp resolved
  obtain ⟨inputs, bound, fits⟩ := CallerWitness.construct_iff checked ready s base hash
  have debit := (CallerWitness.check_sound checked).2.1
  have privateCheck := (DebitWitness.check_sound debit).2.1
  have layout := (PrivateTape.check_sound privateCheck).2.1
  have full := layout.2.2.1.1.1
  dsimp only
  rw [agrees_iff inputs bound ready.validCaller, fits]
  constructor
  · rintro ⟨rfl, funds, supply⟩
    refine ⟨rfl, funds, supply, (agreement_iff bound ready.validCaller ready.validCaller).mpr rfl, ?_⟩
    rw [FullCircuit.caller_return full, wires bound]
  · exact fun ⟨eq, funds, supply, _⟩ => ⟨eq, funds, supply⟩

#eval show IO Unit from do
  let address := List.range 32
  let publicValues := [one, zero] ++ limbs address ++ [one]
  unless agrees address publicValues do throw <| IO.userError "caller mismatch"
  for other in [address.take 31, address ++ [0], address.set 0 256,
      address.set 0 1, address.set 31 0] do
    if agrees other publicValues then throw <| IO.userError "accepted wrong caller"
  if agrees address ([one, zero] ++ (limbs address).reverse) then
    throw <| IO.userError "accepted reversed caller limbs"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.CallerBinding
