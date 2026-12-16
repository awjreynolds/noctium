import proofs.ConfidentialTokenClaimProcessor
import proofs.ConfidentialTokenMintProcessorStatement

namespace OpenZeppelinPort.ConfidentialTokenClaimBinding

open Noctium Noctium.Verification NativeRelation AtomicPair
open ConfidentialTokenMintSupply (uint128Max MintJubjubModel)
open ConfidentialTokenMintCaller (Request Valid countCell)
open ConfidentialTokenMintPair (Intent agrees)
open ConfidentialTokenMintProcessorScalar (ScalarState)
open ConfidentialTokenMintProcessorRun (assignment)
open ConfidentialTokenMintProcessorTyped (TypedState observe)
open ConfidentialTokenMintProcessorSound (checked_run_satisfies)
open ConfidentialTokenMintProcessorPair (recovered)
open ConfidentialTokenMintProcessorCredit (Accepted Linked Account Transition)
open ConfidentialTokenMintProcessorStatement (Preview Bound checked_mint)
open ConfidentialTokenMintNativeMeaning (ValidDigest)
open ConfidentialTokenClaimProcessor (replay hashInputs replay_bound)

private instance (d : List Nat) : Decidable (ValidDigest d) := by
  unfold ValidDigest
  infer_instance

/-- The caller supplies a mint opening, 32 recipient bytes and a value.
Reject malformed tapes before asking the host to hash any field. -/
def requestOf (tape : List Scalar) : Option Request :=
  let req : Request := ⟨(tape[0]?.getD zero).val, ((tape.drop 1).take 32).map Fin.val,
    (tape[33]?.getD zero).val⟩
  if tape.length = 34 ∧ ValidDigest req.recipient ∧ req.value ≤ uint128Max ∧
      req.opening ≠ 0 then some req else none

def operands (final : ScalarState) : List Nat :=
  (hashInputs.map (·.read (assignment final))).map Fin.val

variable {caller zkir impact : ArtifactBytes.Bytes} {pub priv active args tape : List Scalar}
  {req : Request} {digest : Scalar} {out : ScalarState} {ctx : EvalContext}
  {p : ConfidentialTokenMintRelation.MintProgram} {initial final : TypedState}
  {streams : InputStreams} {intent : Intent}

theorem request_bounds (parsed : requestOf priv = some req) :
    priv.length = 34 ∧ ValidDigest req.recipient ∧ req.value ≤ uint128Max ∧
    req.opening ≠ 0 ∧ req.opening < Field.modulus := by
  unfold requestOf at parsed
  dsimp only at parsed
  split at parsed
  · rename_i ok
    cases parsed
    exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, (priv[0]?.getD zero).isLt⟩
  · contradiction

/-- Every packed limb fits before reduction. The four values read from the
finished processor therefore recover the source request preimage exactly. -/
theorem operands_exact (parsed : requestOf priv = some req)
    (ran : replay caller pub priv active (req.preimage.map scalar) digest = some out) :
    operands out = req.preimage ∧ out.memory "%v120" = some digest := by
  obtain ⟨_, bytes, amount, _, opening⟩ := request_bounds parsed
  obtain ⟨low, high, _⟩ := ConfidentialTokenMintInputCompleteness.packed bytes
  obtain ⟨_, _, _, _, wires, stored⟩ := replay_bound ran
  refine ⟨?_, stored⟩
  rw [operands, wires]
  have small : ∀ n ∈ req.preimage, n < Field.modulus := by
    intro n mem
    simp only [Request.preimage, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact opening
    · exact Nat.lt_trans high (by decide)
    · exact Nat.lt_trans low (by decide)
    · exact Nat.lt_of_le_of_lt amount (by decide)
  rw [List.map_map]
  conv => rhs; rw [← List.map_id req.preimage]
  apply List.map_congr_left
  intro x hx
  exact Nat.mod_eq_of_lt (small x hx)

/-- Compare private operands, without inferring input equality from equal hashes. -/
theorem operands_iff (hash : Hash) (modulus : ctx.modulus = Field.modulus)
    (parsed : requestOf priv = some req)
    (ran : replay caller pub priv active (req.preimage.map scalar) digest = some out)
    (mint : Accepted ctx zkir impact p initial final args streams tape) (opening : Nat) :
    operands out = opening :: args.map Fin.val ↔
      req.recipient = (recovered final streams).recipient ∧
      req.value = (recovered final streams).value ∧ req.opening = opening := by
  have gates := mint.verified
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at gates
  have sat := (checked_run_satisfies p ctx hash initial final args streams tape
    mint.checked mint.decoded modulus mint.admitted mint.ran).2.2.2.1
  rw [(operands_exact parsed ran).1]
  exact ConfidentialTokenMintPreviewClaim.checked_preimage_iff (req := req)
    gates.1.1.1 mint.decoded sat (request_bounds parsed).2.1 opening

/-- The private comparison and public call identities replace the earlier
assumption of source request agreement. The two hash interfaces must agree
at this one preimage. Ledger reads and final settlement stay external. -/
theorem checked_pair {G : Type} (model : MintJubjubModel ctx G) (hash : Hash)
    {s : Snapshot LedgerState LedgerState} {id : IntentId} {count oldAmount secret : Nat}
    {ms : Option (List (List Value))} {old : Option Nat}
    {before : ConfidentialTokenMintImpactMachine.Ledger}
    (parsed : requestOf priv = some req)
    (ran : replay caller pub priv active (req.preimage.map scalar) digest = some out)
    (mint : Accepted ctx zkir impact p initial final args streams tape)
    (account : Account model s.callee final ms old oldAmount secret before)
    (view : Preview intent final)
    (modulus : ctx.modulus = Field.modulus)
    (observed : hash (req.preimage.map scalar) = digest)
    (sourceHash : ctx.transientHash req.preimage = .ok digest.val)
    (same : operands out = intent.opening :: args.map Fin.val)
    (distinct : intent.caller.address ≠ intent.token.address)
    (callerName : intent.caller.operation = "claimMint")
    (tokenName : intent.token.operation = "mint")
    (order : intent.order = [intent.caller, intent.token])
    (destination : ValidDigest intent.token.address)
    (fresh : id ∉ s.spent)
    (route : s.caller.cells.lookup "route" = some (.bytes 32 intent.token.address))
    (stored : s.caller.trees.lookup "issuanceCount" = some (countCell count))
    (room : count < 2 ^ 64 - 1) :
    (∃ program, (ArtifactBytes.parse caller).bind NativeRelationJson.decode = .ok program ∧
      CircuitSatisfies hash program ⟨pub, priv⟩ (assignment out) out.groups) ∧
    out.memory "%v120" = some digest ∧
    ConfidentialTokenMintNativeMeaning.Satisfies ctx hash p (observe final)
      args streams final.scalar.groups ∧
    Bound ctx p initial final args tape req digest.val view ∧
    Transition model impact final args streams intent req s id count oldAmount secret before := by
  obtain ⟨_, bytes, amount, nonzero, small⟩ := request_bounds parsed
  obtain ⟨recipientEq, amountEq, openingEq⟩ :=
    (operands_iff hash modulus parsed ran mint intent.opening).mp same
  have valid : Valid ctx req intent.token.address digest.val :=
    ⟨modulus, small, bytes, amount, destination, sourceHash, digest.isLt⟩
  have agree : agrees intent req (recovered final streams) = Bool.true := by
    simp only [agrees, decide_eq_true_eq]
    exact ⟨distinct, callerName, tokenName, order, openingEq, recipientEq, amountEq⟩
  have link : Linked ctx intent req digest.val final streams s id count :=
    ⟨fresh, valid, agree, openingEq ▸ nonzero, route, stored, room⟩
  exact ⟨ConfidentialTokenClaimProcessor.replay_satisfies ctx hash observed ran,
    (operands_exact parsed ran).2, checked_mint model hash mint account link view⟩

/-- Changing even one operand prevents settlement in the atomic pair
model, including when a hash collision would hide the change. -/
theorem mismatch_rolls_back (hash : Hash) (modulus : ctx.modulus = Field.modulus)
    (parsed : requestOf priv = some req)
    (ran : replay caller pub priv active (req.preimage.map scalar) digest = some out)
    (mint : Accepted ctx zkir impact p initial final args streams tape)
    (bad : operands out ≠ intent.opening :: args.map Fin.val)
    (s : Snapshot LedgerState LedgerState) (id : IntentId) (decision : _root_.Bool) :
    settle (ConfidentialTokenMintPair.pair ctx intent req (recovered final streams))
      id decision s = s := by
  apply ConfidentialTokenMintPair.mismatch
  cases h : agrees intent req (recovered final streams)
  · rfl
  · obtain ⟨opening, recipient, value⟩ := ConfidentialTokenMintProcessorPair.agreed_inputs h
    exact False.elim (bad ((operands_iff hash modulus parsed ran mint intent.opening).mpr
      ⟨recipient, value, opening⟩))

end OpenZeppelinPort.ConfidentialTokenClaimBinding
