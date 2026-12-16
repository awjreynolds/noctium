import proofs.ConfidentialTokenMintJointCredit

namespace OpenZeppelinPort.ConfidentialTokenMintPair
open Noctium Noctium.Verification AtomicPair
open ConfidentialTokenMintCaller
open ConfidentialTokenMintInputCompleteness (Inputs)

/-- Expected endpoints and intent identifier from an independent review.
The caller supplies authenticated values from one snapshot and a final
decision. This model does not validate signatures or compute a transaction ID. -/
structure Review where
  caller : Endpoint
  token : Endpoint
  identifier : IntentId

def Review.admits (r : Review) (id : IntentId) (intent : Intent) : _root_.Bool :=
  decide (id = r.identifier ∧ intent.caller = r.caller ∧ intent.token = r.token ∧
    intent.order = [r.caller, r.token])

def applyReviewed (r : Review) (id : IntentId) (accepted : _root_.Bool)
    (ctx : EvalContext) (intent : Intent) (req : Request) (i : Inputs)
    (s : Snapshot LedgerState LedgerState) :=
  settle (pair ctx intent req i) id (accepted && r.admits id intent) s

variable {r : Review} {id : IntentId} {accepted : _root_.Bool}
    {ctx : EvalContext} {intent : Intent} {req : Request} {i : Inputs}
    {s : Snapshot LedgerState LedgerState}

theorem unreviewed (bad : r.admits id intent = Bool.false) :
    applyReviewed r id accepted ctx intent req i s = s := by
  simp only [applyReviewed, bad, Bool.and_false, rejected]

theorem reviewed_increment (count : Nat)
    (before : s.caller.trees.lookup "issuanceCount" = some (countCell count)) :
    (applyReviewed r id accepted ctx intent req i s).caller.trees.lookup "issuanceCount" =
      some (countCell (count + 1)) ↔
      id = r.identifier ∧ intent.caller = r.caller ∧ intent.token = r.token ∧
      intent.order = [r.caller, r.token] ∧
      ∃ t, commit (pair ctx intent req i) id accepted s = some t := by
  by_cases valid : r.admits id intent = Bool.true
  · have exactPair := valid
    simp only [Review.admits, decide_eq_true_eq] at exactPair
    obtain ⟨identifier, caller, token, order⟩ := exactPair
    rw [applyReviewed, valid, Bool.and_true, increment_iff count before]
    exact ⟨fun c => ⟨identifier, caller, token, order, c⟩, fun h => h.2.2.2.2⟩
  · have bad : r.admits id intent = Bool.false := by cases h : r.admits id intent <;> simp_all
    rw [unreviewed bad, before]
    constructor
    · simp [countCell]
    · rintro ⟨a, b, c, d, _⟩
      exact False.elim (valid (by simp [Review.admits, a, b, c, d]))

end OpenZeppelinPort.ConfidentialTokenMintPair
