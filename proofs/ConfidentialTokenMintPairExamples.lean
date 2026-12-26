import proofs.ConfidentialTokenMintAdmission
import proofs.ConfidentialTokenMintRunExamples

namespace OpenZeppelinPort.ConfidentialTokenMintPairExamples
open Noctium Noctium.Verification AtomicPair
open ConfidentialTokenMintCaller ConfidentialTokenMintPair
open ConfidentialTokenMintInputCompleteness (Inputs)
open ConfidentialTokenMintSupply (mintEntry uint128Max)
open ConfidentialTokenMintRunExamples (testContext expectedOutputs expectedState)

private def word (n : Nat) : List Nat := n :: List.replicate 31 0

/-- A deterministic test oracle. Its small output range lets the mismatch
control test two distinct requests with the same commitment. -/
def ctx : EvalContext :=
  {testContext with transientHash := fun xs => .ok (xs.sum % 97)}

def request : Request := ⟨11, word 9, 1⟩
def inputs : Inputs := ⟨word 9, 1, (5, 7), (1, 5), (3, 4), 6, word 17⟩

private def endpoint (address digest : Nat) (op : String) : Endpoint :=
  ⟨word address, word digest, "midnight-ledger-10-zkir-4.0.0-rc.2", op⟩

def intent : Intent :=
  let caller := endpoint 1 31 "claimMint"
  let token := endpoint 2 32 "mint"
  ⟨caller, token, [caller, token], request.opening⟩

private def issuer (route : List Nat) (n : Nat) : LedgerState :=
  {cells := [("route", .bytes 32 route)], trees := [("issuanceCount", countCell n)]}

def identifier : IntentId := word 41
def before : Snapshot LedgerState LedgerState :=
  ⟨issuer intent.token.address 7, ConfidentialTokenMintRunExamples.initial (uint128Max - 1), [word 40]⟩
def after : Snapshot LedgerState LedgerState :=
  ⟨issuer intent.token.address 8, expectedState, [identifier, word 40]⟩
def claim : Claim := ⟨intent.token.address, mintSelector, 21⟩

theorem source_calls :
    inputs.source = ConfidentialTokenMintRunExamples.inputs 6 1 ∧
    request.preimage = [11, 0, 9, 1] ∧
    run ctx (fun _ => .ok ()) request before.caller = .ok (claim, after.caller) ∧
    mintEntry.run ctx inputs.source before.callee = .ok (expectedOutputs, after.callee) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- The caller increments 7 to 8, the token reaches the supply cap, and the
new identifier precedes the existing entry. Both full states are compared. -/
theorem commit_at_cap :
    commit (pair ctx intent request inputs) identifier Bool.true before = some after := by
  apply (committed _).mpr
  refine ⟨rfl, by decide, rfl, claim, ?_, ?_⟩
  · simp only [pair, source_calls.2.2.1]
    rfl
  · simp only [pair, source_calls.2.2.2]
    rfl

/-- Check the refusal itself and the absence of any partial update, including
to the spent identifiers, with the host acceptance bit still set. -/
def Refused (p : Pair LedgerState LedgerState Claim) (s : Snapshot LedgerState LedgerState) : Prop :=
  commit p identifier Bool.true s = none ∧ settle p identifier Bool.true s = s

private theorem refuse {p : Pair LedgerState LedgerState Claim} {s : Snapshot LedgerState LedgerState}
    (failed : commit p identifier Bool.true s = none) : Refused p s :=
  ⟨failed, unchanged _ failed⟩

private theorem disagree {order : Intent} {req : Request}
    (bad : agrees order req inputs = Bool.false) : Refused (pair ctx order req inputs) before := by
  apply refuse
  cases h : commit (pair ctx order req inputs) identifier Bool.true before with
  | none => rfl
  | some _ => exact absurd (calls h).1 (by simp [bad])

def reversed : Intent := {intent with order := [intent.token, intent.caller]}

theorem wrong_order :
    matchesClaim ctx reversed inputs claim = Bool.true ∧
    Refused (pair ctx reversed request inputs) before :=
  ⟨rfl, disagree rfl⟩

/-- The post-state refuses the identifier. Marking the identifier spent on
the original, still mintable states also refuses the otherwise valid pair. -/
theorem replay_spent :
    Refused (pair ctx intent request inputs) after ∧
    Refused (pair ctx intent request inputs) {before with spent := after.spent} :=
  ⟨refuse rfl, refuse rfl⟩

def differentAmount : Request := {request with value := 98}

/-- 11 + 9 + 98 and 11 + 9 + 1 both reduce to 21 modulo 97. Even the exact
same evaluated claim fails the private amount check. -/
theorem amount_mismatch :
    run ctx (fun _ => .ok ()) differentAmount before.caller = .ok (claim, after.caller) ∧
    matchesClaim ctx intent inputs claim = Bool.true ∧
    Refused (pair ctx intent differentAmount inputs) before := by
  exact ⟨by with_unfolding_all rfl, rfl, disagree rfl⟩

def misrouted : Snapshot LedgerState LedgerState := {before with caller := issuer (word 3) 7}
def wrongClaim : Claim := {claim with target := word 3}

theorem wrong_target :
    run ctx (fun _ => .ok ()) request misrouted.caller = .ok (wrongClaim, issuer (word 3) 8) ∧
    agrees intent request inputs = Bool.true ∧
    matchesClaim ctx intent inputs wrongClaim = Bool.false ∧
    Refused (pair ctx intent request inputs) misrouted := by
  have issued : run ctx (fun _ => .ok ()) request misrouted.caller =
      .ok (wrongClaim, issuer (word 3) 8) := by with_unfolding_all rfl
  refine ⟨issued, rfl, rfl, refuse ?_⟩
  simp only [commit, pair, issued]
  rfl

def fullSupply : Snapshot LedgerState LedgerState :=
  {before with callee := ConfidentialTokenMintRunExamples.initial uint128Max}

/-- A correct route and commitment reach the callee. Overflow declines the
pair, leaving even the caller's successful count increment uncommitted. -/
theorem callee_overflow :
    run ctx (fun _ => .ok ()) request fullSupply.caller = .ok (claim, after.caller) ∧
    mintEntry.run ctx inputs.source fullSupply.callee =
      .error "scalar conversion exceeds unsigned bound" ∧
    Refused (pair ctx intent request inputs) fullSupply := by
  have overflow : mintEntry.run ctx inputs.source fullSupply.callee =
      .error "scalar conversion exceeds unsigned bound" := by with_unfolding_all rfl
  refine ⟨source_calls.2.2.1, overflow, refuse ?_⟩
  cases h : commit (pair ctx intent request inputs) identifier Bool.true fullSupply with
  | none => rfl
  | some _ =>
    obtain ⟨_, _, _, _, _, minted⟩ := calls h
    rw [overflow] at minted
    contradiction

def differentRecipient : Request := {request with recipient := word 106}

theorem recipient_mismatch :
    run ctx (fun _ => .ok ()) differentRecipient before.caller = .ok (claim, after.caller) ∧
    matchesClaim ctx intent inputs claim = Bool.true ∧
    Refused (pair ctx intent differentRecipient inputs) before := by
  exact ⟨by with_unfolding_all rfl, rfl, disagree rfl⟩

def reviewed : Review := ⟨intent.caller, intent.token, identifier⟩

def replaceToken (token : Endpoint) : Intent :=
  {intent with token, order := [intent.caller, token]}

theorem reviewed_success :
    applyReviewed reviewed identifier Bool.true ctx intent request inputs before = after := by
  change (commit (pair ctx intent request inputs) identifier Bool.true before).getD before = after
  rw [commit_at_cap]
  rfl

/-- Rewrite both the claimed token and the order. The expected pair stays fixed. -/
theorem substituted_identity :
    applyReviewed reviewed identifier Bool.true ctx
      (replaceToken {intent.token with verifierKeyDigest := word 33}) request inputs before = before ∧
    applyReviewed reviewed identifier Bool.true ctx
      (replaceToken {intent.token with profile := "different"}) request inputs before = before ∧
    applyReviewed reviewed [] Bool.true ctx intent request inputs before = before := by
  exact ⟨unreviewed rfl, unreviewed rfl, unreviewed rfl⟩

end OpenZeppelinPort.ConfidentialTokenMintPairExamples
