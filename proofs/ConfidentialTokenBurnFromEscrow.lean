import proofs.ConfidentialTokenBurnFromSupply

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace

/-- The first four fields belong to the spender. This projection fixes the
record type and arity without interpreting the owner ciphertext or memo. -/
def SpenderEscrow (state : LedgerState) (owner spender : List Nat)
    (one two : Nat × Nat) : Prop :=
  ∃ owners spenders, ∃ tail : List Value,
    state.trees.lookup "escrow" = some (.map owners) ∧
    owners.lookup (.bytes 32 owner) = some (.map spenders) ∧
    spenders.lookup (.bytes 32 spender) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
      (.native one.1 :: .native one.2 :: .native two.1 :: .native two.2 :: tail)) ∧
    tail.length = 7

/-- The owner's ciphertext occupies the next four positions in the same
record. Neither the spender points nor the memo are interpreted here. -/
def OwnerEscrow (state : LedgerState) (owner spender : List Nat)
    (one two : Nat × Nat) : Prop :=
  ∃ owners spenders, ∃ front tail : List Value,
    state.trees.lookup "escrow" = some (.map owners) ∧
    owners.lookup (.bytes 32 owner) = some (.map spenders) ∧
    spenders.lookup (.bytes 32 spender) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
      (front ++ .native one.1 :: .native one.2 :: .native two.1 :: .native two.2 :: tail)) ∧
    front.length = 4 ∧ tail.length = 3

def escrowPath (line col1 col2 : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, col1⟩
    (.ref "fromAddress")),
   .mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, col2⟩
    (.ref "spenderId"))]

theorem escrow_path_eval {ctx : EvalContext} {env : EvalEnv}
    {line col1 col2 : Nat} {owner spender : List Nat} {path : List Value}
    (ownerInput : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderInput : env.lookup "spenderId" = some (.bytes 32 spender))
    (success : (mint_semantics_helper% evaluatePath) ctx env (escrowPath line col1 col2) =
      .ok path) :
    path = [.bytes 32 owner, .bytes 32 spender] := by
  change ([_, _] : List PathKey).mapM (m := Except String) _ = Except.ok path at success
  rw [List.mapM_cons] at success
  obtain ⟨head, step, rest⟩ := bind_ok success
  obtain ⟨tail, next, complete⟩ := bind_ok rest
  cases complete
  rw [List.mapM_cons] at next
  obtain ⟨second, secondStep, complete⟩ := bind_ok next
  change Except.ok [second] = Except.ok tail at complete
  cases complete
  suffices head = .bytes 32 owner ∧ second = .bytes 32 spender by rw [this.1, this.2]
  constructor
  · simp only [Expr.eval, ownerInput, Value.as] at step
    split at step <;> try contradiction
    rename_i value h
    split at h <;> try contradiction
    cases h
    repeat' first | contradiction | split at step | simp only [pure_bind] at step
    cases step
    rfl
  · simp only [Expr.eval, spenderInput, Value.as] at secondStep
    split at secondStep <;> try contradiction
    rename_i value h
    split at h <;> try contradiction
    cases h
    repeat' first | contradiction | split at secondStep | simp only [pure_bind] at secondStep
    cases secondStep
    rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom
