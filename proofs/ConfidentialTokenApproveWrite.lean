import proofs.ConfidentialTokenApproveBase
import proofs.ConfidentialTokenBurnFromWrite

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace ConfidentialTokenBurnFrom

private def approvalPath : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", 845, 19⟩
    (.ref "accountId")),
   .mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", 845, 40⟩
    (.ref "spender"))]

def approveWrite : Effect :=
  .writeCompositePath "escrow" approvalPath
    (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
    [.mk .native (.ref "result.spenderCtC1X"), .mk .native (.ref "result.spenderCtC1Y"),
     .mk .native (.ref "result.spenderCtC2X"), .mk .native (.ref "result.spenderCtC2Y"),
     .mk .native (.ref "result.ownerCtC1X"), .mk .native (.ref "result.ownerCtC1Y"),
     .mk .native (.ref "result.ownerCtC2X"), .mk .native (.ref "result.ownerCtC2Y"),
     .mk .native (.ref "result.ownerMemoEphemeralX"), .mk .native (.ref "result.ownerMemoEphemeralY"),
     .mk .native (.ref "result.ownerMemoAmount")]

theorem approve_write_shape : approveEntry.effects[29]? = some approveWrite := by
  unfold approveEntry approveWrite approvalPath
  with_unfolding_all rfl

private theorem approval_key {ctx : EvalContext} {env : EvalEnv} {span : SourceSpan}
    {name : String} {key : List Nat} {selected : Value}
    (input : env.lookup name = some (.bytes 32 key))
    (step : (do
      let value ← (Expr.disclose span (.ref name) : Expr (.bytes 32)).eval ctx env
      if !(mint_semantics_helper% canonical) ctx (.bytes 32) value then
        throw "noncanonical nested map key"
      pure (Value.pack (.bytes 32) value)) = (Except.ok selected : Except String Value)) :
    selected = .bytes 32 key := by
  simp only [Expr.eval, input, Value.as] at step
  split at step <;> try contradiction
  rename_i value h
  split at h <;> try contradiction
  cases h
  repeat' first | contradiction | split at step | simp only [pure_bind] at step
  cases step
  rfl

private theorem approval_path_eval {ctx : EvalContext} {env : EvalEnv}
    {owner spender : List Nat} {path : List Value}
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (success : (mint_semantics_helper% evaluatePath) ctx env approvalPath = .ok path) :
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
  rw [approval_key (ctx := ctx) ownerAt step, approval_key (ctx := ctx) spenderAt secondStep]

/-- The final approval write places both encrypted copies in the same record.
The memo occupies the three remaining slots. No prior allowance is assumed. -/
theorem approve_write_escrow (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (s1 s2 o1 o2 : Nat × Nat)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (sx1 : env.lookup "result.spenderCtC1X" = some (.native s1.1))
    (sy1 : env.lookup "result.spenderCtC1Y" = some (.native s1.2))
    (sx2 : env.lookup "result.spenderCtC2X" = some (.native s2.1))
    (sy2 : env.lookup "result.spenderCtC2Y" = some (.native s2.2))
    (ox1 : env.lookup "result.ownerCtC1X" = some (.native o1.1))
    (oy1 : env.lookup "result.ownerCtC1Y" = some (.native o1.2))
    (ox2 : env.lookup "result.ownerCtC2X" = some (.native o2.1))
    (oy2 : env.lookup "result.ownerCtC2Y" = some (.native o2.2))
    (run : runEffectWithEnv ctx approveWrite env state = .ok (env', next)) :
    SpenderEscrow next owner spender s1 s2 ∧ OwnerEscrow next owner spender o1 o2 := by
  dsimp only [approveWrite, runEffectWithEnv] at run
  mint_peel_success run
  rename_i path evaluated
  have selected := approval_path_eval ownerAt spenderAt evaluated
  subst path
  mint_peel_success run
  rename_i leaves fields
  obtain ⟨_, rfl, fields1⟩ := mint_native_cons _ _ _ _ _ _ sx1 fields
  obtain ⟨_, rfl, fields2⟩ := mint_native_cons _ _ _ _ _ _ sy1 fields1
  obtain ⟨_, rfl, fields3⟩ := mint_native_cons _ _ _ _ _ _ sx2 fields2
  obtain ⟨tail, rfl, fields4⟩ := mint_native_cons _ _ _ _ _ _ sy2 fields3
  split at run <;> try contradiction
  split at run <;> try contradiction
  rename_i updated written
  obtain ⟨owners, spenders, rfl, ownerLookup, escrowLookup⟩ := written_escrow written
  cases run
  refine ⟨⟨owners, spenders, tail, List.lookup_cons_self, ownerLookup, escrowLookup,
    field_count fields4⟩, ?_⟩
  obtain ⟨_, rfl, fields5⟩ := mint_native_cons _ _ _ _ _ _ ox1 fields4
  obtain ⟨_, rfl, fields6⟩ := mint_native_cons _ _ _ _ _ _ oy1 fields5
  obtain ⟨_, rfl, fields7⟩ := mint_native_cons _ _ _ _ _ _ ox2 fields6
  obtain ⟨memo, rfl, fields8⟩ := mint_native_cons _ _ _ _ _ _ oy2 fields7
  exact ⟨owners, spenders, [.native s1.1, .native s1.2, .native s2.1, .native s2.2],
    memo, List.lookup_cons_self, ownerLookup, escrowLookup, rfl, field_count fields8⟩

end OpenZeppelinPort.ConfidentialTokenApprove
