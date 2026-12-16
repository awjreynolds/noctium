import proofs.ConfidentialTokenBurnFromEscrow
import proofs.ConfidentialTokenMintPending

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace

def burnFromWrite : Effect :=
  .writeCompositePath "escrow" (escrowPath 1000 18 41)
    (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
    [.mk .native (.ref "result.nextSpenderC1X"), .mk .native (.ref "result.nextSpenderC1Y"),
     .mk .native (.ref "result.nextSpenderC2X"), .mk .native (.ref "result.nextSpenderC2Y"),
     .mk .native (.ref "result.nextOwnerC1X"), .mk .native (.ref "result.nextOwnerC1Y"),
     .mk .native (.ref "result.nextOwnerC2X"), .mk .native (.ref "result.nextOwnerC2Y"),
     .mk .native (.ref "result.ownerMemoEphemeralX"), .mk .native (.ref "result.ownerMemoEphemeralY"),
     .mk .native (.ref "result.ownerMemoAmount")]

theorem burnFrom_write_shape : burnFromEntry.effects[32]? = some burnFromWrite := by
  unfold burnFromEntry burnFromWrite escrowPath
  with_unfolding_all rfl

private theorem field_count {ctx : EvalContext} {env : EvalEnv}
    {fields : List LedgerFieldExpr} {leaves : List Value}
    (evaluated : fields.mapM ((mint_semantics_helper% evalLedgerField) ctx env) = .ok leaves) :
    leaves.length = fields.length := by
  induction fields generalizing leaves with
  | nil => cases evaluated; rfl
  | cons head rest ih =>
    rw [List.mapM_cons] at evaluated
    obtain ⟨_, _, tail⟩ := bind_ok evaluated
    obtain ⟨_, run, complete⟩ := bind_ok tail
    cases complete
    exact congrArg Nat.succ (ih run)

private theorem updated_key {key : List Nat} {value : LedgerValue}
    {entries : List (Value × LedgerValue)} :
    (updateAssoc (.bytes 32 key) value entries).lookup (.bytes 32 key) = some value := by
  have same : (Value.bytes 32 key == Value.bytes 32 key) = Bool.true := by
    change (32 == 32 && key == key) = Bool.true
    simp
  rw [updateAssoc, List.lookup_cons, same]

private theorem written_escrow {root updated payload : LedgerValue} {owner spender : List Nat}
    (written : (mint_semantics_helper% treeSet) root [.bytes 32 owner, .bytes 32 spender]
      payload = some updated) :
    ∃ owners spenders, updated = .map owners ∧
      owners.lookup (.bytes 32 owner) = some (.map spenders) ∧
      spenders.lookup (.bytes 32 spender) = some payload := by
  cases root <;> try (cases written; done)
  rename_i entries
  change ((entries.lookup (.bytes 32 owner)).bind fun child =>
    ((mint_semantics_helper% treeSet) child [.bytes 32 spender] payload).bind fun changed =>
      some (.map (updateAssoc (.bytes 32 owner) changed entries))) = some updated at written
  cases found : entries.lookup (.bytes 32 owner) with
  | none => rw [found] at written; contradiction
  | some child =>
    rw [found] at written
    cases child <;> cases written
    exact ⟨_, _, rfl, updated_key, updated_key⟩

/-- The source write updates the exact owner and spender path. Its first four
fields hold the spender points. The next four hold the owner points. -/
theorem burnFrom_write_escrow (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (one two : Nat × Nat)
    (ownerAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (x1 : env.lookup "result.nextSpenderC1X" = some (.native one.1))
    (y1 : env.lookup "result.nextSpenderC1Y" = some (.native one.2))
    (x2 : env.lookup "result.nextSpenderC2X" = some (.native two.1))
    (y2 : env.lookup "result.nextSpenderC2Y" = some (.native two.2))
    (run : runEffectWithEnv ctx burnFromWrite env state = .ok (env', next)) :
    SpenderEscrow next owner spender one two ∧
    ∀ first second : Nat × Nat,
      env.lookup "result.nextOwnerC1X" = some (.native first.1) →
      env.lookup "result.nextOwnerC1Y" = some (.native first.2) →
      env.lookup "result.nextOwnerC2X" = some (.native second.1) →
      env.lookup "result.nextOwnerC2Y" = some (.native second.2) →
      OwnerEscrow next owner spender first second := by
  dsimp only [burnFromWrite, runEffectWithEnv] at run
  mint_peel_success run
  rename_i path evaluated
  have selected := escrow_path_eval ownerAt spenderAt evaluated
  subst path
  mint_peel_success run
  rename_i leaves fields
  obtain ⟨_, rfl, fields1⟩ := mint_native_cons _ _ _ _ _ _ x1 fields
  obtain ⟨_, rfl, fields2⟩ := mint_native_cons _ _ _ _ _ _ y1 fields1
  obtain ⟨_, rfl, fields3⟩ := mint_native_cons _ _ _ _ _ _ x2 fields2
  obtain ⟨tail, rfl, fields4⟩ := mint_native_cons _ _ _ _ _ _ y2 fields3
  split at run <;> try contradiction
  split at run <;> try contradiction
  rename_i updated written
  obtain ⟨owners, spenders, rfl, ownerLookup, escrowLookup⟩ := written_escrow written
  cases run
  refine ⟨⟨owners, spenders, tail, List.lookup_cons_self, ownerLookup, escrowLookup,
    field_count fields4⟩, ?_⟩
  intro first second a b c d
  obtain ⟨_, rfl, fields5⟩ := mint_native_cons _ _ _ _ _ _ a fields4
  obtain ⟨_, rfl, fields6⟩ := mint_native_cons _ _ _ _ _ _ b fields5
  obtain ⟨_, rfl, fields7⟩ := mint_native_cons _ _ _ _ _ _ c fields6
  obtain ⟨memo, rfl, fields8⟩ := mint_native_cons _ _ _ _ _ _ d fields7
  exact ⟨owners, spenders, [.native one.1, .native one.2, .native two.1, .native two.2],
    memo, List.lookup_cons_self, ownerLookup, escrowLookup, rfl, field_count fields8⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
