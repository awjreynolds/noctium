import proofs.ConfidentialTokenMintNativeMeaning

namespace OpenZeppelinPort.ConfidentialTokenMintAssignment

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning

private instance {α : Type} [DecidableEq α] (r : Except String α) (a : α) :
    Decidable (r = .ok a) := by
  cases r with
  | error => exact isFalse (by intro h; contradiction)
  | ok b =>
    exact if eq : b = a then isTrue (by rw [eq]) else isFalse (by intro h; cases h; contradiction)

private instance (hash : Hash) (w : Assignment) (i : Instruction) :
    Decidable (i.Holds hash w) := by
  cases i <;> unfold Instruction.Holds <;> infer_instance

private instance (ctx : EvalContext) (p : Nat × Nat) : Decidable (ValidPoint ctx p) := by
  unfold ValidPoint
  infer_instance

private instance (d : List Nat) : Decidable (ValidDigest d) := by
  unfold ValidDigest
  infer_instance

/-- The persistent hash preimage is uniquely determined by the operand list. -/
private instance (pre : Option (List Nat)) (ctx : EvalContext) (digest : List Nat) :
    Decidable (∃ bytes, pre = some bytes ∧
      ctx.persistentHash32 bytes = .ok digest ∧ ValidDigest digest) := by
  cases pre with
  | none => exact isFalse (by rintro ⟨_, h, _⟩; contradiction)
  | some bs =>
    exact if h : ctx.persistentHash32 bs = .ok digest ∧ ValidDigest digest then
      isTrue ⟨bs, rfl, h⟩ else isFalse (by rintro ⟨_, eq, valid⟩; cases eq; exact h valid)

instance (ctx : EvalContext) (hash : Hash) (w : Witness) (row : Row) :
    Decidable (Holds ctx hash w row) := by
  cases row <;> unfold Holds <;> dsimp only <;> infer_instance

/-- Independent of witness construction. Check every row and all four external
interfaces, including group boundaries and the exact two input tapes. -/
def validAssignment (ctx : EvalContext) (hash : Hash) (p : MintProgram) (w : Witness)
    (args : List Scalar) (streams : InputStreams) (groups : List (List Scalar)) : _root_.Bool :=
  decide (ctx.modulus = Field.modulus) &&
  p.rows.all (fun row => decide (Holds ctx hash w row)) &&
  decide (p.arguments.map w.native = args) &&
  decide ((inputNames p.rows .public).map w.native = streams.publicValues) &&
  decide ((inputNames p.rows .private).map w.native = streams.privateValues) &&
  decide (p.rows.filterMap (impactFields w.native) = groups)

theorem validAssignment_iff (ctx : EvalContext) (hash : Hash) (p : MintProgram) (w : Witness)
    (args : List Scalar) (streams : InputStreams) (groups : List (List Scalar)) :
    validAssignment ctx hash p w args streams groups = Bool.true ↔
    Satisfies ctx hash p w args streams groups := by
  simp only [validAssignment, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨m, rows⟩, a⟩, pub⟩, priv⟩, g⟩
    exact ⟨m, rows, a, pub, priv, g⟩
  · rintro ⟨m, rows, a, pub, priv, g⟩
    exact ⟨⟨⟨⟨⟨m, rows⟩, a⟩, pub⟩, priv⟩, g⟩

end OpenZeppelinPort.ConfidentialTokenMintAssignment
