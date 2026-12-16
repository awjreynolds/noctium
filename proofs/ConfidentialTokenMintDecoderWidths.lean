import proofs.ConfidentialTokenMintBitProcessor

/-! Recover width bounds from the original native JSON guards. Mint rejects
Copy before delegating to the scalar decoder. Its other custom operations
do not carry bit widths. -/
namespace OpenZeppelinPort.ConfidentialTokenMintDecoderWidths

open Noctium Noctium.Verification NativeRelation NativeRelationJson
open ConfidentialTokenMintRelation
open Lean (Json)

private theorem bind_ok {α β : Type} {a : Except String α} {f : α → Except String β} {b : β}
    (ok : (a >>= f) = .ok b) : ∃ x, a = .ok x ∧ f x = .ok b := by
  cases a with
  | error => contradiction
  | ok x => exact ⟨x, rfl, ok⟩

def valid : Instruction → Prop
  | .bits _ w | .lessThan _ _ w _ => 0 < w ∧ w ≤ ScalarPolicy.maxBits
  | _ => True

private theorem width_ok {w : Nat} {u : Unit}
    (ok : ensure (decide (0 < w) && decide (w ≤ ScalarPolicy.maxBits))
      "unsupported native bit width" = .ok u) : 0 < w ∧ w ≤ ScalarPolicy.maxBits := by
  unfold ensure at ok
  split at ok <;> try contradiction
  rename_i h
  simpa using h

theorem instruction {json : Json} {inst : Instruction}
    (notCopy : stringField json "op" ≠ .ok "copy")
    (ok : decodeInstruction json = .ok inst) : valid inst := by
  unfold decodeInstruction at ok
  obtain ⟨op, code, body⟩ := bind_ok ok
  clear ok
  split at body
  all_goals
    repeat' first | obtain ⟨_, _, body⟩ := bind_ok body | split at body
  all_goals first | contradiction | cases body; first | trivial | exact width_ok (by assumption)

open ConfidentialTokenMintBitProcessor

private theorem scalar_width {ctx : Context} {inst : Instruction} {row : Row}
    (good : valid inst) (ok : scalarRow ctx inst = .ok row) :
    supported row = _root_.Bool.true := by
  unfold scalarRow at ok
  dsimp only at ok
  split at ok
  all_goals
    repeat' first | obtain ⟨_, _, ok⟩ := bind_ok ok | split at ok
  all_goals first | contradiction | cases ok; first | rfl | exact decide_eq_true good

theorem parsed_width {ctx : Context} {json : Json} {row : Row}
    (ok : parseRow ctx json = .ok row) : supported row = _root_.Bool.true := by
  unfold parseRow at ok
  obtain ⟨op, code, body⟩ := bind_ok ok
  clear ok
  split at body
  all_goals
    repeat' first | obtain ⟨_, _, body⟩ := bind_ok body | split at body
  all_goals first
    | contradiction
    | cases body; rfl
    | rename_i arr _
      cases arr with
      | mk items =>
        cases items with
        | nil => contradiction
        | cons x xs =>
          cases xs with
          | nil =>
            obtain ⟨_, _, done⟩ := bind_ok body
            cases done
            rfl
          | cons => contradiction
    | apply scalar_width _ body
      apply instruction _ (by assumption)
      rw [code]
      simp_all

end OpenZeppelinPort.ConfidentialTokenMintDecoderWidths
