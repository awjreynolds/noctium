import proofs.ConfidentialTokenMintRustScalar

namespace OpenZeppelinPort.ConfidentialTokenMintOracleStep

open Noctium ConfidentialTokenMintRelation ConfidentialTokenMintProcessorTyped
open ConfidentialTokenMintRustScalar

/-- Successful oracle answers in the first context carry over to the second.
Unanswered queries impose no obligations. -/
structure Extends (a b : EvalContext) : Prop where
  valid : ∀ p, (a.jubjub.pointValid p).isOk = _root_.Bool.true →
    (b.jubjub.pointValid p).isOk = _root_.Bool.true
  coordinates : ∀ x y p, (a.jubjub.fromCoordinates x y).toOption = some p →
    (b.jubjub.fromCoordinates x y).toOption = some p
  generator : ∀ n p, (a.jubjub.mulGenerator n).toOption = some p →
    (b.jubjub.mulGenerator n).toOption = some p
  mul : ∀ p n result, (a.jubjub.mul p n).toOption = some result →
    (b.jubjub.mul p n).toOption = some result
  add : ∀ p q result, (a.jubjub.add p q).toOption = some result →
    (b.jubjub.add p q).toOption = some result
  hash : ∀ bytes digest, (a.persistentHash32 bytes).toOption = some digest →
    (b.persistentHash32 bytes).toOption = some digest

private theorem valid_extends {a b : EvalContext} (ext : Extends a b) {p : Nat × Nat}
    (ok : validPoint a p = _root_.Bool.true) : validPoint b p = _root_.Bool.true := by
  obtain ⟨range, accepted⟩ := Bool.and_eq_true_iff.mp ok
  exact Bool.and_eq_true_iff.mpr ⟨range, ext.valid p accepted⟩

private theorem store_extends {a b : EvalContext} (ext : Extends a b)
    {s next : TypedState} {p : Nat × Nat} {dst : String}
    (ok : (if validPoint a p then putPoint s dst p else none) = some next) :
    (if validPoint b p then putPoint s dst p else none) = some next := by
  split at ok <;> try contradiction
  rw [ite_eq_left (valid_extends ext (by assumption))]
  exact ok

/-- Each successful insertion step uses only positive answers from its
evaluation context. An extension therefore produces the same successor. -/
theorem fieldStep_extends {a b : EvalContext} {s next : TypedState} {row : Row}
    (ext : Extends a b) (ok : fieldStep .insert a s row = some next) :
    fieldStep .insert b s row = some next := by
  cases row with
  | scalar instruction => cases instruction <;> exact ok
  | fromCoordinates x y dst =>
    obtain ⟨u, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v, right, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨p, converted, stored⟩ := Option.bind_eq_some_iff.mp rest
    refine Option.bind_eq_some_iff.mpr ⟨u, left, Option.bind_eq_some_iff.mpr
      ⟨v, right, Option.bind_eq_some_iff.mpr ⟨p, ext.coordinates _ _ _ converted, ?_⟩⟩⟩
    split at stored <;> try contradiction
    rw [ite_eq_left (by assumption)]
    exact store_extends ext stored
  | intoCoordinates source x y =>
    obtain ⟨p, found, stored⟩ := Option.bind_eq_some_iff.mp ok
    refine Option.bind_eq_some_iff.mpr ⟨p, found, ?_⟩
    cases valid : validPoint a p with
    | «false» => simp [valid] at stored
    | «true» => simpa only [valid, valid_extends ext valid] using stored
  | mulGenerator source dst =>
    obtain ⟨n, found, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨p, generated, stored⟩ := Option.bind_eq_some_iff.mp rest
    exact Option.bind_eq_some_iff.mpr ⟨n, found, Option.bind_eq_some_iff.mpr
      ⟨p, ext.generator _ _ generated, store_extends ext stored⟩⟩
  | pointMul source exponentName dst =>
    obtain ⟨p, point, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨n, exponent, action⟩ := Option.bind_eq_some_iff.mp rest
    refine Option.bind_eq_some_iff.mpr ⟨p, point, Option.bind_eq_some_iff.mpr ⟨n, exponent, ?_⟩⟩
    cases valid : validPoint a p with
    | «false» => simp [valid] at action
    | «true» =>
      simp only [valid, valid_extends ext valid, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at action ⊢
      obtain ⟨q, product, stored⟩ := Option.bind_eq_some_iff.mp action
      exact Option.bind_eq_some_iff.mpr ⟨q, ext.mul _ _ _ product, store_extends ext stored⟩
  | pointAdd x y dst =>
    obtain ⟨p, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨q, right, action⟩ := Option.bind_eq_some_iff.mp rest
    refine Option.bind_eq_some_iff.mpr ⟨p, left, Option.bind_eq_some_iff.mpr ⟨q, right, ?_⟩⟩
    cases vp : validPoint a p <;> cases vq : validPoint a q <;> simp [vp, vq] at action
    simp only [valid_extends ext vp, valid_extends ext vq, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    obtain ⟨result, sum, stored⟩ := Option.bind_eq_some_iff.mp action
    exact Option.bind_eq_some_iff.mpr ⟨result, ext.add _ _ _ sum, store_extends ext stored⟩
  | persistentHash alignment inputs dst =>
    obtain ⟨values, found, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨bytes, prepared, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨digest, hashed, stored⟩ := Option.bind_eq_some_iff.mp rest
    exact Option.bind_eq_some_iff.mpr ⟨values, found, Option.bind_eq_some_iff.mpr
      ⟨bytes, prepared, Option.bind_eq_some_iff.mpr ⟨digest, ext.hash _ _ hashed, stored⟩⟩⟩
  | _ => exact ok

end OpenZeppelinPort.ConfidentialTokenMintOracleStep
