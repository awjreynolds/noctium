import proofs.ConfidentialTokenMintWireStep

namespace OpenZeppelinPort.ConfidentialTokenMintVMValues

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorTyped
open ConfidentialTokenMintTaggedMemory (emptyAux)

/-- Every occupied point and digest slot holds a checked oracle result. -/
structure Good (ctx : EvalContext) (s : TypedState) : Prop where
  point : ∀ k p, s.point k = some p → validPoint ctx p = _root_.Bool.true
  digest : ∀ k d, s.digest k = some d → validDigest d = _root_.Bool.true

theorem initial {ctx : EvalContext} {s : TypedState} (empty : ∀ k, emptyAux s k) :
    Good ctx s := by
  constructor
  · intro k p found
    rw [(empty k).2.1] at found
    contradiction
  · intro k d found
    rw [(empty k).2.2] at found
    contradiction

private theorem insert_valid {α : Type} {check : α → _root_.Bool}
    {memory : String → Option α} {value : α} {name : String}
    (prior : ∀ k x, memory k = some x → check x = _root_.Bool.true)
    (valid : check value = _root_.Bool.true) :
    ∀ k x, (if k = name then some value else memory k) = some x →
      check x = _root_.Bool.true := by
  intro k x found
  split at found
  · cases found
    exact valid
  · exact prior k x found

private theorem put_point {ctx : EvalContext} {s next : TypedState}
    {dst : String} {p : Nat × Nat} (good : Good ctx s)
    (ok : (if validPoint ctx p then putPoint s dst p else none) = some next) :
    Good ctx next := by
  split at ok <;> try contradiction
  rename_i valid
  unfold putPoint at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨insert_valid good.point valid, good.digest⟩

private theorem put_field {ctx : EvalContext} {s next : TypedState}
    {dst : String} {v : Scalar} (good : Good ctx s)
    (ok : putNative s dst v = some next) : Good ctx next := by
  obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp ok
  cases stored
  exact ⟨good.point, good.digest⟩

/-- Accepted rows check new points and digests before writing them. All
other writes leave both lanes unchanged. -/
theorem preserved {ctx : EvalContext} {s next : TypedState} {row : Row}
    (good : Good ctx s) (ok : stepTyped ctx s row = some next) : Good ctx next := by
  cases row with
  | scalar | guardedImpact =>
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp ok
    cases stored
    exact ⟨good.point, good.digest⟩
  | intoCoordinates | bytesIntoNatives =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest <;> try contradiction
    obtain ⟨_, first, second⟩ := Option.bind_eq_some_iff.mp rest
    exact put_field (put_field good first) second
  | encode =>
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp ok
    exact put_field good stored
  | scalarFromNative =>
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp ok
    unfold putExponent at stored
    split at stored <;> try contradiction
    cases stored
    exact ⟨good.point, good.digest⟩
  | persistentHash =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    split at stored <;> try contradiction
    rename_i valid
    unfold putDigest at stored
    split at stored <;> try contradiction
    cases stored
    exact ⟨good.point, insert_valid good.digest valid⟩
  | mulGenerator =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    exact put_point good stored
  | fromCoordinates =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    split at stored <;> try contradiction
    exact put_point good stored
  | pointMul | pointAdd =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest <;> try contradiction
    obtain ⟨_, _, stored⟩ := Option.bind_eq_some_iff.mp rest
    exact put_point good stored

end OpenZeppelinPort.ConfidentialTokenMintVMValues
