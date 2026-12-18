import proofs.SDKPairCallerOperation

/-! Invert the two public route limbs and four private caller fields from
arbitrary decoded tapes. Uniqueness uses the tapes, never hash injectivity.
The public transcript alone need not determine the private request. -/
namespace Noctium.SDKPairCallerReconstruction

open Lean Verification NativeRelation SDKPairComposition SDKPairCallerVerification
open SDKPairCallerRelation (Valid groups streams)
open SDKPairCallerImpact (high low recover encoding Matches trace)

private def octets : Nat → Nat → List Nat
  | _, 0 => []
  | n, k+1 => n % 256 :: octets (n / 256) k

private theorem octets_spec (n k : Nat) (small : n < 256 ^ k) :
    (octets n k).length = k ∧ (∀ b ∈ octets n k, b ≤ 255) ∧
    NativeRelationJson.littleEndianValue (octets n k) = n := by
  induction k generalizing n with
  | zero =>
    have eq : n = 0 := by simpa using small
    subst n
    exact ⟨rfl, by simp [octets], rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ] at small
    obtain ⟨len, bound, value⟩ := ih (n / 256) ((Nat.div_lt_iff_lt_mul (by decide)).mpr small)
    rw [octets, List.length_cons, List.forall_mem_cons, NativeRelationJson.littleEndianValue]
    exact ⟨congrArg Nat.succ len, ⟨by omega, bound⟩, by rw [value, Nat.mod_add_div]⟩

/-- The opposite direction to encoding. All pairs in the native range
describe a canonical address, including zero and the maximal 248-bit limb. -/
theorem route_inverse (hi lo : Scalar) (h : hi.val < 256) (l : lo.val < 2 ^ 248) :
    Address (recover hi lo) ∧ high (recover hi lo) = hi ∧ low (recover hi lo) = lo := by
  obtain ⟨len, bound, value⟩ := octets_spec lo.val 31 l
  let route := octets lo.val 31 ++ [hi.val]
  have valid : Address route := by
    refine ⟨by simp [route, len], ?_⟩
    unfold route
    rw [List.forall_mem_append]
    exact ⟨bound, by simp [Nat.le_of_lt_succ h]⟩
  have top : high route = hi := by
    apply Fin.ext
    unfold high route
    rw [List.getElem?_append_right (Nat.le_of_eq len), len]
    exact scalar_no_wrap _ hi.isLt
  have rest : low route = lo := by
    apply Fin.ext
    unfold low route
    rw [List.take_left' len, value]
    exact scalar_no_wrap _ lo.isLt
  have back := (encoding valid).2.2
  rw [top, rest] at back
  rw [back]
  exact ⟨valid, top, rest⟩

def encode (route : List Nat) (f : Forward) : InputStreams :=
  ⟨[high route, low route], privateFields f⟩

private def forward (opening amount flag expected hi lo : Scalar)
    (h : Valid amount flag expected hi lo) : Forward :=
  ⟨opening, ⟨⟨amount.val, h.1⟩, decide (flag = one)⟩, ⟨expected.val, h.2.2.1⟩⟩

private instance (a b c d e : Scalar) : Decidable (Valid a b c d e) := by
  unfold Valid
  infer_instance

def decodeInputs (raw : InputStreams) : Option (List Nat × Forward) :=
  match raw.publicValues, raw.privateValues with
  | [hi, lo], [opening, amount, flag, expected] =>
    if h : Valid amount flag expected hi lo then
      some (recover hi lo, forward opening amount flag expected hi lo h)
    else none
  | _, _ => none

theorem decode_encode (route : List Nat) (ok : Address route) (f : Forward) :
    decodeInputs (encode route f) = some (route, f) := by
  obtain ⟨hi, lo, back⟩ := encoding (bytes := route) ok
  have flag : bit f.request.okay = zero ∨ bit f.request.okay = one := by
    cases f.request.okay <;> simp [bit]
  have valid : Valid (embed f.request.amount) (bit f.request.okay) (embed f.expected)
      (high route) (low route) := ⟨f.request.amount.isLt, flag, f.expected.isLt, hi, lo⟩
  simp only [decodeInputs, encode, privateFields, dite_eq_left valid, back]
  have flagEq : decide (bit f.request.okay = one) = f.request.okay := by
    cases f.request.okay <;> decide
  simp [forward, flagEq, embed]

private theorem fields (opening amount flag expected hi lo : Scalar)
    (h : Valid amount flag expected hi lo) :
    privateFields (forward opening amount flag expected hi lo h) =
      [opening, amount, flag, expected] := by
  have eq : bit (decide (flag = one)) = flag := by
    rcases h.2.1 with rfl | rfl <;> decide
  simp [privateFields, forward, eq, embed]

theorem decode_iff (raw : InputStreams) (route : List Nat) (f : Forward) :
    decodeInputs raw = some (route, f) ↔ Address route ∧ raw = encode route f := by
  constructor
  · unfold decodeInputs
    split
    · rename_i hi lo opening amount flag expected pub priv
      split
      · rename_i valid
        intro ok
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        obtain ⟨canonical, top, rest⟩ := route_inverse hi lo valid.2.2.2.1 valid.2.2.2.2
        refine ⟨canonical, ?_⟩
        rw [encode, top, rest, fields, ← pub, ← priv]
      · simp
    · simp
  · rintro ⟨ok, rfl⟩
    exact decode_encode route ok f

/-- No assumed address, field widths, tape lengths or typed source request. -/
def RawAccepted (call : Json) (hash : Hash) (raw : InputStreams) (view : List (List Scalar)) : Prop :=
  ∃ p w, NativeRelationJson.decode call = .ok p ∧ CircuitSatisfies hash p raw w view

def expectedView (hash : Hash) (route : List Nat) (f : Forward) :=
  groups (high route) (low route) (hash (privateFields f))

theorem accepted_raw_iff {call : Json} (checked : SDKPairCallerRelation.checked call = Bool.true)
    (hash : Hash) (raw : InputStreams) (view : List (List Scalar)) :
    RawAccepted call hash raw view ↔
      ∃ route f, decodeInputs raw = some (route, f) ∧ view = expectedView hash route f := by
  have decoded := SDKPairCallerRelation.decode_checked checked
  constructor
  · rintro ⟨p, w, eq, sat⟩
    rw [decoded] at eq
    cases eq
    obtain ⟨opening, amount, flag, expected, hi, lo, rfl, valid, out⟩ :=
      (SDKPairCallerRelation.accepted_iff hash raw view).mp ⟨w, sat⟩
    obtain ⟨_, top, rest⟩ := route_inverse hi lo valid.2.2.2.1 valid.2.2.2.2
    refine ⟨recover hi lo, forward opening amount flag expected hi lo valid, ?_, ?_⟩
    · simp only [decodeInputs, streams, dite_eq_left valid]
    · rw [expectedView, top, rest, fields, out]
  · rintro ⟨route, f, ok, rfl⟩
    obtain ⟨addr, rfl⟩ := (decode_iff raw route f).mp ok
    obtain ⟨hi, lo, _⟩ := encoding (bytes := route) addr
    have flag : bit f.request.okay = zero ∨ bit f.request.okay = one := by
      cases f.request.okay <;> simp [bit]
    obtain ⟨w, sat⟩ := SDKPairCallerRelation.complete hash f.opening (embed f.request.amount)
      (bit f.request.okay) (embed f.expected) (high route) (low route)
      ⟨f.request.amount.isLt, flag, f.expected.isLt, hi, lo⟩
    exact ⟨_, w, decoded, sat⟩

def checkInputs (hash : Hash) (raw : InputStreams) (view : List (List Scalar)) : _root_.Bool :=
  match decodeInputs raw with
  | some (route, f) => decide (view = expectedView hash route f)
  | none => Bool.false

theorem checkInputs_iff {call : Json} (checked : SDKPairCallerRelation.checked call = Bool.true)
    (hash : Hash) (raw : InputStreams) (view : List (List Scalar)) :
    checkInputs hash raw view = Bool.true ↔ RawAccepted call hash raw view := by
  rw [accepted_raw_iff checked, checkInputs]
  cases decoded : decodeInputs raw with
  | none => simp
  | some pair =>
    obtain ⟨route, f⟩ := pair
    simp [and_assoc]

/-- Both tapes fix one typed invocation, even for a constant hash. -/
theorem unique {raw : InputStreams} {r s : List Nat} {f g : Forward}
    (left : Address r) (right : Address s) (a : raw = encode r f) (b : raw = encode s g) :
    r = s ∧ f = g := by
  have first := (decode_iff raw r f).mpr ⟨left, a⟩
  have second := (decode_iff raw s g).mpr ⟨right, b⟩
  exact Prod.mk.inj (Option.some.inj (first.symm.trans second))

/-- The decoded Impact plan and circuit agree on every public group. Source
inspection additionally needs the field modulus and oracle agreement on this
one reconstructed preimage. No dispatch, settlement or route authentication. -/
theorem reconstruct {plan call : Json} (matched : Matches plan)
    (checked : SDKPairCallerRelation.checked call = Bool.true)
    {hash : Hash} {raw : InputStreams} {view : List (List Scalar)}
    (sat : RawAccepted call hash raw view) :
    ∃ route f, Address route ∧ raw = encode route f ∧
      (∀ other g, Address other → raw = encode other g → route = other ∧ f = g) ∧
      SDKPairCallerImpact.evaluatePlan plan hash route f.opening (embed f.request.amount)
        (bit f.request.okay) (embed f.expected) = some view ∧
      Inspected plan call hash route f (trace route (hash (privateFields f))) ∧
      ∀ ctx : EvalContext, ctx.modulus = Field.modulus → HashAgrees ctx hash f →
        SDKPairCallerVerification.evaluate ctx f route =
          .ok (route, SDKPairCallerRelation.selectorBytes, (hash (privateFields f)).val) ∧
        caller.run ctx f.env (routeState route) =
          .error "reference evaluator does not execute cross-contract claims" := by
  obtain ⟨route, f, found, rfl⟩ := (accepted_raw_iff checked hash raw view).mp sat
  obtain ⟨addr, eq⟩ := (decode_iff raw route f).mp found
  have native := (native_iff plan call matched checked hash route addr f _).mpr rfl
  refine ⟨route, f, addr, eq, fun _ _ ok same => unique addr ok eq same,
    SDKPairCallerImpact.evaluate plan matched hash route _ _ _ _, native, ?_⟩
  intro ctx modulus agrees
  have proof := soundness plan call matched checked hash ctx modulus route addr f agrees _ native
  exact ⟨proof.1, proof.2.2.2⟩

end Noctium.SDKPairCallerReconstruction
