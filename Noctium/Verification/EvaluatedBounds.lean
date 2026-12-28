import Noctium.Field
import Noctium.Semantics

namespace Noctium.Verification.EvaluatedBounds

theorem bind_ok {first : Except ε α} {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔ ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

def Fits : (ty : Ty) → ty.Denote → Prop
  | .native, value => value < Field.modulus
  | .uint maximum, value =>
    maximum ≤ ScalarPolicy.maxUint ∧ value ≤ maximum ∧ value < Field.modulus
  | .bytes length, value => value.length = length ∧ ∀ byte ∈ value, byte ≤ 255
  | .jubjubPoint, value => value.1 < Field.modulus ∧ value.2 < Field.modulus
  | .bool, _ | .opaqueBytes, _ | .opaqueString, _ | .jubjubScalar, _ | .foreign _, _ => True

private theorem pure_ok {value result : α} :
    (pure value : Except ε α) = .ok result ↔ value = result :=
  ⟨Except.ok.inj, congrArg _⟩

private theorem throw_ok {message : ε} {result : α} :
    (throw message : Except ε α) = .ok result ↔ False :=
  ⟨nofun, False.elim⟩

private theorem error_ok {message : ε} {result : α} :
    (Except.error message : Except ε α) = .ok result ↔ False :=
  ⟨nofun, False.elim⟩

private theorem ite_ok {p : Prop} [Decidable p] {first second : Except ε α} {result : α} :
    (if p then first else second) = .ok result ↔
      (p ∧ first = .ok result) ∨ (¬p ∧ second = .ok result) := by
  split <;> simp_all

private theorem guard_ok {p : Prop} [Decidable p] {message : ε} {stopped : β → Except ε α}
    {next : Except ε α} {result : α}
    (same : (if p then (throw message : Except ε β) >>= stopped else next) = .ok result) :
    next = .ok result := by
  split at same
  · cases same
  · exact same

private theorem unless_ok {p : Prop} [Decidable p] {message : ε} {stopped : β → Except ε α}
    {next : Except ε α} {result : α}
    (same : (if p then next else (throw message : Except ε β) >>= stopped) = .ok result) :
    next = .ok result := by
  split at same
  · exact same
  · cases same

macro "skip_checks" same:ident " then " finish:term : tactic =>
  `(tactic| repeat first
    | exact $finish $same
    | replace $same := guard_ok $same
    | replace $same := unless_ok $same
    | replace $same := (bind_ok.mp $same).choose_spec.2)

private theorem modulus_pos : 0 < Field.modulus := by decide

private theorem canonical_fits {ctx : EvalContext} (modulus : ctx.modulus = Field.modulus) {ty : Ty}
    {value : ty.Denote}
    (canonical : (match ty, value with
      | .native, value => decide (value < ctx.modulus)
      | .bool, _ => true
      | .uint maximum, value => maximum ≤ ScalarPolicy.maxUint && value ≤ maximum && value < ctx.modulus
      | .bytes length, value => value.length == length && value.all (· ≤ 255)
      | .opaqueBytes, value => value.length ≤ maxOpaqueBytesLength && value.all (· ≤ 255)
      | .opaqueString, value => value.utf8ByteSize ≤ maxOpaqueStringBytes &&
          (value.toUTF8.data.isEmpty || value.toUTF8.data.back! != 0)
      | .jubjubScalar, value => decide (value < Jubjub.scalarOrder)
      | .jubjubPoint, value => value.1 < ctx.modulus && value.2 < ctx.modulus &&
          (ctx.jubjub.pointValid value).isOk
      | .foreign kind, value => kind.canonical value) = true) : Fits ty value := by
  cases ty <;> simp_all [Fits]

private theorem cast_fits {ctx : EvalContext} (modulus : ctx.modulus = Field.modulus)
    {maximum number value : Nat}
    (same : (if maximum ≤ ScalarPolicy.maxUint && number ≤ maximum && number < ctx.modulus
      then pure number else .error "scalar conversion exceeds unsigned bound" : Except String Nat) = .ok value) :
    Fits (.uint maximum) value := by
  simp only [ite_ok, pure_ok, error_ok] at same
  obtain ⟨bounds, rfl⟩ | ⟨_, no⟩ := same
  · simp_all [Fits]
  · cases no

private theorem digest_fits {preimage : List Nat} {ctx : EvalContext} {value : List Nat}
    (same : (do
      let result ← ctx.persistentHash32 preimage
      if result.length != 32 || !result.all (· ≤ 255) then
        throw "persistent-hash oracle returned a malformed Bytes32 digest"
      pure result) = .ok value) : Fits (.bytes 32) value := by
  simp only [bind_ok, ite_ok, pure_ok, throw_ok] at same
  simp_all [Fits]

private theorem checked_point {ctx : EvalContext} (modulus : ctx.modulus = Field.modulus)
    {point value : Nat × Nat}
    (same : (do
      if point.1 >= ctx.modulus || point.2 >= ctx.modulus then throw "noncanonical Jubjub coordinate"
      ctx.jubjub.pointValid point
      pure point) = .ok value) : point = value ∧ Fits .jubjubPoint value := by
  simp only [bind_ok, ite_ok, pure_ok, throw_ok] at same
  obtain ⟨_, _, no, _⟩ | ⟨bounds, _, _, rfl⟩ := same
  · cases no
  · exact ⟨rfl, by simp_all [Fits]⟩

private theorem point_fits {ctx : EvalContext} (modulus : ctx.modulus = Field.modulus)
    {point value : Nat × Nat}
    (same : (do
      if point.1 >= ctx.modulus || point.2 >= ctx.modulus then throw "noncanonical Jubjub coordinate"
      ctx.jubjub.pointValid point
      pure point) = .ok value) : Fits .jubjubPoint value :=
  (checked_point modulus same).2

theorem number_fits {ctx : EvalContext} {number value : Nat}
    (same : (if number < ctx.modulus then pure number
      else .error "noncanonical scalar conversion" : Except String Nat) = .ok value) :
    number < ctx.modulus ∧ number = value := by
  split at same
  · exact ⟨by assumption, pure_ok.mp same⟩
  · cases same

private theorem mod_fits (value : Nat) : Fits .native (value % Field.modulus) :=
  Nat.mod_lt _ modulus_pos

private theorem reverse_fits {value : List Nat} (fits : Fits (.bytes length) value) :
    Fits (.bytes length) value.reverse := by
  simpa [Fits] using fits

private theorem byte_steps_fit (step : Nat → Nat → List Nat)
    (nil : ∀ value, step value 0 = [])
    (cons : ∀ value count, step value (count + 1) = value % 256 :: step (value / 256) count)
    (value count : Nat) : Fits (.bytes count) (step value count) := by
  induction count generalizing value with
  | zero => simp [Fits, nil]
  | succ count ih =>
    have rest := ih (value / 256)
    have byte : value % 256 ≤ 255 := by omega
    rw [cons]
    exact ⟨by simp [rest.1], by simpa using ⟨byte, rest.2⟩⟩

private theorem checked_bytes_fit {length : Nat} {bytes value : List Nat}
    (same : (do
      unless bytes.length == length && bytes.all (· ≤ 255) do
        throw "foreign byte oracle returned a malformed encoding"
      pure bytes : Except String (List Nat)) = .ok value) : Fits (.bytes length) value := by
  split at same
  · cases pure_ok.mp same
    simp_all [Fits]
  · cases same

private theorem integer_bytes_fit (value length : Nat) :
    Fits (.bytes length) ((List.range length).map fun index => value / 256 ^ index % 256) := by
  constructor
  · simp
  · intro byte inside
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp inside
    omega

private theorem inverse_fits {number value modulus : Nat} (large : modulus = Field.modulus)
    (same : (do
      if modulus ≤ 2 then throw "invalid prime-field modulus for inverse"
      if number == 0 then throw "inverse of zero is undefined"
      if number ≥ modulus then throw "inverse operand is outside its prime field"
      let inverse := Nat.powMod number (modulus - 2) modulus
      if number * inverse % modulus != 1 then
        throw "prime-field inverse failed its multiplication postcondition"
      pure inverse : Except String Nat) = .ok value) : Fits .native value := by
  have last : Nat.powMod number (modulus - 2) modulus = value := by
    skip_checks same then pure_ok.mp
  rw [← last, Nat.powMod_def, large]
  exact Nat.mod_lt _ modulus_pos

private theorem eval_fits_step {ctx : EvalContext} (modulus : ctx.modulus = Field.modulus)
    {ty : Ty} {env : EvalEnv} (expression : Expr ty) {value : ty.Denote}
    (ih : ∀ {ty : Ty} {env : EvalEnv} (inner : Expr ty) {value : ty.Denote},
      sizeOf inner < sizeOf expression → inner.eval ctx env = .ok value → Fits ty value)
    (same : expression.eval ctx env = .ok value) : Fits ty value := by
  have pos := modulus_pos
  cases expression
  case uint =>
    simp only [Expr.eval, ite_ok, pure_ok, error_ok] at same
    obtain ⟨bound, rfl⟩ | ⟨_, no⟩ := same
    · exact canonical_fits modulus bound
    · cases no
  case sha256 =>
    rw [Expr.eval] at same
    skip_checks same then digest_fits
  case persistentHash32 =>
    rw [Expr.eval] at same
    skip_checks same then digest_fits
  case persistentHashVector32 =>
    rw [Expr.eval] at same
    skip_checks same then digest_fits
  case persistentHashNative =>
    rw [Expr.eval] at same
    skip_checks same then digest_fits
  case persistentHashNativeVector =>
    rw [Expr.eval] at same
    skip_checks same then digest_fits
  case persistentHashFab =>
    rw [Expr.eval] at same
    skip_checks same then digest_fits
  case persistentCommitFab =>
    rw [Expr.eval] at same
    skip_checks same then digest_fits
  case jubjubMulGenerator =>
    rw [Expr.eval] at same
    skip_checks same then (point_fits modulus)
  case jubjubMul =>
    rw [Expr.eval] at same
    skip_checks same then (point_fits modulus)
  case jubjubAdd =>
    rw [Expr.eval] at same
    skip_checks same then (point_fits modulus)
  case jubjubNeg =>
    rw [Expr.eval] at same
    skip_checks same then (point_fits modulus)
  case jubjubFromCoordinates =>
    rw [Expr.eval] at same
    skip_checks same then (point_fits modulus)
  case hashToCurve =>
    rw [Expr.eval] at same
    skip_checks same then (point_fits modulus)
  case hashToCurveFab =>
    rw [Expr.eval] at same
    skip_checks same then (point_fits modulus)
  case uadd =>
    rw [Expr.eval] at same
    skip_checks same then (cast_fits modulus)
  case usub =>
    rw [Expr.eval] at same
    skip_checks same then (cast_fits modulus)
  case umul =>
    rw [Expr.eval] at same
    skip_checks same then (cast_fits modulus)
  case ref =>
    rw [Expr.eval] at same
    split at same
    · split at same
      · split at same
        · cases same
        · next accepted =>
          cases pure_ok.mp same
          have holds : ∀ check : Bool, ¬(!check) = true → check = true := by decide
          exact canonical_fits modulus (holds _ accepted)
      · cases same
    · cases same
  case bytesAt =>
    rw [Expr.eval] at same
    obtain ⟨_, _, same⟩ := bind_ok.mp same
    split at same <;> simp only [ite_ok, pure_ok, error_ok] at same
    · obtain ⟨bound, rfl⟩ | ⟨_, ⟨_, no⟩ | ⟨_, no⟩⟩ := same
      · exact ⟨by decide, bound, Nat.lt_of_le_of_lt bound (by decide)⟩
      · cases no
      · cases no
    · obtain ⟨_, no⟩ | ⟨_, no⟩ := same <;> cases no
  case sliceBytes =>
    rw [Expr.eval] at same
    obtain ⟨bytes, inner, same⟩ := bind_ok.mp same
    have fits := ih _ (by simp; omega) inner
    simp only [bind_ok, ite_ok, pure_ok, throw_ok] at same
    obtain ⟨_, _, no, _⟩ | ⟨bounds, rfl⟩ := same
    · cases no
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at bounds
      refine ⟨by simp only [List.length_take, List.length_drop]; omega, ?_⟩
      intro byte inside
      exact fits.2 byte (List.mem_of_mem_drop (List.mem_of_mem_take inside))
  case concatBytes =>
    rw [Expr.eval] at same
    obtain ⟨left, leftOk, same⟩ := bind_ok.mp same
    obtain ⟨right, rightOk, same⟩ := bind_ok.mp same
    cases pure_ok.mp same
    have first := ih _ (by simp; omega) leftOk
    have second := ih _ (by simp; omega) rightOk
    refine ⟨by simp [first.1, second.1], ?_⟩
    intro byte inside
    exact (List.mem_append.mp inside).elim (first.2 byte) (second.2 byte)
  case toBytes32 =>
    rename_i source value
    cases source
    case native | jubjubScalar =>
      simp only [Expr.eval] at same
      obtain ⟨number, _, same⟩ := bind_ok.mp same
      cases pure_ok.mp same
      exact byte_steps_fit _ (fun _ => rfl) (fun _ _ => rfl) number 32
    case jubjubPoint =>
      simp only [Expr.eval, bind_ok, ite_ok, pure_ok, throw_ok] at same
      obtain ⟨_, _, _, _, bytes, _, ⟨_, _, no, _⟩ | ⟨bounds, rfl⟩⟩ := same
      · cases no
      · simp_all [Fits]
    all_goals simp only [Expr.eval, error_ok] at same
  case fromBytes32 =>
    cases ty
    case native =>
      simp only [Expr.eval, bind_ok, ite_ok, pure_ok, throw_ok] at same
      obtain ⟨_, _, ⟨_, _, no, _⟩ | ⟨_, rfl⟩⟩ := same
      · cases no
      · rw [modulus]; exact mod_fits _
    case jubjubPoint =>
      simp only [Expr.eval] at same
      obtain ⟨_, _, same⟩ := bind_ok.mp same
      obtain ⟨point, _, same⟩ := bind_ok.mp same
      obtain ⟨_, checked, same⟩ := bind_ok.mp same
      obtain ⟨rfl, fits⟩ := checked_point modulus checked
      obtain ⟨_, _, same⟩ := bind_ok.mp same
      replace same := guard_ok same
      cases pure_ok.mp same
      exact fits
    case jubjubScalar => trivial
    all_goals simp only [Expr.eval, error_ok] at same
  case fromBytes =>
    cases ty
    case native =>
      simp only [Expr.eval, bind_ok, ite_ok, pure_ok, throw_ok] at same
      grind [Fits, Nat.mod_lt]
    case jubjubScalar => trivial
    all_goals simp only [Expr.eval, error_ok] at same
  case jubjubCoordinate =>
    rw [Expr.eval] at same
    obtain ⟨⟨x, y⟩, inner, same⟩ := bind_ok.mp same
    have fits := ih _ (by simp; omega) inner
    simp only at same
    split at same
    · cases pure_ok.mp same; exact fits.1
    · cases pure_ok.mp same; exact fits.2
    · cases same
  case foreignEncodedField =>
    rw [Expr.eval] at same
    obtain ⟨_, _, same⟩ := bind_ok.mp same
    obtain ⟨_, _, same⟩ := bind_ok.mp same
    split at same
    · simp only [ite_ok, pure_ok, throw_ok] at same
      obtain ⟨bound, rfl⟩ | ⟨_, no⟩ := same
      · simpa [Fits, modulus] using bound
      · cases no
    · cases same
  case foreignToBytes =>
    rename_i kind value
    rw [Expr.eval] at same
    obtain ⟨number, _, same⟩ := bind_ok.mp same
    cases kind
    case base | scalar =>
      replace same := unless_ok same
      cases pure_ok.mp same
      exact integer_bytes_fit number 32
    case point curve =>
      obtain ⟨_, _, same⟩ := bind_ok.mp same
      obtain ⟨bytes, _, same⟩ := bind_ok.mp same
      exact checked_bytes_fit same
  case inv =>
    cases ty
    case native =>
      simp only [Expr.eval] at same
      obtain ⟨_, _, same⟩ := bind_ok.mp same
      exact inverse_fits modulus same
    case jubjubScalar => trivial
    all_goals simp only [Expr.eval, error_ok] at same
  case cast =>
    rw [Expr.eval] at same
    replace same := guard_ok same
    obtain ⟨_, _, same⟩ := bind_ok.mp same
    obtain ⟨number, _, same⟩ := bind_ok.mp same
    cases ty
    case native =>
      obtain ⟨bound, rfl⟩ := number_fits same
      simpa [Fits, modulus] using bound
    case uint => exact cast_fits modulus same
    case bytes => cases same
    case jubjubPoint => cases same
    all_goals trivial
  all_goals first
    | trivial
    | (simp only [Expr.eval, bind_ok, ite_ok, pure_ok, throw_ok, error_ok, modulus] at same
       grind [Fits, Nat.mod_lt])

theorem eval_fits {ctx : EvalContext} (modulus : ctx.modulus = Field.modulus) {ty : Ty}
    {env : EvalEnv} (expression : Expr ty) {value : ty.Denote}
    (same : expression.eval ctx env = .ok value) : Fits ty value :=
  eval_fits_step modulus expression
    (by intro ty env inner value _ same; exact eval_fits modulus inner same) same
termination_by sizeOf expression

end Noctium.Verification.EvaluatedBounds
