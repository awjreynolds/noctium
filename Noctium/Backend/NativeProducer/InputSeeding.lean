import Noctium.Backend.NativeProducer.Facts

namespace Noctium.Backend.Native

open Lean

private theorem define_inputCount {state next : State} {name : String} {fact : Fact}
    (accepted : define state name fact = .ok next) : next.inputCount = state.inputCount := by
  unfold define at accepted
  rcases nBindOk.mp accepted with ⟨_, _, accepted⟩
  rcases nBindOk.mp accepted with ⟨_, _, result⟩
  dsimp only at result
  split at result
  · rcases nBindOk.mp result with ⟨_, _, final⟩
    cases final
    rfl
  · cases result
    rfl

private theorem forIn_preserves_inputCount {α : Type} {items : List α}
    {initial final : State} {step : α → State → Except String State}
    (preserves : ∀ item state next, step item state = .ok next →
      next.inputCount = state.inputCount)
    (accepted : forIn items initial (fun item state => do
      let next ← step item state
      pure (.yield next)) = .ok final) :
    final.inputCount = initial.inputCount := by
  induction items generalizing initial final with
  | nil =>
    simp only [List.forIn_nil] at accepted
    cases accepted
    rfl
  | cons head tail ih =>
    rw [List.forIn_cons] at accepted
    cases checked : step head initial with
    | error message => simp [checked, Bind.bind, Except.bind] at accepted
    | ok middle =>
      simp only [checked, bind_pure_comp] at accepted
      have headCount := preserves head initial middle checked
      have tailCount := ih (initial := middle) (final := final)
        accepted
      omega

private def seedRawInputFact (expected : Expected) (rawInput : Json) (index : Nat) :
    Except String (String × Fact) := do
  let some required := expected.rawInputs[index]? | throw "unexpected native raw call input"
  fields rawInput ["name", "type"]
  ensure (required.visibility == .«private» && !required.ty.isBytes)
    "native raw call inputs require private scalar projections"
  let name ← stringField rawInput "name"
  ensure (name == required.identifier) "native raw call input name/order mismatch"
  let valueType ← match required.ty with
    | .foreign kind => do
      ensure ((← stringField rawInput "type") == kind.nativeName) "native raw call input type mismatch"
      pure (.foreign kind : NativeValueType)
    | _ => do
      nativeType (← rawInput.getObjVal? "type")
      pure .native
  let foreignValid := isForeignType valueType
  pure (name, {
    term := .input name
    valueType
    foreignValid
    maximum := if foreignValid then 0 else Field.modulus - 1
  })

def seedRawInput (expected : Expected) (rawInput : Json) (index : Nat)
    (state : State) : Except String State := do
  let (name, fact) ← seedRawInputFact expected rawInput index
  define state name fact

/-- A successful raw header seed consumed the corresponding producer input
name at the same ordinal. -/
theorem seedRawInput_header_name {expected : Expected} {rawInput : Json}
    {index : Nat} {state next : State}
    (accepted : seedRawInput expected rawInput index state = .ok next) :
    ∃ required, expected.rawInputs[index]? = some required ∧
      stringField rawInput "name" = .ok required.identifier := by
  unfold seedRawInput at accepted
  rcases nBindOk.mp accepted with ⟨_, factAccepted, _⟩
  unfold seedRawInputFact at factAccepted
  cases requiredLookup : expected.rawInputs[index]? with
  | none => simp [requiredLookup] at factAccepted
  | some required =>
    rw [requiredLookup] at factAccepted
    simp only [nBindOk] at factAccepted
    rcases factAccepted with ⟨_, _, rest⟩
    rcases rest with ⟨_, _, rest⟩
    rcases rest with ⟨rawName, rawNameParsed, rest⟩
    rcases rest with ⟨_, nameAccepted, _⟩
    have headerName : rawName = required.identifier :=
      eq_of_beq (nEnsureOk.mp nameAccepted)
    exact ⟨required, rfl, by rw [rawNameParsed, headerName]⟩

theorem seedRawInput_native_parts {expected : Expected} {rawInput : Json}
    {index : Nat} {state next : State}
    (nativeOnly : ∀ required ∈ expected.rawInputs, required.ty.isForeign = false)
    (accepted : seedRawInput expected rawInput index state = .ok next) :
    ∃ required, expected.rawInputs[index]? = some required ∧
      required.visibility = .«private» ∧ required.ty.isBytes = false ∧
      define state required.identifier
        ({term := .input required.identifier,
          maximum := Field.modulus - 1} : Fact) = .ok next := by
  unfold seedRawInput at accepted
  simp only [nBindOk] at accepted
  rcases accepted with ⟨⟨name, fact⟩, factAccepted, defineAccepted⟩
  unfold seedRawInputFact at factAccepted
  cases requiredLookup : expected.rawInputs[index]? with
  | none => simp [requiredLookup] at factAccepted
  | some required =>
    rw [requiredLookup] at factAccepted
    simp only [nBindOk] at factAccepted
    rcases factAccepted with ⟨_, _, rest⟩
    rcases rest with ⟨_, privateAccepted, rest⟩
    rcases rest with ⟨rawName, rawNameParsed, rest⟩
    rcases rest with ⟨_, nameAccepted, typeAccepted⟩
    have requiredMember : required ∈ expected.rawInputs := by
      let headers := expected.rawInputs
      have lookup : headers[index]? = some required := by simpa [headers] using requiredLookup
      rcases List.getElem?_eq_some_iff.mp lookup with ⟨within, indexEq⟩
      have member := List.getElem_mem within
      rw [indexEq] at member
      simpa [headers] using member
    have requirementNative : required.ty.isForeign = false :=
      nativeOnly required requiredMember
    have inputIsPrivate : required.visibility = .«private» := by
      have checks := nEnsureOk.mp privateAccepted
      have privateCheck := (Bool.and_eq_true_iff.mp checks).1
      cases visibility : required.visibility with
      | «public» =>
        have unequal : (Visibility.«public» == Visibility.«private») = false := by decide
        rw [visibility, unequal] at privateCheck
        contradiction
      | «private» => rfl
    have inputIsNotBytes : required.ty.isBytes = false := by
      have checks := nEnsureOk.mp privateAccepted
      have notBytes := (Bool.and_eq_true_iff.mp checks).2
      cases isBytes : required.ty.isBytes <;> simp [isBytes] at notBytes ⊢
    have headerName : rawName = required.identifier :=
      eq_of_beq (nEnsureOk.mp nameAccepted)
    cases ty : required.ty <;> simp [Ty.isForeign, ty] at requirementNative
    all_goals
      rw [ty] at typeAccepted
      simp only [nBindOk, Pure.pure, Except.pure, Except.ok.injEq, isForeignType] at typeAccepted
      rcases typeAccepted with ⟨_, _, ⟨_, _, ⟨valueType, valueTypeEq, pairEq⟩⟩⟩
      cases valueTypeEq
      simp only [Prod.mk.injEq] at pairEq
      rcases pairEq with ⟨nameEq, factEq⟩
      have nameIsRequired : name = required.identifier := nameEq.symm.trans headerName
      have expectedFact :
          ({term := .input required.identifier, maximum := Field.modulus - 1} : Fact) = fact := by
        simpa [headerName] using factEq
      refine ⟨required, rfl, inputIsPrivate, inputIsNotBytes, ?_⟩
      have expectedFactAtName := expectedFact
      rw [← nameIsRequired] at expectedFactAtName
      rw [← nameIsRequired, expectedFactAtName]
      exact defineAccepted

private theorem seedRawInput_inputCount {expected : Expected} {rawInput : Json}
    {index : Nat} {state next : State}
    (accepted : seedRawInput expected rawInput index state = .ok next) :
    next.inputCount = state.inputCount := by
  unfold seedRawInput at accepted
  rcases nBindOk.mp accepted with ⟨_, _, defineAccepted⟩
  exact define_inputCount defineAccepted

/-- Validate and seed the raw private scalar input header before instructions. -/
def seedRawInputs (expected : Expected) (rawInputs : Array Json) : Except String State := do
  let mut state : State := {}
  for (rawInput, index) in rawInputs.toList.zipIdx do
    state ← seedRawInput expected rawInput index state
  pure state

private theorem seedRawInputs_header_names_loop {expected : Expected}
    {headers : List Json} {remaining : List InputRequirement} {offset : Nat}
    {initial final : State}
    (suffix : expected.rawInputs.drop offset = remaining)
    (sameLength : headers.length = remaining.length)
    (accepted : forIn (headers.zipIdx offset) initial
      (fun (item : Json × Nat) state => do
        let next ← seedRawInput expected item.1 item.2 state
        pure (.yield next)) = .ok final) :
    headers.mapM (fun header => stringField header "name") =
      .ok (remaining.map (·.identifier)) := by
  induction headers generalizing remaining offset initial final with
  | nil =>
    have remainingNil : remaining = [] := by
      cases remaining with
      | nil => rfl
      | cons _ _ => simp at sameLength
    rw [remainingNil]
    simp only [List.mapM_nil, List.map_nil, Pure.pure, Except.pure]
  | cons header tail ih =>
    cases remaining with
    | nil => simp at sameLength
    | cons required rest =>
      have tailLength : tail.length = rest.length := by
        simp only [List.length_cons] at sameLength
        omega
      simp only [List.zipIdx_cons] at accepted
      rw [List.forIn_cons] at accepted
      cases stepAccepted : seedRawInput expected header offset initial with
      | error message => simp [stepAccepted, Bind.bind, Except.bind] at accepted
      | ok middle =>
        simp only [stepAccepted, bind_pure_comp] at accepted
        obtain ⟨seeded, seededAt, headerName⟩ := seedRawInput_header_name stepAccepted
        have expectedAt : expected.rawInputs[offset]? = some required := by
          have headInSuffix : (expected.rawInputs.drop offset).head? = some required := by
            simp [suffix]
          simpa only [List.head?_drop] using headInSuffix
        have seededEq : seeded = required := Option.some.inj (seededAt.symm.trans expectedAt)
        subst seeded
        have suffixTail : expected.rawInputs.drop (offset + 1) = rest := by
          calc
            expected.rawInputs.drop (offset + 1) =
                (expected.rawInputs.drop offset).drop 1 := by rw [List.drop_drop]
            _ = rest := by simp [suffix]
        have tailNames := ih suffixTail tailLength accepted
        simp only [List.mapM_cons, List.map_cons, headerName, tailNames,
          Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem seedRawInputs_header_names {expected : Expected} {rawInputs : Array Json}
    {seed : State} (accepted : seedRawInputs expected rawInputs = .ok seed)
    (rawInputCount : rawInputs.size = expected.rawInputs.length) :
    rawInputs.toList.mapM (fun rawInput => stringField rawInput "name") =
      .ok (expected.rawInputs.map (·.identifier)) := by
  unfold seedRawInputs at accepted
  simp only [nBindOk] at accepted
  rcases accepted with ⟨loopState, loopAccepted, result⟩
  cases result
  have names := seedRawInputs_header_names_loop (expected := expected)
    (headers := rawInputs.toList) (remaining := expected.rawInputs) (offset := 0)
    (by simp) (by simpa using rawInputCount) loopAccepted
  simpa using names

/-- Raw input definitions preserve the Native transcript input count. -/
theorem seedRawInputs_inputCount {expected : Expected} {rawInputs : Array Json}
    {seed : State} (accepted : seedRawInputs expected rawInputs = .ok seed) :
    seed.inputCount = 0 := by
  unfold seedRawInputs at accepted
  simp only [nBindOk] at accepted
  rcases accepted with ⟨loopState, loopAccepted, result⟩
  cases result
  have preserves : ∀ (item : Json × Nat) state next,
      seedRawInput expected item.1 item.2 state = .ok next →
        next.inputCount = state.inputCount := by
    intro item state next stepAccepted
    exact seedRawInput_inputCount stepAccepted
  have count := forIn_preserves_inputCount
    (initial := ({} : State))
    (step := fun (item : Json × Nat) state => seedRawInput expected item.1 item.2 state)
    preserves loopAccepted
  simpa using count

end Noctium.Backend.Native
