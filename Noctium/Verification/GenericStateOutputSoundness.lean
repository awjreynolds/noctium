import Noctium.Verification.GenericStateCircuitParts
import Noctium.Verification.GenericStateAliases
import Noctium.Verification.ScalarCircuit
import Noctium.Verification.GenericStateAdmission

namespace Noctium.Verification.GenericStateOutputSoundness
open Backend.Native NativeRelation ScalarNormalization GenericStateCircuitParts

private theorem bind_ok {α β : Type} {first : Except ε α} {next : α → Except ε β}
    {result : β} : (first >>= next) = .ok result ↔
    ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

/-- One accepted production output-alias step evaluates the original source
expression. Its term denotes the exact typed result, and adding the fresh
alias leaves the original input environment well typed. -/
theorem appendOutput_sound (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) (inputs : Assignment)
    (types : TypeEnv) (values : EvalEnv)
    (output : Output) (frame next : OutputFrame)
    (environment : TypedEnvironment hash inputs frame.1 values types)
    (scalarType : ScalarType output.ty)
    (admission : ScalarExpression output.value)
    (valid : output.value.validate Capabilities.scalarFragment types = .ok ())
    (unused : values.lookup output.name = none)
    (accepted : appendOutput output frame = .ok next)
    (bounds : ∀ requirement ∈ next.2.1,
      ∃ value, interpret hash inputs requirement.1 = some value ∧
        value.val ≤ requirement.2)
    (assertions : ∀ term ∈ next.2.2,
      interpret hash inputs term = some one) :
    ∃ normalized value,
      normalize frame.1 output.value = .ok normalized ∧
      output.value.eval ctx values = .ok value ∧
      Canonical output.ty value ∧
      interpret hash inputs normalized.term =
        some (scalar (number scalarType value)) ∧
      next.1 = (output.name, normalized.term) :: frame.1 ∧
      TypedEnvironment hash inputs next.1 values types := by
  unfold appendOutput at accepted
  simp only [bind_ok] at accepted
  rcases accepted with ⟨normalized, normalizedAccepted, result⟩
  cases result
  have normal : normalize frame.1 output.value = .ok normalized := by
    unfold normalizeOutput at normalizedAccepted
    cases checked : normalize frame.1 output.value with
    | error message =>
      rw [checked] at normalizedAccepted
      change (Except.error {span := output.span, message := message} :
        Except Diagnostic Normalized) = .ok normalized at normalizedAccepted
      cases normalizedAccepted
    | ok found =>
      simp [checked] at normalizedAccepted
      cases normalizedAccepted
      rfl
  have requirements : Requirements hash inputs normalized := by
    constructor
    · intro requirement member
      apply bounds requirement
      simp [member]
    · intro term member
      apply assertions term
      simp [member]
  obtain ⟨value, evaluated, canonical, _, meaning⟩ :=
    normalize_sound ctx hash implementation inputs types frame.1 values
      environment output.value admission normalized valid normal requirements
  refine ⟨normalized, value, normal, evaluated, canonical, ?_, rfl, ?_⟩
  · simpa only [sourceScalar_number scalarType value] using meaning
  exact GenericStateAliases.typedEnvironment_cons_unused hash inputs frame.1
    values types output.name normalized.term environment unused

/-- A produced output becomes a typed internal binding for later state
effects. The source expression still reads the original circuit inputs. -/
theorem appendOutput_binding (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) (inputs : Assignment)
    (types : TypeEnv) (values : EvalEnv)
    (output : Output) (frame next : OutputFrame)
    (environment : TypedEnvironment hash inputs frame.1 values types)
    (scalarType : ScalarType output.ty)
    (admission : ScalarExpression output.value)
    (valid : output.value.validate Capabilities.scalarFragment types = .ok ())
    (unused : values.lookup output.name = none)
    (accepted : appendOutput output frame = .ok next)
    (bounds : ∀ requirement ∈ next.2.1,
      ∃ value, interpret hash inputs requirement.1 = some value ∧
        value.val ≤ requirement.2)
    (assertions : ∀ term ∈ next.2.2,
      interpret hash inputs term = some one) :
    ∃ value, output.value.eval ctx values = .ok value ∧
      TypedEnvironment hash inputs next.1
        ((output.name, Value.pack output.ty value) :: values)
        ((output.name, output.ty) :: types) := by
  obtain ⟨normalized, value, _, evaluated, canonical, meaning,
    aliases, _⟩ :=
    appendOutput_sound ctx hash implementation inputs types values
      output frame next environment scalarType admission valid unused accepted bounds assertions
  refine ⟨value, evaluated, ?_⟩
  rw [aliases]
  exact TypedEnvironment.cons hash inputs frame.1 values types environment
    output.name output.ty value normalized.term canonical
    (by simpa only [sourceScalar_number scalarType value] using meaning)

theorem outputFold_monotone (frame final : OutputFrame)
    (outputs : List Output) (accepted : outputFold frame outputs = .ok final) :
    (∀ requirement ∈ frame.2.1, requirement ∈ final.2.1) ∧
    (∀ term ∈ frame.2.2, term ∈ final.2.2) := by
  induction outputs generalizing frame with
  | nil =>
    simp [outputFold] at accepted
    cases accepted
    exact ⟨fun _ membership => membership, fun _ membership => membership⟩
  | cons output rest ih =>
    rw [outputFold_cons] at accepted
    change (appendOutput output frame >>= fun next => outputFold next rest) =
      .ok final at accepted
    simp only [bind_ok] at accepted
    rcases accepted with ⟨middle, first, later⟩
    have tail := ih middle later
    unfold appendOutput at first
    simp only [bind_ok] at first
    rcases first with ⟨normalized, _, result⟩
    cases result
    constructor
    · intro requirement member
      apply tail.1 requirement
      exact List.mem_append_left _ member
    · intro term member
      apply tail.2 term
      exact List.mem_append_left _ member

/-- The real output alias fold evaluates every source output in order under
the original circuit input environment. The normalizer may prepend fresh
aliases, but those aliases cannot change any existing input value. -/
theorem outputFold_sound (ctx : EvalContext) (hash : Hash)
    (implementation : HashAgreement ctx hash) (inputs : Assignment)
    (types : TypeEnv) (values : EvalEnv)
    (outputs : List Output) (frame final : OutputFrame)
    (environment : TypedEnvironment hash inputs frame.1 values types)
    (scalarTypes : ∀ output ∈ outputs, ScalarType output.ty)
    (admissions : ∀ output ∈ outputs, ScalarExpression output.value)
    (valid : ∀ output ∈ outputs,
      output.value.validate Capabilities.scalarFragment types = .ok ())
    (unused : ∀ output ∈ outputs, values.lookup output.name = none)
    (accepted : outputFold frame outputs = .ok final)
    (bounds : ∀ requirement ∈ final.2.1,
      ∃ value, interpret hash inputs requirement.1 = some value ∧
        value.val ≤ requirement.2)
    (assertions : ∀ term ∈ final.2.2,
      interpret hash inputs term = some one) :
    ∃ result, outputs.mapM (evalOutput ctx values) = .ok result ∧
      result.map Prod.fst = outputs.map (·.name) ∧
      TypedEnvironment hash inputs final.1 values types := by
  induction outputs generalizing frame with
  | nil =>
    simp [outputFold] at accepted
    cases accepted
    exact ⟨[], rfl, rfl, environment⟩
  | cons output rest ih =>
    rw [outputFold_cons] at accepted
    change (appendOutput output frame >>= fun next => outputFold next rest) =
      .ok final at accepted
    simp only [bind_ok] at accepted
    rcases accepted with ⟨middle, first, later⟩
    have monotone := outputFold_monotone middle final rest later
    obtain ⟨normalized, value, normal, evaluated, canonical, meaning,
      aliases, nextEnvironment⟩ :=
      appendOutput_sound ctx hash implementation inputs types values output frame middle
        environment (scalarTypes output (by simp)) (admissions output (by simp))
        (valid output (by simp)) (unused output (by simp)) first
        (fun requirement member => bounds requirement (monotone.1 requirement member))
        (fun term member => assertions term (monotone.2 term member))
    have restValid : ∀ item ∈ rest,
        item.value.validate Capabilities.scalarFragment types = .ok () := by
      intro item member
      exact valid item (by simp [member])
    have restUnused : ∀ item ∈ rest, values.lookup item.name = none := by
      intro item member
      exact unused item (by simp [member])
    obtain ⟨tail, tailEval, tailNames, finalEnvironment⟩ :=
      ih middle nextEnvironment
        (fun item member => scalarTypes item (by simp [member]))
        (fun item member => admissions item (by simp [member]))
        restValid restUnused later
    refine ⟨(output.name, Value.pack output.ty value) :: tail, ?_, ?_,
      finalEnvironment⟩
    · simp [evalOutput, evaluated, tailEval,
        Except.bind, Except.map, Functor.map] <;> rfl
    · simp [tailNames]

end Noctium.Verification.GenericStateOutputSoundness
