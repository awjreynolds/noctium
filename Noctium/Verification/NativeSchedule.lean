import Noctium.Backend.NativeProducer

namespace Noctium.Backend.Native
open Lean

private def counters (s : State) := (s.groupCount, s.inputCount, s.assertionCount)

private theorem define_counters {s t : State} {name : String} {fact : Fact}
    (ok : define s name fact = .ok t) : counters t = counters s := by
  unfold define at ok
  rcases nBindOk.mp ok with ⟨_, _, ok⟩
  rcases nBindOk.mp ok with ⟨_, _, ok⟩
  dsimp only at ok
  split at ok
  · rcases nBindOk.mp ok with ⟨_, _, ok⟩
    cases ok
    rfl
  · cases ok
    rfl

private theorem result_counters {s t : State} {raw : Json} {fact : Fact}
    (ok : defineResult s raw fact = .ok t) : counters t = counters s := by
  rcases nBindOk.mp ok with ⟨_, _, ok⟩
  exact define_counters ok

private theorem refine_counters {s t : State} {name : String} {maximum : Nat}
    (ok : refine s name maximum = .ok t) : counters t = counters s := by
  unfold refine at ok
  rcases nBindOk.mp ok with ⟨_, _, ok⟩
  rcases nBindOk.mp ok with ⟨_, _, ok⟩
  split at ok
  · cases ok
    rfl
  · rcases nBindOk.mp ok with ⟨_, _, ok⟩
    cases ok
    rfl

private theorem forIn_counters {α : Type} {items : List α} {s t : State}
    {step : α → State → Except String (ForInStep State)}
    (preserves : ∀ item start result, step item start = .ok result →
      ∃ next, result = .yield next ∧ counters next = counters start)
    (ok : forIn items s step = .ok t) : counters t = counters s := by
  induction items generalizing s with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    rfl
  | cons head tail ih =>
    rw [List.forIn_cons] at ok
    rcases nBindOk.mp ok with ⟨result, checked, rest⟩
    obtain ⟨next, rfl, same⟩ := preserves head s result checked
    exact (ih (s := next) rest).trans same

private theorem chunk_counters {s t : State} {input : Fact} {length : Nat} {outputs : Array Json}
    (ok : defineByteChunks s input length outputs = .ok t) : counters t = counters s := by
  unfold defineByteChunks at ok
  rcases nBindOk.mp ok with ⟨_, _, ok⟩
  rcases nBindOk.mp ok with ⟨_, _, ok⟩
  rcases nBindOk.mp ok with ⟨_, loop, ok⟩
  cases ok
  refine forIn_counters ?_ loop
  intro item start result step
  rcases nBindOk.mp step with ⟨_, _, step⟩
  rcases nBindOk.mp step with ⟨_, _, step⟩
  rcases nBindOk.mp step with ⟨next, defined, step⟩
  cases step
  exact ⟨next, rfl, define_counters defined⟩

private theorem seed_counters {expected : Expected} {raw : Array Json} {s : State}
    (ok : seedRawInputs expected raw = .ok s) : counters s = (0, 0, 0) := by
  unfold seedRawInputs at ok
  rcases nBindOk.mp ok with ⟨_, loop, ok⟩
  cases ok
  refine forIn_counters ?_ loop
  intro item start result step
  rcases nBindOk.mp step with ⟨next, checked, step⟩
  cases step
  unfold seedRawInput at checked
  rcases nBindOk.mp checked with ⟨_, _, defined⟩
  exact ⟨next, rfl, define_counters defined⟩

private def stepCounts (s t : State) (op : String) : Prop :=
  t.groupCount = s.groupCount + (if op = "impact" then 1 else 0) ∧
  t.inputCount = s.inputCount + (if op = "public_input" ∨ op = "private_input" then 1 else 0) ∧
  (t.assertionCount = s.assertionCount ∨ op = "assert" ∧ t.assertionCount = s.assertionCount + 1)

private theorem stepCounts_unchanged {s t : State} {op : String}
    (same : counters t = counters s) (group : op ≠ "impact")
    (input : ¬(op = "public_input" ∨ op = "private_input")) : stepCounts s t op := by
  simp only [counters, Prod.mk.injEq] at same
  exact ⟨by simpa [group] using same.1, by simpa [input] using same.2.1, .inl same.2.2⟩

private theorem instruction_counts {expected : Expected} {s t : State} {row : Json}
    (ok : validateInstruction expected s row = .ok t) : stepCounts s t (opcode row) := by
  unfold validateInstruction at ok
  simp only [nBindOk] at ok
  rcases ok with ⟨op, parsed, _, _, _, _, ok⟩
  simp only [opcode, parsed, Except.toOption, Option.getD]
  split at ok
  all_goals try subst op
  all_goals
    repeat' first
      | (rw [nBindOk] at ok; rcases ok with ⟨_, checked, ok⟩)
      | (solve
          | refine stepCounts_unchanged ?_ (by decide) (by decide)
            first
            | exact result_counters ok
            | exact define_counters ok
            | exact refine_counters ok
            | exact chunk_counters ok
            | exact (congrArg counters (Except.ok.inj ok)).symm)
      | (solve | cases ok)
      | (split at ok)
  all_goals try
    cases ok
    exact ⟨rfl, rfl, .inl rfl⟩
  all_goals try
    have same := define_counters checked
    simp only [counters, Prod.mk.injEq] at same
    cases ok
    exact ⟨same.1, congrArg Nat.succ same.2.1, .inl same.2.2⟩
  all_goals try
    have same := refine_counters ok
    simp only [counters, Prod.mk.injEq] at same
    first
    | exact ⟨same.1, same.2.1, .inl same.2.2⟩
    | exact ⟨same.1, same.2.1, .inr ⟨rfl, same.2.2⟩⟩
  all_goals try
    cases ok
    exact ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  all_goals try
    refine stepCounts_unchanged ((define_counters ok).trans ?_) (by decide) (by decide)
    apply define_counters
    assumption
  all_goals try
    have same := result_counters checked
    simp only [counters, Prod.mk.injEq] at same
    cases ok
    exact ⟨same.1, same.2.1, .inl same.2.2⟩
  all_goals try
    cases ok
    refine stepCounts_unchanged ((refine_counters checked).trans ?_) (by decide) (by decide)
    apply refine_counters
    assumption
  all_goals
    cases ok
    refine stepCounts_unchanged (forIn_counters ?_ checked) (by decide) (by decide)
    intro item start result step
    rcases nBindOk.mp step with ⟨_, _, step⟩
    rcases nBindOk.mp step with ⟨_, _, step⟩
    rcases nBindOk.mp step with ⟨next, defined, step⟩
    cases step
    exact ⟨next, rfl, define_counters defined⟩

private theorem loop_counts {expected : Expected} {s t : State} {rows : List Json} {offset : Nat}
    (ok : validateInstructionLoop expected (rows.zipIdx offset) s = .ok t) :
    t.groupCount = s.groupCount + rows.countP (fun row => opcode row == "impact") ∧
    t.inputCount = s.inputCount + rows.countP
      (fun row => opcode row == "public_input" || opcode row == "private_input") ∧
    t.assertionCount ≤ s.assertionCount + rows.countP (fun row => opcode row == "assert") := by
  induction rows generalizing offset s with
  | nil =>
    have eq : s = t := by injection ok
    cases eq
    simp
  | cons row rows ih =>
    rw [List.zipIdx_cons, validateInstructionLoop, List.forIn_cons] at ok
    cases checked : validateInstruction expected s row with
    | error message => simp [checked, Bind.bind, Except.bind] at ok
    | ok next =>
      simp only [checked, bind_pure_comp] at ok
      obtain ⟨groups, inputs, assertions⟩ := ih (offset := offset + 1) (s := next) ok
      obtain ⟨group, input, assertion⟩ := instruction_counts checked
      simp only [List.countP_cons, Bool.or_eq_true, beq_iff_eq]
      refine ⟨by omega, by omega, ?_⟩
      rcases assertion with same | ⟨op, inc⟩
      · omega
      · simp only [op, ite_true]
        omega

theorem validate_schedule {expected : Expected} {program : Json}
    (accepted : validate expected program = .ok ()) :
    ∃ rows raw : Array Json, ∃ seed final : State,
      arrayField program "instructions" = .ok rows ∧
      arrayField program "inputs" = .ok raw ∧ raw.size = expected.rawInputs.length ∧
      seedRawInputs expected raw = .ok seed ∧
      validateInstructionLoop expected rows.toList.zipIdx seed = .ok final ∧
      rows.toList.countP (fun row => opcode row == "impact") = expected.groups.length ∧
      rows.toList.countP (fun row => opcode row == "public_input" || opcode row == "private_input") =
        expected.inputs.length ∧
      final.assertionCount = expected.assertions.length ∧
      expected.assertions.length ≤ rows.toList.countP (fun row => opcode row == "assert") := by
  unfold validate at accepted
  simp only [nBindOk] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    rows, parsed, _, _, raw, header, _, headerSize, _, _, seed, seeded,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, final, loop, _, _,
    _, input, _, group, _, assertion, _⟩
  have g := eq_of_beq (nEnsureOk.mp group)
  have i := eq_of_beq (nEnsureOk.mp input)
  have a := eq_of_beq (nEnsureOk.mp assertion)
  have zero := seed_counters seeded
  simp only [counters, Prod.mk.injEq] at zero
  obtain ⟨groups, inputs, assertions⟩ := loop_counts loop
  exact ⟨rows, raw, seed, final, parsed, header, eq_of_beq (nEnsureOk.mp headerSize),
    seeded, loop, by omega, by omega, a, by omega⟩

end Noctium.Backend.Native
