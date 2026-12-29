import Noctium.Verification.ReuseChunks

namespace Noctium.Verification.ReuseChunks

open Lean Noctium.Backend Zkir ReuseSemantics ReuseCache ReuseTrace ReuseHelpers ReuseRuns

variable {evaluate : Evaluator} {limit : Nat} {layout : String → Json}

theorem known_byteCopy (sizes : Sizes evaluate limit) {value : String} {state : LowerState}
    (traced : Traced layout state) (below : ∀ text ∈ [value], Below state.next text) :
    let step := (copyByteOperand value).run state
    Loose step.2 ∨ ∀ assignment, Accepts evaluate assignment step.2.instructions.toList →
      ∀ found, readText assignment value = some found →
        readText assignment step.1 = some found := by
  unfold copyByteOperand
  split
  · exact .inr fun _ _ _ read => read
  · have copies := (known_copies sizes traced below).2
    simp only [List.mapM_cons, List.mapM_nil] at copies
    exact copies.imp_right fun same assignment accepted found read =>
      reads_one.mp (same assignment accepted [found] (reads_one.mpr read))

theorem known_byteCopies (sizes : Sizes evaluate limit) : ∀ {values : List String}
    {state : LowerState}, Traced layout state → (∀ text ∈ values, Below state.next text) →
      let step := (values.mapM copyByteOperand).run state
      step.1.length = values.length ∧ (Loose step.2 ∨ ∀ assignment,
        Accepts evaluate assignment step.2.instructions.toList → ∀ found,
          readTexts assignment values = some found → readTexts assignment step.1 = some found)
  | [], _, _, _ => by
    simp only [List.mapM_nil]
    exact ⟨rfl, .inr fun _ _ _ read => read⟩
  | value :: rest, state, traced, below => by
    simp only [List.mapM_cons]
    have inside : ∀ text ∈ [value], Below state.next text := by simpa using below value (by simp)
    obtain ⟨middle, grows, _⟩ := (keeps_copyByteOperand (layout := layout) (clean := True)
      value).at state traced (.inr trivial) inside
    have others : ∀ text ∈ rest, Below ((copyByteOperand value).run state).2.next text :=
      fun text member => (below text (List.mem_cons_of_mem _ member)).mono grows.next
    obtain ⟨long, each⟩ := known_byteCopies sizes middle others
    have copies : Keeps True layout rest (rest.mapM copyByteOperand) :=
      Keeps.mapTexts fun text member =>
        (keeps_copyByteOperand text).weaken (by simpa using .inl member)
    have onward := (copies.at _ middle (.inr trivial) others).2.1
    refine ⟨congrArg (· + 1) long, ?_⟩
    rcases known_byteCopy sizes traced inside with loose | head
    · exact .inl (loose.grows onward)
    rcases each with loose | each
    · exact .inl loose
    refine .inr fun assignment accepted found read => ?_
    obtain ⟨x, xs, rfl, first, held⟩ := reads_cons.mp read
    exact reads_cons.mpr ⟨x, xs, rfl, head assignment
      (fun raw member => accepted raw (onward.member member)) x first,
      each assignment accepted xs held⟩

theorem whole_copies {length : Nat} {value : ByteOperands} {state : LowerState}
    (traced : Traced layout state) (below : ∀ text ∈ value.values, Below state.next text)
    (whole : Whole state length value) :
    let step := (value.values.mapM copyByteOperand).run state
    Whole step.2 length {value with values := step.1} := by
  have copies : Keeps True layout value.values
      (value.values.mapM copyByteOperand) := Keeps.mapTexts fun text member =>
    (keeps_copyByteOperand text).weaken (by simpa using .inl member)
  have grows := (copies.at state traced (.inr trivial) below).2.1
  refine (whole.grows grows).imp_right fun known evaluate limit sizes => ?_
  obtain ⟨counted, reads⟩ := known evaluate limit sizes
  obtain ⟨long, same⟩ := known_byteCopies sizes traced below
  refine ⟨long.trans counted, ?_⟩
  rcases reads with loose | reads
  · exact .inl loose
  rcases same with loose | same
  · exact .inl loose
  refine .inr fun assignment accepted => ?_
  obtain ⟨values, held, read⟩ := reads assignment accepted
  exact ⟨values, held, same assignment accepted values read⟩

end Noctium.Verification.ReuseChunks
