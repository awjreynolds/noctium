import proofs.ConfidentialTokenMintProcessorReuse
import Noctium.Backend.Zkir

/-! Removing checks from typed execution requires a successful earlier read.
The same wire stays allocated across every accepted intervening row. -/
namespace OpenZeppelinPort.ConfidentialTokenMintProcessorComparison

open Lean (Json)
open Noctium Noctium.Verification NativeRelation NativeRelationJson
open Noctium.Backend.RangeDedup
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintProcessorTyped ConfidentialTokenMintProcessorWhole

variable (ctx : EvalContext) (other : Json → Option Row)

private def checkRow (name : String) : Option Nat → Row
  | some w => .scalar (.bits (.reference name) w)
  | none => .scalar (.assert (.reference name))

private def test (v : Scalar) : Option Nat → Prop
  | some w => v.val < 2^w
  | none => v = one

private def matchesCheck (j : Json) (name : String) (width : Option Nat) : _root_.Bool :=
  decide (comparison? j = none ∧ (stringField j "op").toOption ≠ some "copy" ∧
    other j = some (checkRow name width))

def checkReads (j : Json) : _root_.Bool :=
  (match key? j with
    | some (name,w) => matchesCheck other j name (some w)
    | none => Bool.true) &&
  (match assertionOperand? j with
    | some name => matchesCheck other j name none
    | none => Bool.true)

private theorem matched {j : Json} {name : String} {width : Option Nat}
    (ok : matchesCheck other j name width = Bool.true) (s : TypedState) :
    rawStep ctx other s j = stepTyped ctx s (checkRow name width) := by
  unfold matchesCheck at ok
  obtain ⟨cmp, op, parsed⟩ := of_decide_eq_true ok
  unfold rawStep
  simp only [cmp]
  split
  · next h => exact False.elim (op (by rw [h]; rfl))
  · rw [parsed]; rfl

private theorem accepted_check {s t : TypedState} {name : String} {width : Option Nat}
    (ok : stepTyped ctx s (checkRow name width) = some t) :
    ∃ value, t.scalar.memory name = some value ∧ test value width := by
  cases width <;> cases h : s.scalar.memory name <;>
    simp [stepTyped, checkRow, step, readOperand, h] at ok
  all_goals
    split at ok <;> try contradiction
    change some s = some t at ok
    cases ok
    simp_all [test]

private theorem replay_check {s : TypedState} {name : String} {width : Option Nat}
    {v : Scalar} (found : s.scalar.memory name = some v) (ok : test v width) :
    stepTyped ctx s (checkRow name width) = some s := by
  cases width <;> simp [test] at ok <;>
    simp [checkRow, stepTyped, step, readOperand, found, ok]

private def Covers (a b : Json) : Prop :=
  ∃ name w v, matchesCheck other a name w = Bool.true ∧
    matchesCheck other b name v = Bool.true ∧ ∀ x, test x w → test x v

private theorem redundant {s t : TypedState} {xs : List Json} {a b : Json}
    (ran : runRaw ctx other s xs = some t) (mem : a ∈ xs)
    (cover : Covers other a b) : rawStep ctx other t b = some t := by
  obtain ⟨name, w, v, ha, hb, implies⟩ := cover
  obtain ⟨pre, rest, rfl⟩ := List.append_of_mem mem
  rw [raw_append] at ran
  rcases Option.bind_eq_some_iff.mp ran with ⟨mid, _, tail⟩
  rcases Option.bind_eq_some_iff.mp tail with ⟨next, head, later⟩
  rw [matched ctx other ha] at head
  obtain ⟨value, found, bound⟩ := accepted_check ctx head
  rw [matched ctx other hb]
  exact replay_check ctx ((raw_run_extends ctx other later).scalar name value found)
    (implies value bound)

private theorem erase_pass (pass : Array Json → Array Json)
    (empty : pass #[] = #[])
    (push : ∀ prior j, pass (prior.push j) = (pass prior).push j ∨
      (pass (prior.push j) = pass prior ∧ ∃ a ∈ (pass prior).toList,
        checkReads other a = Bool.true → checkReads other j = Bool.true → Covers other a j))
    (kept : ∀ xs, (pass xs).toList.Sublist xs.toList)
    (s : TypedState) (source : Array Json)
    (ok : source.toList.all (checkReads other) = Bool.true) :
    runRaw ctx other s (pass source).toList = runRaw ctx other s source.toList := by
  suffices aux : ∀ rows : List Json, (∀ j ∈ rows.reverse, checkReads other j = Bool.true) →
      runRaw ctx other s (pass rows.reverse.toArray).toList =
        runRaw ctx other s rows.reverse by
    simpa using aux source.toList.reverse (by simpa using List.all_eq_true.mp ok)
  intro rows
  induction rows with
  | nil => intro; simp [empty]
  | cons j rest ih =>
    rw [List.reverse_cons]
    intro valid
    have prev := ih (fun item mem => valid item (List.mem_append_left _ mem))
    have appended : (rest.reverse ++ [j]).toArray = rest.reverse.toArray.push j := by
      apply Array.toList_inj.mp
      simp
    rw [appended]
    rcases push rest.reverse.toArray j with same | changed
    · rw [same, Array.toList_push, raw_append, raw_append, prev]
    · obtain ⟨same, a, mem, cover⟩ := changed
      have prior : a ∈ rest.reverse := by simpa using (kept _).subset mem
      have h := cover (valid a (List.mem_append_left _ prior)) (valid j (by simp))
      rw [same, raw_append, ← prev]
      cases ran : runRaw ctx other s (pass rest.reverse.toArray).toList with
      | none => rfl
      | some t => simp [runRaw, redundant ctx other ran mem h]

private theorem range_match {j : Json} {name : String} {w : Nat}
    (key : key? j = some (name,w)) (ok : checkReads other j = Bool.true) :
    matchesCheck other j name (some w) = Bool.true := by
  simpa [key] using (Bool.and_eq_true_iff.mp ok).1

private theorem assertion_match {j : Json} {name : String}
    (key : assertionOperand? j = some name) (ok : checkReads other j = Bool.true) :
    matchesCheck other j name none = Bool.true := by
  simpa [key] using (Bool.and_eq_true_iff.mp ok).2

theorem range_preserves_array (s : TypedState) (source : Array Json)
    (ok : source.toList.all (checkReads other) = Bool.true) :
    runRaw ctx other s (run source).toList = runRaw ctx other s source.toList := by
  refine erase_pass ctx other run rfl ?_ sublist s source ok
  intro prior j
  rcases run_push prior j with same | ⟨same, a, mem, name, w, v, ha, hb, le⟩
  · exact .inl same
  refine .inr ⟨same, a, mem, fun x y => ⟨name, some w, some v,
    range_match other ha x, range_match other hb y, ?_⟩⟩
  intro value bound
  exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) le)

theorem assertions_preserve_array (s : TypedState) (source : Array Json)
    (ok : source.toList.all (checkReads other) = Bool.true) :
    runRaw ctx other s (removeDuplicateAssertions source).toList =
      runRaw ctx other s source.toList := by
  refine erase_pass ctx other removeDuplicateAssertions rfl ?_
    removeDuplicateAssertions_sublist s source ok
  intro prior j
  rcases removeDuplicateAssertions_push prior j with same | ⟨same, a, mem, name, ha, hb⟩
  · exact .inl same
  exact .inr ⟨same, a, mem, fun x y => ⟨name, none, none,
    assertion_match other ha x, assertion_match other hb y, fun _ h => h⟩⟩

open Noctium.Backend

/-- The option to reuse comparisons commutes with assertion elimination.
Only the original array needs the executable decoding checks. -/
theorem passes_preserve (s : TypedState) (source : Array Json)
    (reads : source.toList.all (checkReads other) = Bool.true)
    (comparisons : checkComparisons source.toList = Bool.true) :
    runRaw ctx other s (removeDuplicateAssertions (run source)).toList =
      runRaw ctx other s source.toList ∧
    runRaw ctx other s (removeDuplicateAssertions (reuseComparisons (run source))).toList =
      runRaw ctx other s source.toList := by
  have kept := sublist source
  have valid := List.all_eq_true.mp reads
  have ranged := range_preserves_array ctx other s source reads
  have asserted := assertions_preserve_array ctx other s (run source)
    (List.all_eq_true.mpr fun j mem => valid j (kept.subset mem))
  have decode := checkComparisons_sound comparisons
  have reused := reuse_preserves_array ctx other s (removeDuplicateAssertions (run source))
    (fun j mem => decode j (kept.subset ((removeDuplicateAssertions_sublist _).subset mem)))
  rw [reuseComparisons_removeDuplicateAssertions] at reused
  exact ⟨asserted.trans ranged, reused.trans (asserted.trans ranged)⟩

/-- Compare instruction executions of accepted ledger entrypoint lowerings.
The Impact plan is determined by the same source entrypoint in all modes. -/
theorem lowerings_preserve (s : TypedState) (state : List StateDecl) (ep : Entrypoint)
    (base normal optimized : Json) (rows : Array Json)
    (raw : Zkir.lowerEntrypoint state ep .disabled = .ok base)
    (defaultBuild : Zkir.lowerEntrypoint state ep .rangeAndAssertions = .ok normal)
    (reuseBuild : Zkir.lowerEntrypoint state ep .includingComparisons = .ok optimized)
    (parsed : Native.arrayField base "instructions" = .ok rows)
    (reads : rows.toList.all (checkReads other) = Bool.true)
    (comparisons : checkComparisons rows.toList = Bool.true) :
    ∃ ordinary reused,
      Native.arrayField normal "instructions" = .ok ordinary ∧
      Native.arrayField optimized "instructions" = .ok reused ∧
      runRaw ctx other s ordinary.toList = runRaw ctx other s rows.toList ∧
      runRaw ctx other s reused.toList = runRaw ctx other s rows.toList := by
  obtain ⟨plan, accepted, original⟩ := Zkir.lowerEntrypoint_instructions state ep base raw
  obtain ⟨p, _, hp, _, _, ordinary⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions_with_rewrites state ep _ normal defaultBuild
  obtain ⟨q, _, hq, _, _, reused⟩ :=
    Zkir.lowerEntrypoint_validation_and_instructions_with_rewrites state ep _ optimized reuseBuild
  have sameP := Except.ok.inj (hp.symm.trans accepted)
  have sameQ := Except.ok.inj (hq.symm.trans accepted)
  have sameRows := Except.ok.inj (parsed.symm.trans original)
  subst p q rows
  exact ⟨_, _, ordinary, reused, passes_preserve ctx other s _ reads comparisons⟩

end OpenZeppelinPort.ConfidentialTokenMintProcessorComparison
