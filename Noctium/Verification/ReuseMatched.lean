import Noctium.Verification.ReuseBits
import Noctium.Verification.ReuseTwin

/-! The relation between a lowering that reuses rows and one that never does,
and the steps that keep it. Either both sides emit one row, or only the side
without reuse emits a row whose results the other side already has. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds

/-- What undoing every reuse needs from an evaluator. The lowerer drops a select
whose two branches came back as one cached name, so a select between two equal
values must return that value for either Boolean. -/
structure Lawful (evaluate : Evaluator) : Prop extends BitRules evaluate where
  pick : ∀ bit value, bit = Value.native 0 ∨ bit = .native 1 →
    evaluate {op := some (toJson "cond_select")}
      {bit := some [bit], a := some [value], b := some [value]} = some [value]

/-- Accepted assignments of either list of rows extend to the other. Paired names
and names the allocator does not make keep their values, and both lists show the
same inputs, transcript and returned values. -/
def Behaves (pairs : Pairs) (shared apart : List Json) : Prop :=
  ∀ evaluate, Lawful evaluate →
    (∀ first, Accepts evaluate first shared → ∃ second, Accepts evaluate second apart ∧
      Fits pairs first second ∧ observations second apart = observations first shared) ∧
    ∀ second, Accepts evaluate second apart → ∃ first, Accepts evaluate first shared ∧
      Fits pairs first second ∧ observations second apart = observations first shared

/-- No row mentions the allocator name `index`. -/
def Unused (index : Nat) (rows : List Json) : Prop :=
  ∀ raw ∈ rows, ∀ name ∈ mentions raw, name ≠ freshName index

theorem fresh_same {first second : Nat} (same : freshName first = freshName second) :
    first = second := ScalarInstructionEncoding.fresh_name_injective same

theorem assign_fits {pairs : Pairs} {first second : Values} (fits : Fits pairs first second)
    {left right : Nat} (value : Value) (plain : ∀ pair ∈ pairs, pair.1 ≠ left ∧ pair.2 ≠ right) :
    Fits ((left, right) :: pairs) (assign first (freshName left) value)
      (assign second (freshName right) value) := by
  refine ⟨fun pair member => ?_, fun name quiet => ?_⟩
  · rcases List.mem_cons.mp member with rfl | old
    · rw [assign_same, assign_same]
    · have apart := plain pair old
      rw [assign_other _ _ fun same => apart.1 (fresh_same same),
        assign_other _ _ fun same => apart.2 (fresh_same same)]
      exact fits.paired pair old
  · rw [assign_other _ _ fun same => quiet ⟨_, same⟩, assign_other _ _ fun same => quiet ⟨_, same⟩]
    exact fits.fixed name quiet

theorem accepts_assign {evaluate : Evaluator} {values : Values} {rows : List Json} {index : Nat}
    (value : Value) (unused : Unused index rows) (accepted : Accepts evaluate values rows) :
    Accepts evaluate (assign values (freshName index) value) rows ∧
      observations (assign values (freshName index) value) rows = observations values rows :=
  have frame : ∀ raw ∈ rows, ∀ name ∈ mentions raw,
      assign values (freshName index) value name = values name := fun raw member name shown =>
    assign_other _ _ (unused raw member name shown)
  ⟨accepted.frame frame, observations_frame frame⟩

theorem assign_self (values : Values) (name : String) : assign values name (values name) = values := by
  funext found
  by_cases same : found = name
  · rw [same, assign_same]
  · exact assign_other _ _ same

/-- Both sides take one unused name. -/
theorem Behaves.fresh {pairs : Pairs} {shared apart : List Json} (behaves : Behaves pairs shared apart)
    {left right : Nat} (plain : ∀ pair ∈ pairs, pair.1 ≠ left ∧ pair.2 ≠ right)
    (first : Unused left shared) (second : Unused right apart) :
    Behaves ((left, right) :: pairs) shared apart := by
  intro evaluate lawful
  obtain ⟨sound, complete⟩ := behaves evaluate lawful
  constructor
  · intro held accepted
    obtain ⟨other, takes, fits, shown⟩ := sound held accepted
    have moved := accepts_assign (held (freshName left)) second takes
    refine ⟨_, moved.1, ?_, moved.2.trans shown⟩
    have both := assign_fits fits (held (freshName left)) plain
    rwa [assign_self] at both
  · intro held accepted
    obtain ⟨other, takes, fits, shown⟩ := complete held accepted
    have moved := accepts_assign (held (freshName right)) first takes
    refine ⟨_, moved.1, ?_, shown.trans moved.2.symm⟩
    have both := assign_fits fits (held (freshName right)) plain
    rwa [assign_self] at both

private theorem accepts_one {evaluate : Evaluator} {values : Values} {raw : Json} :
    Accepts evaluate values [raw] ↔ Holds evaluate values raw := by simp [Accepts]

/-- Both sides emit one row with paired operands and outputs. -/
theorem Behaves.emit {pairs : Pairs} {shared apart : List Json} (behaves : Behaves pairs shared apart)
    {first second : Json} (mirror : Mirror pairs first second) :
    Behaves pairs (shared ++ [first]) (apart ++ [second]) := by
  intro evaluate lawful
  obtain ⟨sound, complete⟩ := behaves evaluate lawful
  have show_ : ∀ {one two : Values}, Fits pairs one two →
      observations two [second] = observations one [first] := fun fits => by
    unfold observations
    rw [List.filter_cons, List.filter_cons, mirror.isInput.2]
    split
    · simp only [List.map_cons, List.filter_nil, List.map_nil, mirror.parameters,
        mirror.operands _ _ fits, fits.values mirror.outputs]
    · rfl
  constructor
  · intro held accepted
    obtain ⟨early, last⟩ := Accepts.append.mp accepted
    obtain ⟨other, takes, fits, shown⟩ := sound held early
    refine ⟨other, Accepts.append.mpr ⟨takes, accepts_one.mpr
      ((mirror.holds fits).mp (accepts_one.mp last))⟩, fits, ?_⟩
    rw [observations_append, observations_append, shown, show_ fits]
  · intro held accepted
    obtain ⟨early, last⟩ := Accepts.append.mp accepted
    obtain ⟨other, takes, fits, shown⟩ := complete held early
    refine ⟨other, Accepts.append.mpr ⟨takes, accepts_one.mpr
      ((mirror.holds fits).mpr (accepts_one.mp last))⟩, fits, ?_⟩
    rw [observations_append, observations_append, shown, show_ fits]

/-- Give each new name the value its partner has on the other side. -/
private def filled (first second : Values) : Pairs → Values
  | [] => second
  | pair :: rest => assign (filled first second rest) (freshName pair.2) (first (freshName pair.1))

private theorem filled_other (first second : Values) {name : String} : ∀ {pairs : Pairs},
    (∀ pair ∈ pairs, name ≠ freshName pair.2) → filled first second pairs name = second name
  | [], _ => rfl
  | pair :: rest, apart => by
    unfold filled
    rw [assign_other _ _ (apart pair (by simp)),
      filled_other first second fun other member => apart other (List.mem_cons_of_mem _ member)]

private theorem filled_new (first second : Values) : ∀ {pairs : Pairs},
    (pairs.map Prod.snd).Nodup → ∀ pair ∈ pairs,
      first (freshName pair.1) = filled first second pairs (freshName pair.2)
  | [], _, _, member => nomatch member
  | head :: rest, nodup, pair, member => by
    rw [List.map_cons, List.nodup_cons] at nodup
    unfold filled
    rcases List.mem_cons.mp member with rfl | inside
    · rw [assign_same]
    · have different : freshName pair.2 ≠ freshName head.2 := fun same =>
        nodup.1 (by rw [← fresh_same same]; exact List.mem_map_of_mem inside)
      rw [assign_other _ _ different]
      exact filled_new first second nodup.2 pair inside

/-- The second row computes the values the first side already holds under `made`. -/
def Recomputes (pairs made : Pairs) (shared : List Json) (raw : Json) : Prop :=
  ∀ evaluate, Lawful evaluate → ∀ first second, Accepts evaluate first shared →
    Fits pairs first second → evaluate (parameters raw) (operands second raw) =
      some (made.map fun pair => first (freshName pair.1))

/-- Only the side without reuse emits a row, under new names. -/
theorem Behaves.copy {pairs made : Pairs} {shared apart : List Json}
    (behaves : Behaves pairs shared apart) {raw : Json}
    (quiet : isInput raw = false ∧ observed raw = false)
    (outs : outputs raw = made.map fun pair => freshName pair.2)
    (nodup : (made.map Prod.snd).Nodup)
    (plain : ∀ pair ∈ pairs, ∀ new ∈ made, pair.2 ≠ new.2)
    (unused : ∀ new ∈ made, Unused new.2 apart)
    (again : Recomputes pairs made shared raw) :
    Behaves (made ++ pairs) shared (apart ++ [raw]) := by
  intro evaluate lawful
  obtain ⟨sound, complete⟩ := behaves evaluate lawful
  have silent : ∀ values, observations values [raw] = [] := fun values => by
    simp [observations, quiet.2]
  constructor
  · intro held accepted
    obtain ⟨other, takes, fits, shown⟩ := sound held accepted
    have frame : ∀ row ∈ apart, ∀ name ∈ mentions row, filled held other made name = other name :=
      fun row member name inside => filled_other _ _ fun new kept same =>
        unused new kept row member name inside same
    have old : Fits pairs held (filled held other made) := by
      refine ⟨fun pair member => ?_, fun name still => ?_⟩
      · rw [filled_other _ _ fun new kept same => plain pair member new kept
          (fresh_same same)]
        exact fits.paired pair member
      · rw [filled_other _ _ fun new _ same => still ⟨_, same⟩]
        exact fits.fixed name still
    have new := filled_new held other nodup
    refine ⟨filled held other made, Accepts.append.mpr ⟨takes.frame frame, accepts_one.mpr
      (.inr ?_)⟩, ⟨fun pair member => (List.mem_append.mp member).elim (new pair)
        (old.paired pair), old.fixed⟩, ?_⟩
    · rw [again evaluate lawful _ _ accepted old, outs, List.map_map]
      exact congrArg some (List.map_congr_left fun pair member => new pair member)
    · rw [observations_append, silent, List.append_nil, observations_frame frame, shown]
  · intro held accepted
    obtain ⟨early, last⟩ := Accepts.append.mp accepted
    obtain ⟨other, takes, fits, shown⟩ := complete held early
    have run := (accepts_one.mp last).resolve_left (by simp [quiet.1])
    rw [again evaluate lawful _ _ takes fits, outs, List.map_map] at run
    refine ⟨other, takes, ⟨fun pair member => (List.mem_append.mp member).elim (fun inside => ?_)
      (fits.paired pair), fits.fixed⟩, ?_⟩
    · exact List.map_inj_left.mp (Option.some.inj run) pair inside
    · rw [observations_append, silent, List.append_nil, shown]

theorem Behaves.fewer {pairs more : Pairs} {shared apart : List Json}
    (behaves : Behaves more shared apart) (subset : pairs ⊆ more) : Behaves pairs shared apart :=
  fun evaluate lawful =>
    ⟨fun held accepted =>
      have ⟨other, takes, fits, shown⟩ := (behaves evaluate lawful).1 held accepted
      ⟨other, takes, fits.fewer subset, shown⟩,
    fun held accepted =>
      have ⟨other, takes, fits, shown⟩ := (behaves evaluate lawful).2 held accepted
      ⟨other, takes, fits.fewer subset, shown⟩⟩

theorem behaves_empty : Behaves [] [] [] := fun _ _ =>
  ⟨fun held accepted => ⟨held, accepted, ⟨by simp, fun _ _ => rfl⟩, rfl⟩,
    fun held accepted => ⟨held, accepted, ⟨by simp, fun _ _ => rfl⟩, rfl⟩⟩

end Noctium.Verification.ReuseTwin
