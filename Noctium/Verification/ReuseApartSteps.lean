import Noctium.Verification.ReuseApartCircuit

/-! Steps of a ledger call, which add names to the scope as they run. Each step
relates the build with reuse to its copy without, says what is in scope after
it, and lists the source expressions it lowers. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers ReuseFrame ReuseNarrow ReuseLowering ReuseProgram
  ReuseCompiled ReuseSites ReuseShipped ReuseWhole

open Noctium.Backend.Zkir.Internal (lowerBytes lowerOpaqueBytes lowerOpaqueString insertAlias insertByteAlias)

variable {layout : String → Json} {env before middle after : TypeEnv} {caps : Capabilities}
  {context : Pairs → LowerState → Prop}

/-- A source expression and the compiler function that lowers it. Byte strings
and opaque values have their own. -/
inductive Part where
  | value {ty : Ty} (expression : Expr ty)
  | bytes {length : Nat} (expression : Expr (.bytes length))
  | opaqueBytes (expression : Expr .opaqueBytes)
  | opaqueString (expression : Expr .opaqueString)

/-- Lower an expression, for the rows alone. -/
def Part.lower : Part → StateM LowerState Unit
  | .value expression => discard (lowerExpr expression)
  | .bytes expression => discard (lowerBytes expression)
  | .opaqueBytes expression => discard (lowerOpaqueBytes expression)
  | .opaqueString expression => discard (lowerOpaqueString expression)

def Part.validate (caps : Capabilities) (env : TypeEnv) : Part → Except String Unit
  | .value expression | .bytes expression | .opaqueBytes expression | .opaqueString expression =>
    expression.validate caps env

/-- An expression that a build lowers on its way to `final`. Where it is
lowered it is valid, and the names in scope hold what their types say. -/
def Visited (layout : String → Json) (final : LowerState) (part : Part) : Prop :=
  ∃ env state caps, Here layout env state ∧ part.validate caps env = .ok () ∧
    Grows (part.lower.run state).2 final

theorem Visited.grows {part : Part} {state final : LowerState}
    (visited : Visited layout state part) (grows : Grows state final) :
    Visited layout final part :=
  have ⟨env, state, caps, here, valid, rows⟩ := visited
  ⟨env, state, caps, here, valid, rows.trans grows⟩

/-- What the names in scope hold, where only typed names have aliases. -/
structure Bound (layout : String → Json) (env : TypeEnv) (state : LowerState) : Prop
    extends Here layout env state where
  known : ∀ entry ∈ state.aliases, (env.lookup entry.1).isSome = true

/-- `shared` reuses rows and `apart` does not. From matched states in the scope
`before` they end in matched states in the scope `after`, and `shared` has
lowered every expression in `parts`. -/
def Step [Alike α] (layout : String → Json) (before after : TypeEnv)
    (context : Pairs → LowerState → Prop) (parts : List Part)
    (shared apart : StateM LowerState α) : Prop :=
  ∀ one two pairs, Bound layout before one → Matched layout pairs one two →
    (∀ more later, pairs ⊆ more → Grows one later → context more later) →
    ∃ more, pairs ⊆ more ∧ Bound layout after (shared.run one).2 ∧
      Grows one (shared.run one).2 ∧ Matched layout more (shared.run one).2 (apart.run two).2 ∧
      alike more (shared.run one).1 (apart.run two).1 ∧
      ∀ part ∈ parts, Visited layout (shared.run one).2 part

theorem Bound.still {operation : StateM LowerState α} {state : LowerState}
    (bound : Bound layout env state) (still : Still operation)
    (traced : Traced layout (operation.run state).2)
    (grows : Grows state (operation.run state).2) : Bound layout env (operation.run state).2 :=
  ⟨here_stays still state bound.toHere traced grows, by rw [(still state).1]; exact bound.known⟩

/-- A step that leaves the scope alone. -/
theorem Step.still [Alike α] {first other : StateM LowerState α} (still : Still first)
    (twin : Twin layout (Here layout env) context first other) :
    Step layout env env context [] first other := by
  intro one two pairs bound matched holds
  obtain ⟨more, subset, traced, grows, done, result⟩ :=
    twin one two pairs bound.toHere bound.traced matched holds
  exact ⟨more, subset, bound.still still traced grows, grows, done, result, by simp⟩

theorem Step.pure [Alike α] {first second : α}
    (known : ∀ pairs state, context pairs state → alike pairs first second) :
    Step layout env env context [] (Pure.pure first) (Pure.pure second) :=
  Step.still (still_pure _) (Twin.pure known)

/-- Lower one expression. -/
theorem Step.lower [Alike α] {part : Part} {first other : StateM LowerState α}
    (valid : part.validate caps env = .ok ()) (still : Still first)
    (twin : Twin layout (Here layout env) context first other)
    (rows : ∀ state, (part.lower.run state).2 = (first.run state).2) :
    Step layout env env context [part] first other := by
  intro one two pairs bound matched holds
  obtain ⟨more, subset, final, grows, done, result, _⟩ :=
    Step.still still twin one two pairs bound matched holds
  refine ⟨more, subset, final, grows, done, result, fun found member => ?_⟩
  cases List.mem_singleton.mp member
  exact ⟨env, one, caps, bound.toHere, valid, by rw [rows]; exact .refl _⟩

theorem Step.weaken [Alike α] {needed : Pairs → LowerState → Prop} {parts fewer : List Part}
    {first other : StateM LowerState α} (step : Step layout before after needed parts first other)
    (weaker : ∀ pairs state, context pairs state → needed pairs state)
    (inside : fewer ⊆ parts := by exact List.Subset.refl _) :
    Step layout before after context fewer first other := by
  intro one two pairs bound matched holds
  obtain ⟨more, subset, final, grows, done, result, seen⟩ := step one two pairs bound matched
    fun more later wider onward => weaker _ _ (holds more later wider onward)
  exact ⟨more, subset, final, grows, done, result, fun part member => seen part (inside member)⟩

/-- Run two steps in turn, with a fact about the first result. -/
theorem Step.know [Alike α] [Alike β] {first other : StateM LowerState α}
    {next rest : α → StateM LowerState β} {fact : α → LowerState → Prop} {parts others : List Part}
    (head : Step layout before middle context parts first other)
    (learnt : ∀ pairs state, Here layout before state → context pairs state →
      fact (first.run state).1 (first.run state).2)
    (keeps : ∀ value before after, fact value before → Grows before after → fact value after)
    (tail : ∀ value paired, Step layout middle after
      (fun pairs state => alike pairs value paired ∧ fact value state ∧ context pairs state)
        others (next value) (rest paired)) :
    Step layout before after context (parts ++ others) (first >>= next) (other >>= rest) := by
  intro one two pairs bound matched holds
  obtain ⟨more, subset, inner, grows, still, paired, seen⟩ := head one two pairs bound matched holds
  obtain ⟨last, wider, final, onward, done, result, later⟩ := tail _ _ _ _ more inner still
    fun last later inside grown => ⟨Alike.mono paired inside,
      keeps _ _ _ (learnt pairs one bound.toHere
        (holds pairs one (List.Subset.refl _) (.refl _))) grown,
      holds last later (List.Subset.trans subset inside) (grows.trans grown)⟩
  refine ⟨last, List.Subset.trans subset wider, final, grows.trans onward, done, result, ?_⟩
  intro part member
  exact (List.mem_append.mp member).elim (fun old => (seen part old).grows onward) (later part)

/-- Run two steps in turn. -/
theorem Step.chain [Alike α] [Alike β] {first other : StateM LowerState α}
    {next rest : α → StateM LowerState β} {parts others : List Part}
    (head : Step layout before middle context parts first other)
    (tail : ∀ value paired, Step layout middle after
      (fun pairs state => alike pairs value paired ∧ context pairs state)
        others (next value) (rest paired)) :
    Step layout before after context (parts ++ others) (first >>= next) (other >>= rest) :=
  head.know (fact := fun _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    fun value paired => (tail value paired).weaken fun _ _ held => ⟨held.1, held.2.2⟩

/-- A final step that changes nothing. -/
theorem Step.done {first other : StateM LowerState PUnit} {parts : List Part}
    (step : Step layout before after context parts first other) :
    Step layout before after context parts (first >>= fun _ => Pure.pure PUnit.unit)
      (other >>= fun _ => Pure.pure PUnit.unit) :=
  (step.chain fun _ _ => Step.pure fun _ _ _ => trivial).weaken (fun _ _ held => held) (by simp)

/-- A loop body that always goes on. -/
def Yields (step : StateM LowerState (ForInStep PUnit)) : Prop :=
  ∀ state, (step.run state).1 = .yield PUnit.unit

theorem Yields.pure : Yields (Pure.pure (ForInStep.yield PUnit.unit)) := fun _ => rfl

theorem Yields.bind {first : StateM LowerState α}
    {next : α → StateM LowerState (ForInStep PUnit)} (goes : ∀ value, Yields (next value)) :
    Yields (first >>= next) := fun state => goes (first.run state).1 (first.run state).2

/-- A loop whose steps change the scope as `next` says. -/
theorem Step.each {step other : α → PUnit → StateM LowerState (ForInStep PUnit)}
    {next : TypeEnv → α → Option TypeEnv} {parts : α → List Part} :
    ∀ {items : List α} {before after : TypeEnv},
      (∀ item ∈ items, ∀ before after, next before item = some after →
        Step layout before after context (parts item) (step item ⟨⟩) (other item ⟨⟩)) →
      (∀ item, Yields (step item ⟨⟩) ∧ Yields (other item ⟨⟩)) →
      items.foldlM next before = some after →
      Step layout before after context (items.flatMap parts) (forIn items ⟨⟩ step)
        (forIn items ⟨⟩ other)
  | [], before, _, _, _, run => by
    cases run
    exact Step.pure fun _ _ _ => trivial
  | item :: rest, before, last, steps, yields, run => by
    rw [List.foldlM_cons] at run
    obtain ⟨middle, here, run⟩ := Option.bind_eq_some_iff.mp run
    intro one two pairs bound matched holds
    obtain ⟨more, subset, inner, grows, still, _, seen⟩ :=
      steps item (by simp) before middle here one two pairs bound matched holds
    obtain ⟨last, wider, final, onward, done, result, later⟩ := Step.each
      (fun other member => steps other (List.mem_cons_of_mem _ member)) yields run _ _ more
        inner still fun last later inside grown =>
        holds last later (List.Subset.trans subset inside) (grows.trans grown)
    have split : ∀ {body : α → PUnit → StateM LowerState (ForInStep PUnit)}, Yields (body item ⟨⟩) →
        ∀ state, (forIn (item :: rest) ⟨⟩ body).run state =
          (forIn rest ⟨⟩ body).run ((body item ⟨⟩).run state).2 := by
      intro body goes state
      have value := goes state
      rw [List.forIn_cons, StateT.run_bind]
      cases hit : (body item ⟨⟩).run state with
      | mk found final =>
        rw [hit] at value
        cases value
        rfl
    rw [split (yields item).1, split (yields item).2]
    refine ⟨last, List.Subset.trans subset wider, final, grows.trans onward, done, result, ?_⟩
    intro part member
    rw [List.flatMap_cons] at member
    exact (List.mem_append.mp member).elim (fun old => (seen part old).grows onward) (later part)

/-- Lower a list of expressions to texts in one scope. -/
theorem Step.mapEach {step other : α → StateM LowerState String} {parts : α → List Part} :
    ∀ {items : List α} {context : Pairs → LowerState → Prop},
      (∀ item ∈ items, ∀ {context}, Step layout env env context (parts item) (step item)
        (other item)) → Step layout env env context (items.flatMap parts) (items.mapM step)
          (items.mapM other)
  | [], _, _ => by
    simp only [List.mapM_nil]
    exact Step.pure (first := ([] : List String)) (second := []) fun _ _ _ => .nil
  | item :: rest, _, steps => by
    simp only [List.mapM_cons, List.flatMap_cons]
    refine Step.chain (steps item (by simp)) fun first second => ?_
    refine Step.weaken (fewer := rest.flatMap parts) (parts := rest.flatMap parts ++ [])
      (Step.chain (Step.mapEach fun other member => steps other (List.mem_cons_of_mem _ member))
        fun _ _ => Step.pure fun _ _ held => ?_) (fun _ _ held => held) (by simp)
    exact .cons held.2.1 held.1

section Names

/-- A name that shadows others with the same name. -/
theorem lookup_cons {ty : Ty} {name found : String} :
    (((name, ty) :: env).lookup found) = if found == name then some ty else env.lookup found := by
  cases same : found == name <;> simp [List.lookup, same]

/-- Read a value under a name that nothing has used. -/
theorem Step.read {first other : StateM LowerState PUnit} {name : String} {ty : Ty}
    (still : Still first) (twin : Twin layout Anywhere context first other)
    (fresh : env.lookup name = none) (plain : ∀ length, ty ≠ .bytes length)
    (learnt : ∀ state, Typed ty ("%input_" ++ name) (first.run state).2) :
    Step layout env ((name, ty) :: env) context [] first other := by
  intro one two pairs bound matched holds
  obtain ⟨more, subset, traced, grows, done, result⟩ :=
    twin one two pairs trivial bound.traced matched holds
  have kept := here_stays still one bound.toHere traced grows
  obtain ⟨aliases, byteAliases⟩ := still one
  have absent : one.aliases.lookup name = none := by
    cases held : one.aliases.lookup name with
    | none => rfl
    | some text =>
      have known := bound.known _ (ScalarValidationMeaning.lookup_member held)
      rw [fresh] at known
      cases known
  refine ⟨more, subset, ⟨⟨traced, ?_, ?_⟩, ?_⟩, grows, done, result, by simp⟩
  · intro found other typed
    rw [lookup_cons] at typed
    split at typed
    · next same =>
      cases eq_of_beq same
      cases typed
      rw [aliases, absent]
      exact learnt one
    · exact kept.scope.values found other typed
  · intro found length value typed held
    rw [lookup_cons] at typed
    split at typed
    · exact absurd (Option.some.inj typed) (plain length)
    · exact kept.scope.bytes found length value typed held
  · intro entry member
    rw [aliases] at member
    rw [lookup_cons]
    split
    · rfl
    · exact bound.known entry member

/-- Steps that end by naming a value whose type promises nothing. -/
theorem Step.naming {first other : StateM LowerState PUnit} {name : String} {ty : Ty}
    (names : Names name first) (twin : Twin layout (Here layout env) context first other)
    (plain : (∀ length, ty ≠ .bytes length) ∧ (∀ maximum, ty ≠ .uint maximum) ∧ ty ≠ .bool) :
    Step layout env ((name, ty) :: env) context [] first other := by
  intro one two pairs bound matched holds
  obtain ⟨more, subset, traced, grows, done, result⟩ :=
    twin one two pairs bound.toHere bound.traced matched holds
  obtain ⟨⟨text, aliases⟩, byteAliases⟩ := names one
  refine ⟨more, subset, ⟨⟨traced, ?_, ?_⟩, ?_⟩, grows, done, result, by simp⟩
  · intro found kind typed
    rw [lookup_cons] at typed
    split at typed
    · cases typed
      exact .silent plain.2
    · next other =>
      rw [aliases]
      simp only [List.lookup, other]
      exact (bound.scope.values found kind typed).grows grows
  · intro found length value typed held
    rw [lookup_cons] at typed
    split at typed
    · exact absurd (Option.some.inj typed) (plain.1 length)
    · rw [byteAliases] at held
      exact (bound.scope.bytes found length value typed held).grows grows
  · intro entry member
    rw [aliases] at member
    rw [lookup_cons]
    split
    · rfl
    · next other =>
      rcases List.mem_cons.mp member with same | old
      · cases same
        simp at other
      · exact bound.known entry old

/-- Name a value whose type says what it holds. -/
theorem Step.alias (name : String) {value paired : String} {ty : Ty}
    (plain : ∀ length, ty ≠ .bytes length) :
    Step layout env ((name, ty) :: env)
      (fun pairs state => Linked pairs value paired ∧ Typed ty value state) []
      (insertAlias name value) (insertAlias name paired) := by
  intro one two pairs bound matched holds
  obtain ⟨link, typed⟩ := holds pairs one (List.Subset.refl _) (.refl _)
  have here := bound.toHere.scalar name value plain (link.below matched).1 typed
  refine ⟨pairs, List.Subset.refl _, ⟨here, fun entry member => ?_⟩,
    ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩,
    matched.scoped (.cons ⟨rfl, link⟩ matched.aliases) matched.byteAliases, trivial, by simp⟩
  rw [lookup_cons]
  split
  · rfl
  · next other =>
    rcases List.mem_cons.mp member with same | old
    · cases same
      simp at other
    · exact bound.known entry old

/-- Name a byte string. -/
theorem Step.byteAlias (name : String) {value paired : ByteOperands} (length : Nat) :
    Step layout env ((name, .bytes length) :: env)
      (fun pairs state => LinkedBytes pairs value paired ∧ Holds state length value) []
      (insertByteAlias name value) (insertByteAlias name paired) := by
  intro one two pairs bound matched holds
  obtain ⟨link, leaves⟩ := holds pairs one (List.Subset.refl _) (.refl _)
  have here := bound.toHere.byteString name (length := length) (value := value)
    (fun text member => have ⟨_, _, held⟩ := link.2.partner member; (held.below matched).1) leaves
  refine ⟨pairs, List.Subset.refl _, ⟨here, fun entry member => ?_⟩,
    ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => member⟩,
    matched.scoped matched.aliases (.cons ⟨rfl, link⟩ matched.byteAliases), trivial, by simp⟩
  rw [lookup_cons]
  split
  · rfl
  · exact bound.known entry member

end Names

end Noctium.Verification.ReuseTwin
