import proofs.EffectCallPlanRead

/-! The program of a plan is the instruction fields of its operations, evaluated over the values
that the host may see. A plan that fits the Impact rows of a circuit has the program that the
circuit publishes. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative
open Zkir (Constraint Witness)
open Zkir.Constraint (Holds)

def groupValue (ctx : EvalContext) (env : EvalEnv) (group : List (Expr .native)) :
    Option (List Scalar) :=
  group.mapM fun e => (e.eval ctx env).toOption.map scalar

def Item.active (ctx : EvalContext) (env : EvalEnv) (item : Item) : Option _root_.Bool :=
  match item.guard with
  | none => some Bool.true
  | some condition => (condition.eval ctx env).toOption

/-- The instructions of one entry. An entry whose condition is false gives none, and its operands
are not evaluated. -/
def Item.program (ctx : EvalContext) (env : EvalEnv) (item : Item) :
    Option (List (List Scalar)) := do
  let active ← item.active ctx env
  if active then item.op.fieldGroups.mapM (groupValue ctx env) else some []

def program (ctx : EvalContext) (env : EvalEnv) (items : List Item) :
    Option (List (List Scalar)) :=
  (items.mapM (Item.program ctx env)).map List.flatten

/-- The wire of one instruction field. A Bool is published as zero or one. -/
def partOf (steps : List Constraint) (Γ : Symbols) : Expr .native → Option Part
  | .select condition (.native 1) (.native 0) => do
    let f ← locate steps fuel Γ condition
    let .field a := f.rep | none
    return ⟨a, Bool.true⟩
  | .cast (source := .bool) .native condition => do
    let f ← locate steps fuel Γ condition
    let .field a := f.rep | none
    return ⟨a, Bool.true⟩
  | e => do
    let f ← locate steps fuel Γ e
    let .field a := f.rep | none
    return ⟨a, Bool.false⟩

/-- The wires of a value while `g` is one. A selection on `g` is then its first alternative. -/
def whileOn (steps : List Constraint) (g : Operand) : Symbols → {ty : Ty} → Expr ty → Option Rep
  | Γ, _, .letE (source := source) name value body => do
    let v ← locate steps fuel Γ value
    whileOn steps g ((name, (source, v.rep)) :: Γ) body
  | Γ, _, .select condition yes no => do
    let c ← locate steps fuel Γ condition
    guard (c.rep = .field g)
    discard (locate steps fuel Γ no)
    whileOn steps g Γ yes
  | Γ, _, e => (locate steps fuel Γ e).map (·.rep)

/-- The wire of one field of an active instruction. -/
def fieldOf (steps : List Constraint) (Γ : Symbols) (g : Operand) (e : Expr .native) : Option Part :=
  match partOf steps Γ e with
  | some p => some p
  | none => match e with
    | .bytesField (length := 32) value index => do
      let .bytes hi lo ← whileOn steps g Γ value | none
      match index with
      | 0 => return ⟨hi, Bool.false⟩
      | 1 => return ⟨lo, Bool.false⟩
      | _ => none
    | .letE (source := source) _ value (.native 0) =>
      if source = .bytes 0 ∧ emptyLiteral value then some (lit 0) else none
    | _ => none

def carried (steps : List Constraint) (Γ : Symbols) (g : Operand) :
    List (Expr .native) → List Operand → _root_.Bool
  | [], [] => Bool.true
  | e :: es, a :: as' => (match fieldOf steps Γ g e with
    | some p => carries steps g p a
    | none => Bool.false) && carried steps Γ g es as'
  | _, _ => Bool.false

/-- One Impact row for each instruction, in order. The rows that follow are returned. -/
def rowsOf (steps : List Constraint) (Γ : Symbols) (g : Operand) : List (List (Expr .native)) →
    List (Operand × List Operand) → Option (List (Operand × List Operand))
  | [], rows => some rows
  | group :: groups, (h, fields) :: rows =>
    if g = h ∧ carried steps Γ g group fields then rowsOf steps Γ g groups rows else none
  | _, _ => none

def guardWire (steps : List Constraint) (Γ : Symbols) : Option (Expr .bool) → Option Operand
  | none => some (.immediate one)
  | some condition => do
    let f ← locate steps fuel Γ condition
    let .field g := f.rep | none
    return g

def fits (steps : List Constraint) (Γ : Symbols) :
    List Item → List (Operand × List Operand) → _root_.Bool
  | [], rows => rows.isEmpty
  | item :: items, rows => match guardWire steps Γ item.guard with
    | some g => match rowsOf steps Γ g item.op.fieldGroups rows with
      | some rest => fits steps Γ items rest
      | none => Bool.false
    | none => Bool.false

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Constraint} {Γ : Symbols}
  {env : EvalEnv}

theorem field_native {a : Operand} {v : Nat}
    (is : (Rep.field a).Is ctx w .native v) : a.read w.native = scalar v := by
  rw [← show (a.read w.native).val = v from is, scalar_val]

private theorem partOf_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env)
    {e : Expr .native} {p : Part} (found : partOf steps Γ e = some p) :
    ∃ v, e.eval ctx env = .ok v ∧ p.read w = scalar v ∧ p.Fine w := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  unfold partOf at found
  split at found
  · rename_i condition
    obtain ⟨⟨rep, _, _⟩, located, found⟩ := Option.bind_eq_some_iff.mp found
    cases rep <;> cases found
    obtain ⟨b, value, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (.inl rows)
    have wired : _ = bit b := is
    have positive : 1 < ctx.modulus := by rw [modulus]; decide
    refine ⟨if b then 1 else 0, ?_, ?_, fun _ => ?_⟩
    · rw [Expr.eval, value, Expr.eval, Expr.eval]
      simp [positive, Nat.lt_trans Nat.zero_lt_one positive, Bind.bind, Except.bind, Pure.pure,
        Except.pure]
    · rw [Part.read, wired]; cases b <;> rfl
    · rw [Part.read, wired]; cases b <;> simp [bit]
  · rename_i condition
    obtain ⟨⟨rep, _, _⟩, located, found⟩ := Option.bind_eq_some_iff.mp found
    cases rep <;> cases found
    obtain ⟨b, value, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (.inl rows)
    have wired : _ = bit b := is
    have positive : 1 < ctx.modulus := by rw [modulus]; decide
    refine ⟨if b then 1 else 0, ?_, ?_, fun _ => ?_⟩
    · have shape : (Expr.cast .native condition).eval ctx env =
          (condition.eval ctx env >>= fun b => if (if b then 1 else 0) < ctx.modulus then
            Except.ok (if b then 1 else 0) else .error "noncanonical scalar conversion") := by
        rw [Expr.eval]; rfl
      rw [shape, value]
      cases b <;> simp [positive, Nat.lt_trans Nat.zero_lt_one positive, Bind.bind, Except.bind]
    · rw [Part.read, wired]; cases b <;> rfl
    · rw [Part.read, wired]; cases b <;> simp [bit]
  · obtain ⟨⟨rep, _, _⟩, located, found⟩ := Option.bind_eq_some_iff.mp found
    cases rep <;> cases found
    obtain ⟨v, value, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (.inl rows)
    exact ⟨v, value, field_native is, by simp [Part.Fine]⟩

private theorem ok_bind {α β : Type} {x : Except String α} {g : α → Except String β} {a : α}
    (h : x = .ok a) : (x >>= g) = g a := by rw [h]; rfl

private theorem whileOn_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) {g : Operand}
    (active : g.read w.native = one) {ty : Ty} {e : Expr ty} {rep : Rep}
    (bound : Bound ctx w Γ env) (found : whileOn steps g Γ e = some rep) :
    ∃ v, e.eval ctx env = .ok v ∧ rep.Is ctx w ty v := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  fun_induction whileOn steps g Γ e generalizing env with
  | case1 Γ ty source name value body ih =>
    obtain ⟨f, located, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨u, first, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (.inl rows)
    obtain ⟨v, second, holds⟩ := ih f (env := (name, Value.pack source u) :: env) (by
      intro other found_ rep_ at_
      rw [List.lookup_cons] at at_ ⊢
      cases same : other == name <;> rw [same] at at_
      · exact bound other found_ rep_ at_
      · cases at_; exact ⟨u, rfl, is⟩) found
    exact ⟨v, by rw [Expr.eval, ok_bind first, second], holds⟩
  | case2 Γ ty condition yes no ih =>
    obtain ⟨c, located, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, same, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, other, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, blank, _⟩ := Option.map_eq_some_iff.mp other
    have same : c.rep = .field g := by simpa [guard] using same
    obtain ⟨b, picked, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (.inl rows)
    obtain ⟨z, unused, _⟩ := locate_sound (hash := hash) modulus defined blank bound (.inl rows)
    obtain ⟨v, value, holds⟩ := ih bound found
    rw [same] at is
    have on : b = Bool.true := by
      have wired : g.read w.native = bit b := is
      rw [active] at wired
      cases b
      · exact absurd wired.symm zero_ne_one
      · rfl
    subst on
    exact ⟨v, by rw [Expr.eval, ok_bind picked, ok_bind value, ok_bind unused]; rfl, holds⟩
  | case3 Γ ty e =>
    obtain ⟨f, located, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨v, value, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (.inl rows)
    exact ⟨v, value, is⟩

private theorem empty_value {ty : Ty} {e : Expr ty} (none_ : ty = .bytes 0)
    (literal : emptyLiteral e = Bool.true) : ∃ v, e.eval ctx env = .ok v := by
  cases e <;> try contradiction
  rename_i values
  cases List.isEmpty_iff.mp literal
  cases none_
  exact ⟨[], by simp [Expr.eval, Pure.pure, Except.pure]⟩

private theorem limb_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) {value : Expr (.bytes 32)} {v : List Nat}
    {hi lo a : Operand} {index : Nat} (known : value.eval ctx env = .ok v)
    (is : (Rep.bytes hi lo).Is ctx w (.bytes 32) v)
    (picked : (index = 0 ∧ a = hi) ∨ (index = 1 ∧ a = lo)) :
    ∃ n, (Expr.bytesField value index).eval ctx env = .ok n ∧ a.read w.native = scalar n := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  let Γ : Symbols := [("value", (.bytes 32, .bytes hi lo))]
  let single : EvalEnv := [("value", Value.pack (.bytes 32) v)]
  have bound : Bound ctx w Γ single := by
    intro name ty rep at_
    rw [List.lookup_cons] at at_ ⊢
    cases same : name == "value" <;> rw [same] at at_
    · cases at_
    · cases at_; exact ⟨v, rfl, is⟩
  have whole : locate steps fuel Γ (.ref (ty := .bytes 32) "value") =
      some ⟨.bytes hi lo, [], []⟩ := rfl
  obtain ⟨u, named, _⟩ := locate_sound (hash := hash) modulus defined whole bound (.inl rows)
  have same : u = v := by
    rw [Expr.eval] at named
    simp only [single, List.lookup_cons, beq_self_eq_true, Value.pack, Value.as] at named
    repeat' split at named
    all_goals try contradiction
    rename_i shown _
    split at shown <;> try contradiction
    cases shown
    exact (Except.ok.inj named).symm
  subst same
  have limb : locate steps fuel Γ (.bytesField (.ref (ty := .bytes 32) "value") index) =
      some ⟨.field a, [], []⟩ := by
    rcases picked with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  obtain ⟨n, part, wired, _⟩ := locate_sound (hash := hash) modulus defined limb bound (.inl rows)
  refine ⟨n, ?_, field_native wired⟩
  rw [Expr.eval, ok_bind named] at part
  rw [Expr.eval, ok_bind known]
  exact part

private theorem fieldOf_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env) {g : Operand}
    (active : g.read w.native = one) {e : Expr .native} {p : Part}
    (found : fieldOf steps Γ g e = some p) :
    ∃ v, e.eval ctx env = .ok v ∧ p.read w = scalar v ∧ p.Fine w := by
  unfold fieldOf at found
  split at found
  · rename_i located
    cases found
    exact partOf_sound modulus rows bound located
  · split at found <;> try contradiction
    · rename_i value index
      obtain ⟨rep, located, found⟩ := Option.bind_eq_some_iff.mp found
      cases rep <;> try contradiction
      rename_i hi lo
      obtain ⟨v, known, is⟩ := whileOn_sound modulus rows active bound located
      dsimp only at found
      split at found <;> cases found
      · obtain ⟨n, part, wired⟩ := limb_sound modulus rows known is (.inl ⟨rfl, rfl⟩)
        exact ⟨n, part, wired, by simp [Part.Fine]⟩
      · obtain ⟨n, part, wired⟩ := limb_sound modulus rows known is (.inr ⟨rfl, rfl⟩)
        exact ⟨n, part, wired, by simp [Part.Fine]⟩
    · rename_i value _
      rw [Option.ite_none_right_eq_some] at found
      obtain ⟨⟨none_, literal⟩, found⟩ := found
      cases found
      obtain ⟨v, known⟩ := empty_value (ctx := ctx) (env := env) none_ literal
      have positive : 0 < ctx.modulus := by rw [modulus]; decide
      refine ⟨0, ?_, rfl, by simp [Part.Fine]⟩
      rw [Expr.eval, ok_bind known, Expr.eval]
      simp [positive, Pure.pure, Except.pure]

private theorem carried_sound (modulus : ctx.modulus = Field.modulus)
    (rows : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env) {g : Operand}
    (active : g.read w.native = one) {group : List (Expr .native)} {fields : List Operand}
    (ok : carried steps Γ g group fields = Bool.true) :
    groupValue ctx env group = some (fields.map (·.read w.native)) := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (rows step inside)
  induction group generalizing fields with
  | nil => cases fields <;> first | rfl | contradiction
  | cons e group ih =>
    cases fields with
    | nil => contradiction
    | cons a fields =>
      rw [carried, Bool.and_eq_true] at ok
      obtain ⟨here, others⟩ := ok
      split at here <;> try contradiction
      rename_i p found
      obtain ⟨v, value, reads, fine⟩ := fieldOf_sound modulus rows bound active found
      have next := ih others
      unfold groupValue at next ⊢
      rw [List.mapM_cons, next, value]
      simp [Except.toOption, carries_read defined here fine active, reads]

private theorem rowsOf_sound (modulus : ctx.modulus = Field.modulus)
    (holds : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env) {g : Operand}
    {groups : List (List (Expr .native))} {rows rest : List (Operand × List Operand)}
    (ok : rowsOf steps Γ g groups rows = some rest) :
    ∃ front, rows.filterMap (readRow w) = front ++ rest.filterMap (readRow w) ∧
      (g.read w.native = one → groups.mapM (groupValue ctx env) = some front) ∧
      (g.read w.native ≠ one → front = []) := by
  induction groups generalizing rows with
  | nil => cases ok; exact ⟨[], rfl, fun _ => rfl, fun _ => rfl⟩
  | cons group groups ih =>
    cases rows with
    | nil => contradiction
    | cons row rows =>
      obtain ⟨h, fields⟩ := row
      rw [rowsOf] at ok
      split at ok <;> try contradiction
      rename_i same
      obtain ⟨rfl, same⟩ := same
      obtain ⟨front, eq, on, off⟩ := ih ok
      by_cases active : g.read w.native = one
      · refine ⟨fields.map (·.read w.native) :: front, ?_, fun _ => ?_, fun no => absurd active no⟩
        · rw [List.filterMap_cons, readRow, ite_eq_left active, eq]; rfl
        · rw [List.mapM_cons, carried_sound modulus holds bound active same, on active]; rfl
      · refine ⟨front, ?_, fun yes => absurd yes active, off⟩
        rw [List.filterMap_cons, readRow, ite_eq_right active, eq]

/-- A plan whose operations fit the Impact rows gives the program that the circuit publishes. -/
theorem fits_sound (modulus : ctx.modulus = Field.modulus)
    (holds : ∀ step ∈ steps, Holds ctx hash w step) (bound : Bound ctx w Γ env)
    {items : List Item} {rows : List (Operand × List Operand)}
    (ok : fits steps Γ items rows = Bool.true) :
    program ctx env items = some (rows.filterMap (readRow w)) := by
  have defined : ∀ step ∈ steps, Defines ctx w step := fun step inside =>
    defines_of_holds (hash := hash) (holds step inside)
  induction items generalizing rows with
  | nil =>
    cases List.isEmpty_iff.mp ok
    rfl
  | cons item items ih =>
    rw [fits] at ok
    split at ok <;> try contradiction
    rename_i g wired
    split at ok <;> try contradiction
    rename_i rest split_
    obtain ⟨front, eq, on, off⟩ := rowsOf_sound modulus holds bound split_
    have condition : ∃ b, item.active ctx env = some b ∧ g.read w.native = bit b := by
      unfold Item.active
      cases found : item.guard with
      | none => rw [found] at wired; cases wired; exact ⟨Bool.true, rfl, rfl⟩
      | some c =>
        rw [found] at wired
        obtain ⟨⟨rep, _, _⟩, located, wired⟩ := Option.bind_eq_some_iff.mp wired
        cases rep <;> cases wired
        obtain ⟨b, value, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
          (.inl holds)
        exact ⟨b, by simp [value, Except.toOption], is⟩
    obtain ⟨b, guarded, flag⟩ := condition
    have here : item.program ctx env = some front := by
      unfold Item.program
      rw [guarded]
      cases b
      · rw [off (by rw [flag]; decide)]; rfl
      · exact on (by rw [flag]; rfl)
    have next := ih ok
    unfold program at next ⊢
    rw [List.mapM_cons, here]
    obtain ⟨parts, ran, flat⟩ := Option.map_eq_some_iff.mp next
    rw [ran, eq, ← flat]
    rfl

end Noctium.EffectCall
