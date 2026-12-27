import proofs.EffectCallAgree

/-! Reads that bind every field of a record: a cell or map entry that holds a record, and the head
of a list. One instruction compares all fields at once. The source adds the fields behind the
earlier bindings, so a field needs a name that no earlier binding has. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)

/-- One value that a read bound. An inactive read binds a default value. -/
structure Seen where
  name : String
  ty : Ty
  value : ty.Denote
  active : _root_.Bool

def Seen.field (e : Seen) : String × Ty := (e.name, e.ty)
def Seen.packed (e : Seen) : Value := Value.pack e.ty e.value
def Seen.entry (e : Seen) : String × Value := (e.name, e.packed)

/-- The names and types that a record read binds, in field order. -/
def bindsAll : Effect → Option (List (String × Ty))
  | .readCompositePath _ _ _ _ fields | .readRecordMapComposite _ _ _ _ fields _
  | .listHead _ _ _ _ fields => some fields
  | _ => none

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step}
  {decls : List StateDecl} {Γ : Symbols} {env : EvalEnv} {state : LedgerState}
  {below : List (_root_.Bool × Node)} {xs : List Node} {root : LedgerValue} {ks : List Value}
  {name dst : String} {keys : List PathKey} {fields : List (String × Ty)}

/-! ### Source values -/

/-- Give stored values the names and types of the fields. -/
def bindAll (ctx : EvalContext) : List (String × Ty) → List Value → Option (List Seen)
  | [], [] => some []
  | (name, ty) :: rest, raw :: vs => (raw.as ty).bind fun t =>
    if (evaluator% canonical) ctx ty t then
      (bindAll ctx rest vs).map (⟨name, ty, t, Bool.true⟩ :: ·)
    else none
  | _, _ => none

private theorem fields_result (g : (String × Ty) × Value → Except String (String × Value))
    (same : ∀ name ty raw, result (g ((name, ty), raw)) = (raw.as ty).bind fun t =>
      if (evaluator% canonical) ctx ty t then some (name, Value.pack ty t) else none)
    {vs : List Value} (long : vs.length = fields.length) :
    result ((fields.zip vs).mapM g) = (bindAll ctx fields vs).map (·.map Seen.entry) := by
  induction fields generalizing vs with
  | nil => cases List.length_eq_zero_iff.mp long; rfl
  | cons field rest ih =>
    cases vs with
    | nil => cases long
    | cons raw vs =>
      have next := ih (Nat.succ.inj long)
      have here := same field.1 field.2 raw
      rw [List.zip_cons_cons, List.mapM_cons]
      dsimp only [bindAll]
      have refused (none_ : result (g ((field.1, field.2), raw)) = none) :
          result (g (field, raw) >>= fun b => do
            let bs ← (rest.zip vs).mapM g
            pure (b :: bs)) = none := by
        revert none_
        change result (g (field, raw)) = none → _
        cases g (field, raw) with
        | error _ => exact fun _ => rfl
        | ok _ => nofun
      cases typed : raw.as field.2 with
      | none =>
        rw [typed] at here
        exact refused here
      | some t =>
        simp only [typed, Option.bind_some] at here ⊢
        cases good : (evaluator% canonical) ctx field.2 t with
        | «false» =>
          rw [good] at here
          exact refused here
        | «true» =>
          rw [good] at here
          rw [show g (field, raw) = _ from result_some.mp here]
          cases ran : (rest.zip vs).mapM g with
          | error _ =>
            rw [ran] at next
            have := (Option.map_eq_none_iff.mp next.symm)
            simp only [this, ite_true]
            rfl
          | ok _ =>
            rw [ran] at next
            obtain ⟨log, tail, eq⟩ := Option.map_eq_some_iff.mp next.symm
            simp only [tail, ite_true, Option.map_some, List.map_cons, eq]
            rfl

private theorem bindAll_long {vs : List Value} (long : vs.length ≠ fields.length) :
    bindAll ctx fields vs = none := by
  induction fields generalizing vs with
  | nil => cases vs <;> first | rfl | exact absurd rfl long
  | cons field rest ih =>
    cases vs with
    | nil => rfl
    | cons raw vs =>
      dsimp only [bindAll]
      rw [ih (fun eq => long (congrArg Nat.succ eq))]
      cases raw.as field.2 with
      | none => rfl
      | some t => simp only [Option.bind_some, Option.map_none]; split <;> rfl

private theorem bindings_result (vs : List Value) (a b : String) :
    result ((evaluator% checkedRecordBindings) ctx fields vs a b) =
      (bindAll ctx fields vs).map (·.map Seen.entry) := by
  unfold_evaluator checkedRecordBindings
  by_cases long : vs.length = fields.length
  · simp only [long, beq_self_eq_true, ite_true]
    refine fields_result _ (fun name ty raw => ?_) long
    dsimp only
    cases raw.as ty with
    | none => rfl
    | some t =>
      simp only [Option.bind_some]
      cases (evaluator% canonical) ctx ty t <;> rfl
  · simp only [beq_eq_false_iff_ne.mpr long, bindAll_long long]
    rfl

/-- Bound fields are canonical and keep their names, types and order. -/
theorem bindAll_typed {vs : List Value} {log : List Seen}
    (bound : bindAll ctx fields vs = some log) :
    log.map Seen.field = fields ∧ ∀ e ∈ log, e.active = Bool.true ∧
      (evaluator% canonical) ctx e.ty e.value = Bool.true := by
  induction fields generalizing vs log with
  | nil => cases vs <;> cases bound; exact ⟨rfl, nofun⟩
  | cons field rest ih =>
    cases vs with
    | nil => cases bound
    | cons raw vs =>
      obtain ⟨t, _, bound⟩ := Option.bind_eq_some_iff.mp bound
      split at bound <;> try contradiction
      obtain ⟨more, tail, rfl⟩ := Option.map_eq_some_iff.mp bound
      obtain ⟨names, all⟩ := ih tail
      exact ⟨by rw [List.map_cons, names]; rfl, List.forall_mem_cons.mpr ⟨⟨rfl, ‹_›⟩, all⟩⟩

/-- Every encoded record of these types can be bound. -/
private theorem bindAll_encoded (modulus : ctx.modulus = Field.modulus) {vs : List Value}
    {c : Cell} (enc : encodeFields (fields.map Prod.snd) vs = some c) :
    ∃ log, bindAll ctx fields vs = some log ∧ log.map Seen.packed = vs := by
  induction fields generalizing vs c with
  | nil => cases vs <;> cases enc; exact ⟨[], rfl, rfl⟩
  | cons field rest ih =>
    cases vs with
    | nil => cases enc
    | cons raw vs =>
      obtain ⟨_, _, _, _, eq, one, more, _⟩ := encodeFields_cons enc
      cases eq
      obtain ⟨t, rfl, typed, canon⟩ := encodeValue_typed (ctx := ctx) modulus one
      obtain ⟨log, tail, same⟩ := ih more
      refine ⟨⟨field.1, field.2, t, Bool.true⟩ :: log, ?_, by rw [List.map_cons, same]; rfl⟩
      dsimp only [bindAll]
      rw [typed, Option.bind_some, ite_eq_left canon, tail]
      rfl

/-! ### Source effects -/

/-- The fields of the record at a path. -/
def recordAt (root : LedgerValue) (ks : List Value) (type : Types.CompositeType) :
    Option (List Value) :=
  match (evaluator% treeLookup) root ks with
  | some (.composite found vs) => if found = type then some vs else none
  | _ => none

/-- The fields of the first entry of the list at a path. -/
def headAt (root : LedgerValue) (ks : List Value) : Option (List Value) :=
  match (evaluator% treeLookup) root ks with
  | some (.list entries) => entries.head?
  | _ => none

/-- The outcome of a read that found these fields. -/
def gathered (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (fields : List (String × Ty)) (found : Option (List Value)) :
    Option (EvalEnv × LedgerState) :=
  (found.bind (bindAll ctx fields)).map fun log => (env ++ log.map Seen.entry, state)

private theorem type_beq (a b : Types.CompositeType) : (a == b) = decide (a = b) := by
  by_cases same : a = b <;> simp [same]

/-- The part of a record read that follows the lookup. -/
private theorem bind_result (vs : List Value) (a b : String) :
    result ((evaluator% checkedRecordBindings) ctx fields vs a b >>= fun bs =>
      Except.ok (env ++ bs, state)) = gathered ctx env state fields (some vs) := by
  have bound := bindings_result (ctx := ctx) (fields := fields) vs a b
  unfold gathered
  rw [Option.bind_some]
  revert bound
  generalize (evaluator% checkedRecordBindings) ctx fields vs a b = r
  cases r <;> cases bindAll ctx fields vs <;> intro bound <;> cases bound <;> rfl

theorem act_readCompositePath {type : Types.CompositeType}
    (path : Keys ctx env keys ks) (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.readCompositePath name dst keys type fields)) =
      gathered ctx env state fields (recordAt root ks type) := by
  unfold act recordAt
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeLookup) root ks with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    rename_i found vs
    simp only [type_beq, decide_eq_true_eq]
    by_cases same : found = type
    · simp only [same, ite_true]
      exact bind_result ..
    · simp only [same, ite_false]
      rfl

theorem act_readRecordMapComposite {type : Types.CompositeType}
    {values : List LedgerFieldExpr} {parents : List Value} {last : Value}
    (path : Entry ctx env keys values parents last) (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.readRecordMapComposite name dst type values fields keys)) =
      gathered ctx env state fields (recordAt root (parents ++ [last]) type) := by
  rw [act_entry rfl]
  unfold runEffectWithEnv recordAt
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path.path,
    path.last, bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeLookup) root (parents ++ [last]) with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    rename_i found vs
    simp only [type_beq, decide_eq_true_eq]
    by_cases same : found = type
    · simp only [same, ite_true]
      exact bind_result ..
    · simp only [same, ite_false]
      rfl

theorem act_listHead {type : Types.CompositeType}
    (path : Keys ctx env keys ks) (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.listHead name dst keys type fields)) =
      gathered ctx env state fields (headAt root ks) := by
  unfold act headAt
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator listPayloadAt
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeLookup) root ks with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    rename_i entries
    cases entries with
    | nil => rfl
    | cons vs rest => exact bind_result ..

/-- A record read that ran added canonical fields behind the earlier bindings. -/
theorem act_fields {effect : Effect} {out : EvalEnv × LedgerState}
    (binds : bindsAll effect = some fields) (ran : act ctx env state effect = .ok out) :
    ∃ log : List Seen, out.1 = env ++ log.map Seen.entry ∧ log.map Seen.field = fields ∧
      ∀ e ∈ log, e.active = Bool.true ∧ (evaluator% canonical) ctx e.ty e.value = Bool.true := by
  have open_ {found : Option (List Value)}
      (acted : result (act ctx env state effect) = gathered ctx env state fields found) :
      ∃ log : List Seen, out.1 = env ++ log.map Seen.entry ∧ log.map Seen.field = fields ∧
        ∀ e ∈ log, e.active = Bool.true ∧
          (evaluator% canonical) ctx e.ty e.value = Bool.true := by
    rw [result_some.mpr ran] at acted
    obtain ⟨log, bound, rfl⟩ := Option.map_eq_some_iff.mp acted.symm
    obtain ⟨_, _, bound⟩ := Option.bind_eq_some_iff.mp bound
    exact ⟨log, rfl, bindAll_typed bound⟩
  cases effect
  case readCompositePath name _ _ _ _ =>
    cases binds
    obtain ⟨ks, path⟩ := ran_path rfl ran
    cases at_ : state.trees.lookup name with
    | some root => exact open_ (act_readCompositePath path at_)
    | none =>
      revert ran
      unfold act
      unfold_evaluator runGuardedActiveEffect
      simp only [at_, show (evaluator% evaluatePath) ctx env _ = _ from path, bind,
        Except.bind]
      exact nofun
  case listHead name _ _ _ _ =>
    cases binds
    obtain ⟨ks, path⟩ := ran_path rfl ran
    cases at_ : state.trees.lookup name with
    | some root => exact open_ (act_listHead path at_)
    | none =>
      revert ran
      unfold act
      unfold_evaluator runGuardedActiveEffect
      simp only [at_, show (evaluator% evaluatePath) ctx env _ = _ from path, bind,
        Except.bind]
      exact nofun
  case readRecordMapComposite name _ _ _ _ _ =>
    cases binds
    obtain ⟨parents, last, path⟩ := ran_entry rfl ran
    cases at_ : state.trees.lookup name with
    | some root => exact open_ (act_readRecordMapComposite path at_)
    | none =>
      revert ran
      rw [act_entry rfl]
      unfold runEffectWithEnv
      simp only [at_, bind, Except.bind]
      exact nofun
  all_goals cases binds

/-! ### Compilation -/

/-- The located reads of a record, the operands of its path and the instructions. -/
structure Bundle where
  used : Cells
  gets : List Read
  syms : List Sym

/-- Locate each field and join the fields into one cell. -/
def readAll (steps : List Step) : List (String × Ty) → Option (List Read × SymCell)
  | [] => some ([], ⟨[], []⟩)
  | (name, ty) :: rest => do
    let r ← readOf steps name ty
    let c ← cellOf r.ty r.rep
    let (rs, d) ← readAll steps rest
    return (r :: rs, ⟨c.tags ++ d.tags, c.parts ++ d.parts⟩)

def gatherRecord (steps : List Step) (decls : List StateDecl) (name : String) (used : Cells)
    (type : Types.CompositeType) (fields : List (String × Ty)) : Option Bundle := do
  let (i, s) ← place decls name .tree used.tys
  let .record found tys := s | none
  guard (found = type ∧ tys = fields.map Prod.snd)
  let (gets, whole) ← readAll steps fields
  return ⟨used, gets, load (slotSym i :: used.cells) [.popeq Bool.false whole]⟩

/-- The head of a list is its first node. -/
def gatherHead (steps : List Step) (decls : List StateDecl) (name : String) (used : Cells)
    (fields : List (String × Ty)) : Option Bundle := do
  let (i, s) ← place decls name .tree used.tys
  guard (s = .list (fields.map Prod.snd))
  let (gets, whole) ← readAll steps fields
  return ⟨used, gets, load (slotSym i :: used.cells)
    [.index Bool.false [itemSym 0], .popeq Bool.false whole]⟩

/-- The rows and instructions of an effect that binds a record. -/
def compileGather (steps : List Step) (decls : List StateDecl) (Γ : Symbols) :
    Effect → Option Bundle
  | .readCompositePath name _ keys type fields => do
    gatherRecord steps decls name (← locateKeys steps Γ keys) type fields
  | .readRecordMapComposite name _ type values fields keys => do
    gatherRecord steps decls name (← locateEntry steps Γ keys values) type fields
  | .listHead name _ keys _ fields => do
    gatherHead steps decls name (← locateKeys steps Γ keys) fields
  | _ => none

/-! ### Transcript values -/

/-- The wires of each read carry the value that the log records. -/
inductive Held (ctx : EvalContext) (hash : Hash) (w : Witness) : List Read → List Seen → Prop
  | nil : Held ctx hash w [] []
  | cons {r : Read} {rs : List Read} {log : List Seen} {u : r.ty.Denote} {active : _root_.Bool}
      (kind : hosted r.ty = Bool.true) (has : r.Has ctx hash w u) (more : Held ctx hash w rs log) :
      Held ctx hash w (r :: rs) (⟨r.name, r.ty, u, active⟩ :: log)

theorem readAll_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) {gets : List Read} {whole : SymCell}
    (found : readAll steps fields = some (gets, whole))
    (good : (∀ step ∈ steps, Holds ctx hash w step) ∨
      ∀ field ∈ fields, ∃ v, Carried ctx w field.1 field.2 v) :
    ∃ log, Held ctx hash w gets log ∧ log.map Seen.field = fields ∧
      (∀ e ∈ log, e.active = Bool.true) ∧
      encodeFields (fields.map Prod.snd) (log.map Seen.packed) = some (whole.read w) ∧
      ∀ p ∈ whole.parts, p.Fine w := by
  induction fields generalizing gets whole with
  | nil => cases found; exact ⟨[], .nil, rfl, nofun, rfl, nofun⟩
  | cons field rest ih =>
    obtain ⟨name, ty⟩ := field
    obtain ⟨r, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨c, shown, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨rs, d⟩, others, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    obtain ⟨rep, rows, bits, rfl, kind, u, has⟩ := readOf_sound (hash := hash) modulus defined
      one (good.imp id fun all => all _ List.mem_cons_self)
    obtain ⟨enc, fine⟩ := cellOf_sound shown has.is
    obtain ⟨log, held, names, active, more, all⟩ := ih others
      (good.imp id fun all field inside => all field (List.mem_cons_of_mem _ inside))
    refine ⟨⟨name, ty, u, Bool.true⟩ :: log, .cons kind has held, ?_,
      List.forall_mem_cons.mpr ⟨rfl, active⟩, ?_, List.forall_mem_append.mpr ⟨fine, all⟩⟩
    · rw [List.map_cons, names]; rfl
    · have here : encodeValue ty (Seen.packed ⟨name, ty, u, Bool.true⟩) = some (c.read w) := enc
      simp only [List.map_cons, encodeFields, here, more, Option.bind_some, Option.map_some,
        SymCell.read, List.map_append]

/-- The wires of a read carry one value. -/
private theorem held_unique (modulus : ctx.modulus = Field.modulus) {gets : List Read}
    {log other : List Seen} (held : Held ctx hash w gets log)
    (same : other.map Seen.field = log.map Seen.field)
    (carried : ∀ e ∈ other, Carried ctx w e.name e.ty e.value) :
    other.map Seen.packed = log.map Seen.packed := by
  induction held generalizing other with
  | nil => cases other <;> first | rfl | cases same
  | cons kind has _ ih =>
    cases other with
    | nil => cases same
    | cons e other =>
      obtain ⟨_, ty, v, _⟩ := e
      simp only [List.map_cons, List.cons.injEq, Seen.field, Prod.mk.injEq] at same
      obtain ⟨⟨rfl, rfl⟩, same⟩ := same
      obtain ⟨here, others⟩ := List.forall_mem_cons.mp carried
      cases carries_unique modulus kind here has.carries
      rw [List.map_cons, List.map_cons, ih same others]
      rfl

private theorem entries_eq {a b : List Seen} (names : a.map Seen.field = b.map Seen.field)
    (values : a.map Seen.packed = b.map Seen.packed) :
    a.map Seen.entry = b.map Seen.entry := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | cases names
  | cons x a ih =>
    cases b with
    | nil => cases names
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq] at names values ⊢
      have here : x.name = y.name := congrArg Prod.fst names.1
      exact ⟨Prod.ext here values.1, ih names.2 values.2⟩

private theorem entries_packed {a b : List Seen} (same : a.map Seen.entry = b.map Seen.entry) :
    a.map Seen.packed = b.map Seen.packed := by
  have := congrArg (List.map Prod.snd) same
  simpa [List.map_map, Function.comp_def, Seen.entry] using this

/-! ### Both sides -/

private theorem encodeFields_iff {tys : List Ty} {a b : List Value} {c d : Cell}
    (one : encodeFields tys a = some c) (two : encodeFields tys b = some d) :
    c = d ↔ a = b := by
  constructor
  · exact fun same => encodeFields_inj one two (congrArg Cell.limbs same)
  · rintro rfl
    rw [Option.some.inj (one.symm.trans two)]

/-- What both sides of a record read agree on. -/
structure Gathered (ctx : EvalContext) (hash : Hash) (w : Witness) (b : Bundle) (effect : Effect)
    (env : EvalEnv) (state : LedgerState) (m : Machine) (log : List Seen) : Prop where
  source : act ctx env state effect = .ok (env ++ log.map Seen.entry, state)
  names : bindsAll effect = some (log.map Seen.field)
  active : ∀ e ∈ log, e.active = Bool.true
  held : Held ctx hash w b.gets log
  rows : ∀ step ∈ b.used.rows, Holds ctx hash w step
  bits : ∀ a ∈ b.used.bits, a.read w.native = zero ∨ a.read w.native = one
  fine : ∀ s ∈ b.syms, s.Fine w
  moved : run (b.syms.map (·.op w)) m = some m

/-- The read ran on at least one side. On the source side the wires carry its values. -/
def GatherTried (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Step) (b : Bundle)
    (effect : Effect) (env : EvalEnv) (state : LedgerState) (m : Machine) : Prop :=
  ((∀ step ∈ steps, Holds ctx hash w step) ∧
    ((∀ s ∈ b.syms, s.Fine w) → ∃ last, run (b.syms.map (·.op w)) m = some last)) ∨
  (Coordinates ctx ∧ ∃ (log : List Seen) (next : LedgerState),
    act ctx env state effect = .ok (env ++ log.map Seen.entry, next) ∧
    bindsAll effect = some (log.map Seen.field) ∧ ∀ e ∈ log, Carried ctx w e.name e.ty e.value)

/-- The instructions compare the cell of the fields that a lookup found, and fail if it found
none. -/
private def Compares (tys : List Ty) (whole : Cell) (ops : List Op)
    (m : Machine) : Option (List Value) → Prop
  | none => run ops m = none
  | some vs => ∃ d, encodeFields tys vs = some d ∧
    run ops m = if d = whole then some m else none

/-- When the lookup finds a record, both sides hold its fields. When it finds none, both fail. -/
private theorem settle_all (modulus : ctx.modulus = Field.modulus) {b : Bundle} {effect : Effect}
    {m : Machine} {found : Option (List Value)} {log : List Seen} {whole : SymCell}
    (binds : bindsAll effect = some fields)
    (held : Held ctx hash w b.gets log) (names : log.map Seen.field = fields)
    (active : ∀ e ∈ log, e.active = Bool.true)
    (enc : encodeFields (fields.map Prod.snd) (log.map Seen.packed) = some (whole.read w))
    (ok : b.used.Ok ctx hash w) (fine : ∀ s ∈ b.syms, s.Fine w)
    (acted : result (act ctx env state effect) = gathered ctx env state fields found)
    (ran : Compares (fields.map Prod.snd) (whole.read w) (b.syms.map (·.op w)) m found)
    (tried : GatherTried ctx hash w steps b effect env state m) :
    Gathered ctx hash w b effect env state m log := by
  cases found with
  | none =>
    rcases tried with ⟨_, went⟩ | ⟨_, _, _, went, _⟩
    · obtain ⟨_, went⟩ := went fine
      cases ran.symm.trans went
    · rw [went] at acted; cases acted
  | some vs =>
    obtain ⟨d, stored, ran⟩ := ran
    have ran : run (b.syms.map (·.op w)) m =
        if vs = log.map Seen.packed then some m else none :=
      ran.trans (by simp only [encodeFields_iff stored enc])
    obtain ⟨here, bound, packed⟩ := bindAll_encoded (ctx := ctx) modulus stored
    have named := (bindAll_typed bound).1
    unfold gathered at acted
    rw [Option.bind_some, bound, Option.map_some] at acted
    have same : vs = log.map Seen.packed := by
      rcases tried with ⟨_, went⟩ | ⟨_, other, _, went, typed, carried⟩
      · obtain ⟨_, went⟩ := went fine
        rw [ran, Option.ite_none_right_eq_some] at went
        exact went.1
      · have eq := Except.ok.inj ((result_some.mp acted).symm.trans went)
        have entries := List.append_cancel_left (congrArg Prod.fst eq)
        rw [← packed, entries_packed entries]
        refine held_unique modulus held ?_ carried
        rw [names]
        exact Option.some.inj (typed.symm.trans binds)
    rw [ite_eq_left same] at ran
    refine ⟨?_, by rw [binds, names], active, held, ok.rows, ok.bits, fine, ran⟩
    rw [← entries_eq (named.trans names.symm) (packed.trans same)]
    exact result_some.mp acted

private theorem gather_good {b : Bundle} {effect : Effect} {m : Machine}
    (binds : bindsAll effect = some fields)
    (tried : GatherTried ctx hash w steps b effect env state m) :
    (∀ step ∈ steps, Holds ctx hash w step) ∨
      ∀ field ∈ fields, ∃ v, Carried ctx w field.1 field.2 v := by
  refine tried.imp And.left ?_
  rintro ⟨_, log, _, _, typed, carried⟩ field inside
  cases binds.symm.trans typed
  obtain ⟨e, there, rfl⟩ := List.mem_map.mp inside
  exact ⟨e.value, carried e there⟩

private theorem popeq_null {c : Cell} {rest : List (_root_.Bool × Node)} {events : List Node} :
    run [.popeq c] ⟨(Bool.true, .null) :: rest, events, 0⟩ = none := rfl

private theorem gatherRecord_agrees (ready : Ready ctx w steps decls Γ env state xs)
    {used : Cells} {type : Types.CompositeType} {b : Bundle} {effect : Effect}
    (binds : bindsAll effect = some fields)
    (compiled : gatherRecord steps decls name used type fields = some b)
    (ok : used.Ok ctx hash w) (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (acted : ∀ root, state.trees.lookup name = some root →
      result (act ctx env state effect) = gathered ctx env state fields (recordAt root ks type))
    (tried : GatherTried ctx hash w steps b effect env state (holding below xs state.events)) :
    ∃ log, Gathered ctx hash w b effect env state (holding below xs state.events) log := by
  obtain ⟨⟨i, inner⟩, placed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  dsimp only at compiled
  split at compiled <;> try contradiction
  rename_i found tys
  obtain ⟨_, shape, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨gets, whole⟩, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨rfl, rfl⟩ : found = type ∧ tys = fields.map Prod.snd := by simpa [guard] using shape
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded placed keys
  obtain ⟨_, _, _, at_⟩ := placed.tree
  obtain ⟨log, held, names, active, enc, parts⟩ := readAll_sound (hash := hash) ready.modulus
    ready.defined located (gather_good binds tried)
  have fine := load_fine (full_fine ok i) (List.forall_mem_singleton.mpr (popeq_fine
    (cached := Bool.false) parts))
  refine ⟨log, settle_all ready.modulus binds held names active enc ok fine (acted root at_)
    ?_ tried⟩
  obtain ⟨_, stored, look⟩ := read_agrees ready.encoded placed.slot placed.shape placed.keys
  cases Option.some.inj (placed.stored.symm.trans stored)
  have ran : run ((load (slotSym i :: used.cells)
      [.popeq Bool.false whole]).map (·.op w)) (holding below xs state.events) =
      (nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w))).bind fun r =>
        run [.popeq (whole.read w)] ⟨(Bool.true, r) :: (Bool.true, .array xs) ::
          below, state.events.map eventNode, 0⟩ := load_run ..
  unfold recordAt
  revert look
  cases (evaluator% treeLookup) root ks with
  | none =>
    intro look
    refine ran.trans ?_
    cases at_ : nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w)) with
    | none => rfl
    | some n => rw [look n at_]; rfl
  | some v =>
    rintro ⟨n, there, enc'⟩
    cases v <;> simp only [encodeTree, reduceCtorEq] at enc'
    rename_i kept vs
    rw [Option.ite_none_right_eq_some] at enc'
    obtain ⟨rfl, enc'⟩ := enc'
    obtain ⟨e, stored, rfl⟩ := Option.map_eq_some_iff.mp enc'
    simp only [ite_true]
    refine ⟨e, stored, ?_⟩
    rw [ran, there, Option.bind_some, popeq_run]
    rfl

private theorem gatherHead_agrees (ready : Ready ctx w steps decls Γ env state xs)
    {used : Cells} {b : Bundle} {effect : Effect} (binds : bindsAll effect = some fields)
    (compiled : gatherHead steps decls name used fields = some b)
    (ok : used.Ok ctx hash w) (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (acted : ∀ root, state.trees.lookup name = some root →
      result (act ctx env state effect) = gathered ctx env state fields (headAt root ks))
    (tried : GatherTried ctx hash w steps b effect env state (holding below xs state.events)) :
    ∃ log, Gathered ctx hash w b effect env state (holding below xs state.events) log := by
  obtain ⟨⟨i, inner⟩, placed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, shape, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨gets, whole⟩, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  have shape : inner = .list (fields.map Prod.snd) := by simpa [guard] using shape
  subst shape
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded placed keys
  obtain ⟨_, _, _, at_⟩ := placed.tree
  obtain ⟨log, held, names, active, enc, parts⟩ := readAll_sound (hash := hash) ready.modulus
    ready.defined located (gather_good binds tried)
  have fine := load_fine (full_fine ok i) (List.forall_mem_cons.mpr ⟨item_fine 0,
    List.forall_mem_singleton.mpr (popeq_fine (cached := Bool.false) parts)⟩)
  refine ⟨log, settle_all ready.modulus binds held names active enc ok fine
    (acted root at_) ?_ tried⟩
  obtain ⟨_, stored, look⟩ := read_agrees ready.encoded placed.slot placed.shape placed.keys
  cases Option.some.inj (placed.stored.symm.trans stored)
  have ran : run ((load (slotSym i :: used.cells)
      [.index Bool.false [itemSym 0], .popeq Bool.false whole]).map (·.op w))
        (holding below xs state.events) =
      (nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w))).bind fun r =>
        run [.index Bool.false [atom 1 0], .popeq (whole.read w)] ⟨(Bool.true, r) ::
          (Bool.true, .array xs) :: below, state.events.map eventNode, 0⟩ := load_run ..
  unfold headAt
  revert look
  cases (evaluator% treeLookup) root ks with
  | none =>
    intro look
    refine ran.trans ?_
    cases at_ : nodeAt (.array xs) (slotCell i :: used.cells.map (·.read w)) with
    | none => rfl
    | some n => rw [look n at_]; rfl
  | some v =>
    rintro ⟨n, there, enc'⟩
    rw [there, Option.bind_some] at ran
    obtain ⟨entries, rfl, _, listed⟩ := list_value enc'
    cases entries with
    | nil => cases listed; exact ran
    | cons vs rest =>
      obtain ⟨head, first, listed⟩ := Option.bind_eq_some_iff.mp listed
      obtain ⟨tail, _, rfl⟩ := Option.map_eq_some_iff.mp listed
      obtain ⟨e, stored, rfl⟩ := Option.map_eq_some_iff.mp first
      refine ⟨e, stored, ran.trans ?_⟩
      rw [run_cons]
      exact popeq_run

/-- A record read that this check compiles runs on both sides or on neither. -/
theorem gather_agrees (ready : Ready ctx w steps decls Γ env state xs) {b : Bundle}
    {effect : Effect} (compiled : compileGather steps decls Γ effect = some b)
    (tried : GatherTried ctx hash w steps b effect env state (holding below xs state.events)) :
    ∃ log, Gathered ctx hash w b effect env state (holding below xs state.events) log := by
  have path {keys : List PathKey} {used : Cells} (found : locateKeys steps Γ keys = some used)
      (has : pathOf effect = some keys) := locateKeys_sound (hash := hash) ready.modulus
    ready.defined ready.bound found (tried.imp And.left fun ⟨law, _, _, went, _⟩ =>
      ⟨law, ran_path has went⟩)
  cases effect
  case readCompositePath =>
    obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨ks, path, keys, ok⟩ := path found rfl
    exact gatherRecord_agrees ready rfl compiled ok keys
      (fun _ => act_readCompositePath path) tried
  case readRecordMapComposite =>
    obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨parents, last, path, keys, ok⟩ := locateEntry_sound (hash := hash) ready.modulus
      ready.defined ready.bound found (tried.imp And.left fun ⟨law, _, _, went, _⟩ =>
        ⟨law, ran_entry rfl went⟩)
    exact gatherRecord_agrees ready rfl compiled ok keys
      (fun _ => act_readRecordMapComposite path) tried
  case listHead =>
    obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨ks, path, keys, ok⟩ := path found rfl
    exact gatherHead_agrees ready rfl compiled ok keys (fun _ => act_listHead path)
      tried
  all_goals cases compiled

end Noctium.EffectCall
