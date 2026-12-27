import proofs.EffectCallState

/-! Closed forms of the source evaluator for state effects.

Each equation gives one active effect as a function of the evaluated keys and the stored
value. A write is a `treeChange` below the declared state. -/
namespace Noctium.EffectCall

open Verification.NativeRelation

/-- One active effect of the source interpreter. -/
abbrev act (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (effect : Effect) :
    Except String (EvalEnv × LedgerState) :=
  (evaluator% runGuardedActiveEffect) ctx env state effect

/-- An effect result without its error text. -/
def result {α : Type} : Except String α → Option α
  | .ok a => some a
  | .error _ => none

theorem result_some {α : Type} {r : Except String α} {a : α} : result r = some a ↔ r = .ok a := by
  cases r <;> simp [result]

variable {ctx : EvalContext} {env : EvalEnv} {state : LedgerState} {name dst : String}
  {keys : List PathKey} {ks : List Value} {root : LedgerValue}

/-! ### Values -/

/-- An encoded value has its declared type and is canonical. -/
theorem encodeValue_typed (modulus : ctx.modulus = Field.modulus) {ty : Ty} {v : Value} {c : Cell}
    (found : encodeValue ty v = some c) : ∃ t, v = Value.pack ty t ∧ v.as ty = some t ∧
      (evaluator% canonical) ctx ty t = Bool.true := by
  unfold encodeValue at found
  split at found <;> try contradiction
  · rw [Option.ite_none_right_eq_some] at found
    exact ⟨_, rfl, rfl, by simp [canonical_eq, modulus, found.1]⟩
  · exact ⟨_, rfl, rfl, by simp [canonical_eq]⟩
  · rw [Option.ite_none_right_eq_some] at found
    obtain ⟨⟨rfl, fits, le⟩, _⟩ := found
    have small := Nat.lt_of_le_of_lt (Nat.le_trans le fits) ScalarPolicy.maxUint_lt_native
    exact ⟨_, rfl, by simp [Value.as], by simp [canonical_eq, modulus, fits, le, small]⟩
  · rw [Option.ite_none_right_eq_some] at found
    obtain ⟨⟨long, small⟩, _⟩ := found
    have bytes : ∀ b ∈ (by assumption : List Nat), b ≤ 255 := fun b inside =>
      Nat.le_of_lt_succ (small b inside)
    exact ⟨_, rfl, by simp_all [Value.as], by simp_all [canonical_eq]⟩

/-! ### Trees -/

/-- Put a value under a key of a map. -/
def putTree (k : Value) (v : LedgerValue) : LedgerValue → Option LedgerValue
  | .map entries => some (.map (updateAssoc k v entries))
  | _ => none

def dropTree (k : Value) : LedgerValue → Option LedgerValue
  | .map entries => some (.map (entries.filter fun e => !(e.1 == k)))
  | _ => none

theorem treeSet_snoc (value : LedgerValue) (k : Value) (ks : List Value) (root : LedgerValue) :
    (evaluator% treeSet) root (ks ++ [k]) value = treeChange (putTree k value) root ks := by
  induction ks generalizing root with
  | nil =>
    unfold_evaluator treeSet
    cases root <;> rfl
  | cons j ks ih =>
    rw [List.cons_append]
    unfold_evaluator treeSet
    cases root <;> try rfl
    rename_i entries
    have more : (ks ++ [k]).isEmpty = Bool.false := by cases ks <;> rfl
    simp only [more, Bool.false_eq_true, ite_false, treeChange, ih]
    cases entries.lookup j with
    | none => rfl
    | some child =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases treeChange (putTree k value) child ks <;> rfl

theorem treeRemove_snoc (k : Value) (ks : List Value) (root : LedgerValue) :
    (evaluator% treeRemove) root (ks ++ [k]) = treeChange (dropTree k) root ks := by
  induction ks generalizing root with
  | nil =>
    unfold_evaluator treeRemove
    cases root <;> rfl
  | cons j ks ih =>
    obtain ⟨a, rest, more⟩ : ∃ a rest, ks ++ [k] = a :: rest := by
      cases ks with
      | nil => exact ⟨_, _, rfl⟩
      | cons x xs => exact ⟨_, _, rfl⟩
    rw [List.cons_append]
    rw [more] at ih ⊢
    unfold_evaluator treeRemove
    cases root <;> try rfl
    rename_i entries
    simp only [treeChange, ih]
    cases entries.lookup j with
    | none => rfl
    | some child =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases treeChange (dropTree k) child ks <;> rfl

theorem treeMember_snoc (k : Value) (ks : List Value) (root : LedgerValue) :
    result ((evaluator% treeMember) root (ks ++ [k])) =
      match (evaluator% treeLookup) root ks with
      | some (.map entries) => some (entries.lookup k).isSome
      | _ => none := by
  unfold_evaluator treeMember
  have more : (ks ++ [k]).isEmpty = Bool.false := by cases ks <;> rfl
  have front : (ks ++ [k]).take ((ks ++ [k]).length - 1) = ks := by simp
  simp only [more, front, Bool.false_eq_true, ite_false, List.getLast?_append,
    List.getLast?_singleton, Option.some_or]
  cases (evaluator% treeLookup) root ks with
  | none => rfl
  | some parent => cases parent <;> rfl

/-- A change at a path reads the old value, then stores the new one. -/
theorem treeChange_set (F : LedgerValue → Option LedgerValue) (ks : List Value)
    (root : LedgerValue) : treeChange F root ks =
      ((evaluator% treeLookup) root ks).bind fun v => (F v).bind fun v' =>
        (evaluator% treeSet) root ks v' := by
  induction ks generalizing root with
  | nil =>
    rw [treeLookup_nil, Option.bind_some]
    unfold treeChange
    unfold_evaluator treeSet
    cases F root <;> rfl
  | cons k ks ih =>
    cases root <;> try rfl
    rename_i entries
    rw [treeLookup_cons]
    unfold treeChange
    unfold_evaluator treeSet
    cases there : entries.lookup k with
    | none => rfl
    | some child =>
      simp only [Option.bind_some, ih]
      cases found : (evaluator% treeLookup) child ks with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        cases F v with
        | none => rfl
        | some v' =>
          simp only [Option.bind_some]
          cases ks with
          | nil =>
            unfold_evaluator treeSet
            rfl
          | cons j ks =>
            simp only [there, List.isEmpty_cons, Bool.false_eq_true, ite_false,
              Option.bind_eq_bind, Option.bind_some]
            cases (evaluator% treeSet) child (j :: ks) v' <;> rfl

/-! ### Stored values -/

private theorem lookup_self {β : Type} (n : String) (v : β) (entries : List (String × β)) :
    (updateAssoc n v entries).lookup n = some v := by simp [updateAssoc]

private theorem lookup_other {β : Type} {n m : String} (ne : m ≠ n) (v : β)
    (entries : List (String × β)) : (updateAssoc n v entries).lookup m = entries.lookup m := by
  rw [updateAssoc, List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
  change (entries.filter _).lookup m = _
  induction entries with
  | nil => rfl
  | cons e entries ih =>
    rw [List.filter_cons]
    cases same : e.1 == n
    · rw [show (!Bool.false) = Bool.true from rfl, ite_eq_left rfl, List.lookup_cons,
        List.lookup_cons, ih]
    · have : (m == e.1) = Bool.false :=
        beq_eq_false_iff_ne.mpr fun eq => ne (eq.trans (beq_iff_eq.mp same))
      rw [show (!Bool.true) = Bool.false from rfl, ite_eq_right Bool.false_ne_true,
        List.lookup_cons, this, ih]

theorem lifted_lookup (k : Value) (entries : List (Value × Value)) :
    (lifted entries).lookup k = (entries.lookup k).map .scalar := by
  induction entries with
  | nil => rfl
  | cons e entries ih =>
    unfold lifted at ih ⊢
    rw [List.map_cons, List.lookup_cons, List.lookup_cons, ih]
    cases k == e.1 <;> rfl

theorem lifted_filter (k : Value) (entries : List (Value × Value)) :
    (lifted entries).filter (fun e => !(e.1 == k)) =
      lifted (entries.filter fun e => !(e.1 == k)) := by
  unfold lifted
  rw [List.filter_map]
  rfl

theorem lifted_update (k v : Value) (entries : List (Value × Value)) :
    updateAssoc k (.scalar v) (lifted entries) = lifted (updateAssoc k v entries) := by
  rw [updateAssoc, lifted_filter]
  rfl

theorem lifted_length (entries : List (Value × Value)) :
    (lifted entries).length = entries.length := List.length_map _

variable {d : StateDecl}

theorem stored_cell {ty : Ty} (kind : d.kind = .cell ty) (found : stored state d = some root) :
    ∃ v, state.cells.lookup d.name = some v ∧ root = .scalar v := by
  unfold stored at found
  rw [kind] at found
  obtain ⟨v, at_, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨v, at_, rfl⟩

theorem stored_map {key value : Ty} (kind : d.kind = .map key value)
    (found : stored state d = some root) :
    ∃ entries, state.maps.lookup d.name = some entries ∧ root = .map (lifted entries) := by
  unfold stored at found
  rw [kind] at found
  obtain ⟨v, at_, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨v, at_, rfl⟩

theorem stored_tree {s : LedgerValueType} (kind : d.kind = .tree s)
    (found : stored state d = some root) :
    state.maps.lookup d.name = none ∧ state.trees.lookup d.name = some root := by
  unfold stored at found
  rw [kind] at found
  cases missing : state.maps.lookup d.name with
  | none => rw [missing] at found; exact ⟨rfl, found⟩
  | some _ => rw [missing] at found; cases found

/-- A new state changes one declaration. -/
structure Replaces (state next : LedgerState) (d : StateDecl) (root : LedgerValue) : Prop where
  here : stored next d = some root
  others : ∀ e : StateDecl, e.name ≠ d.name → stored next e = stored state e
  events : next.events = state.events

theorem replace_cell {ty : Ty} (kind : d.kind = .cell ty) (v : Value) :
    Replaces state { state with cells := updateAssoc d.name v state.cells } d (.scalar v) := by
  refine ⟨?_, fun e ne => ?_, rfl⟩
  · unfold stored; rw [kind]; simp only [lookup_self, Option.map_some]
  · unfold stored; cases e.kind <;> simp only [lookup_other ne]

theorem replace_map {key value : Ty} (kind : d.kind = .map key value)
    (entries : List (Value × Value)) :
    Replaces state { state with maps := updateAssoc d.name entries state.maps } d
      (.map (lifted entries)) := by
  refine ⟨?_, fun e ne => ?_, rfl⟩
  · unfold stored; rw [kind]; simp only [lookup_self, Option.map_some]
  · unfold stored; cases e.kind <;> simp only [lookup_other ne]

theorem replace_tree {s : LedgerValueType} (kind : d.kind = .tree s)
    (missing : state.maps.lookup d.name = none) (root : LedgerValue) :
    Replaces state { state with trees := updateAssoc d.name root state.trees } d root := by
  refine ⟨?_, fun e ne => ?_, rfl⟩
  · unfold stored; rw [kind]; simp only [lookup_self, missing]; rfl
  · unfold stored; cases e.kind <;> simp only [lookup_other ne]

/-! ### Effects -/

private theorem forIn_unit {α : Type} {items : List α}
    {body : α → PUnit → Except String (ForInStep PUnit)}
    (each : ∀ item ∈ items, body item ⟨⟩ = .ok (.yield ⟨⟩)) :
    forIn items PUnit.unit body = .ok ⟨⟩ := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    obtain ⟨here, others⟩ := List.forall_mem_cons.mp each
    rw [List.forIn_cons, here]
    exact ih others

/-- A step that fails or succeeds with a value, followed by the rest of an effect. -/
private theorem result_bind {α β : Type} (r : Except String α) (f : α → Except String β) :
    result (r >>= f) = (result r).bind fun a => result (f a) := by
  cases r <;> rfl

theorem act_readCell {ty : Ty} {t : ty.Denote}
    (at_ : state.cells.lookup name = some (Value.pack ty t))
    (typed : (Value.pack ty t).as ty = some t)
    (good : (evaluator% canonical) ctx ty t = Bool.true) :
    act ctx env state (.readCell name dst ty) =
      .ok ((dst, Value.pack ty t) :: env, state) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp [at_, typed, good, pure, Except.pure]

theorem act_writeCell {ty : Ty} {e : Expr ty} {t : ty.Denote} {v : Value}
    (value : e.eval ctx env = .ok t) (at_ : state.cells.lookup name = some v)
    (typed : (v.as ty).isNone = Bool.false) :
    act ctx env state (.writeCell name ty e) =
      .ok (env, { state with cells := updateAssoc name (Value.pack ty t) state.cells }) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp [at_, typed, value, bind, Except.bind, pure, Except.pure]

theorem act_readMap {keyTy ty : Ty} {e : Expr keyTy} {k : keyTy.Denote}
    {entries : List (Value × Value)} (key : e.eval ctx env = .ok k)
    (at_ : state.maps.lookup name = some entries) :
    result (act ctx env state (.readMap name dst keyTy ty e)) =
      ((entries.lookup (Value.pack keyTy k)).bind (·.as ty)).bind fun t =>
        if (evaluator% canonical) ctx ty t then some ((dst, Value.pack ty t) :: env, state)
        else none := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, key, bind, Except.bind, pure, Except.pure]
  cases entries.lookup (Value.pack keyTy k) with
  | none => rfl
  | some raw =>
    simp only [Option.bind_some]
    cases raw.as ty with
    | none => rfl
    | some t =>
      simp only [Option.bind_some]
      cases (evaluator% canonical) ctx ty t <;> rfl

theorem act_readMember {keyTy ty : Ty} {e : Expr keyTy} {k : keyTy.Denote}
    {entries : List (Value × Value)} (key : e.eval ctx env = .ok k)
    (at_ : state.maps.lookup name = some entries)
    (typed : ∀ e ∈ entries, ∃ a b, e.1.as keyTy = some a ∧ e.2.as ty = some b ∧
      (evaluator% canonical) ctx keyTy a = Bool.true ∧
      (evaluator% canonical) ctx ty b = Bool.true) :
    act ctx env state (.readMember name dst keyTy ty e) =
      .ok ((dst, .bool (entries.lookup (Value.pack keyTy k)).isSome) :: env, state) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, key, bind, Except.bind, pure, Except.pure]
  rw [forIn_unit]
  intro e inside
  obtain ⟨a, b, one, two, three, four⟩ := typed e inside
  simp [one, two, three, four]

theorem act_requireAbsent {keyTy : Ty} {e : Expr keyTy} {k : keyTy.Denote}
    {entries : List (Value × Value)} (key : e.eval ctx env = .ok k)
    (at_ : state.maps.lookup name = some entries) :
    result (act ctx env state (.requireAbsent name keyTy e)) =
      if (entries.lookup (Value.pack keyTy k)).isSome then none else some (env, state) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, key, bind, Except.bind, pure, Except.pure]
  cases (entries.lookup (Value.pack keyTy k)).isSome <;> rfl

theorem act_writeMap {keyTy ty : Ty} {e : Expr keyTy} {value : Expr ty}
    {k : keyTy.Denote} {t : ty.Denote} {entries : List (Value × Value)}
    (key : e.eval ctx env = .ok k) (item : value.eval ctx env = .ok t)
    (at_ : state.maps.lookup name = some entries)
    (typed : ∀ e ∈ entries, ∃ a b, e.1.as keyTy = some a ∧ e.2.as ty = some b) :
    act ctx env state (.writeMap name keyTy ty e value) = .ok (env, { state with
      maps := updateAssoc name (updateAssoc (Value.pack keyTy k) (Value.pack ty t) entries)
        state.maps }) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, key, item, bind, Except.bind, pure, Except.pure]
  rw [forIn_unit]
  intro e inside
  obtain ⟨a, b, one, two⟩ := typed e inside
  simp [one, two]

theorem act_require {e : Expr .bool} {b : _root_.Bool}
    (value : e.eval ctx env = .ok b) :
    result (act ctx env state (.require e)) = if b then some (env, state) else none := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [value, bind, Except.bind, pure, Except.pure]
  cases b <;> rfl

theorem act_emitEvent {kind : EventKind}
    {e : Expr (.bytes kind.payloadSize)} {bs : List Nat} (value : e.eval ctx env = .ok bs) :
    act ctx env state (.emitEvent kind e) =
      .ok (env, { state with events := state.events ++ [(kind, bs)] }) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [value, bind, Except.bind, pure, Except.pure]

/-- The evaluator reads the keys before it reads or changes a tree. -/
abbrev Keys (ctx : EvalContext) (env : EvalEnv) (keys : List PathKey) (ks : List Value) : Prop :=
  (evaluator% evaluatePath) ctx env keys = .ok ks

/-- The evaluator reads each field of a record and refuses a value outside its type. -/
abbrev Fields (ctx : EvalContext) (env : EvalEnv) (values : List LedgerFieldExpr)
    (vs : List Value) : Prop :=
  values.mapM ((evaluator% evalLedgerField) ctx env) = .ok vs

theorem field_eval {ty : Ty} (e : Expr ty) :
    (evaluator% evalLedgerField) ctx env (.mk ty e) = e.eval ctx env >>= fun v =>
      if (evaluator% canonical) ctx ty v then .ok (Value.pack ty v)
      else .error "noncanonical ledger record field" := by
  unfold_evaluator evalLedgerField
  dsimp only
  cases e.eval ctx env with
  | error _ => rfl
  | ok v =>
    simp only [bind, Except.bind]
    cases (evaluator% canonical) ctx ty v <;> rfl

/-- The payload that the source keeps for one record key field. -/
def payloadOf : Value → Except String (List Nat)
  | .native n | .uint _ n => .ok [n]
  | .bool b => .ok [if b then 1 else 0]
  | .bytes _ bytes | .opaqueBytes bytes => .ok bytes
  | .opaqueString text => .ok (text.toUTF8.data.toList.map UInt8.toNat)
  | .jubjubScalar n => .ok [n]
  | .jubjubPoint x y => .ok [x, y]
  | _ => .error "unsupported record Set key field"

theorem record_eval (values : List LedgerFieldExpr) :
    (evaluator% evaluateRecordKey) ctx env values = (values.mapM fun value =>
      (evaluator% evalLedgerField) ctx env value >>= fun v => payloadOf v >>= fun payload =>
        .ok (value.ty, payload)) >>= fun fields => .ok (.record fields) := by
  unfold_evaluator evaluateRecordKey
  congr 1
  refine congrArg (values.mapM ·) (funext fun value => ?_)
  cases (evaluator% evalLedgerField) ctx env value with
  | error _ => rfl
  | ok v => cases v <;> rfl

private theorem payload_field {ty : Ty} {v : Value} {c : Cell}
    (enc : encodeValue ty v = some c) : ∃ payload, payloadOf v = .ok payload ∧
      fieldValue (ty, payload) = some v := by
  unfold encodeValue at enc
  split at enc <;> try contradiction
  · exact ⟨_, rfl, rfl⟩
  · rename_i b
    exact ⟨_, rfl, by cases b <;> rfl⟩
  · rw [Option.ite_none_right_eq_some] at enc
    obtain ⟨⟨rfl, _⟩, _⟩ := enc
    exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

/-- Fields with an encoding make a record key with the same fields. -/
theorem record_key {values : List LedgerFieldExpr} {vs : List Value} {c : Cell}
    (found : Fields ctx env values vs) (enc : encodeFields (values.map (·.ty)) vs = some c) :
    ∃ fields, (evaluator% evaluateRecordKey) ctx env values = .ok (.record fields) ∧
      fields.mapM fieldValue = some vs := by
  suffices ∃ fields, (values.mapM fun value =>
      (evaluator% evalLedgerField) ctx env value >>= fun v => payloadOf v >>= fun payload =>
        Except.ok (value.ty, payload)) = .ok fields ∧ fields.mapM fieldValue = some vs by
    obtain ⟨fields, ran, same⟩ := this
    exact ⟨fields, by rw [record_eval, ran]; rfl, same⟩
  induction values generalizing vs c with
  | nil => cases found; exact ⟨[], rfl, rfl⟩
  | cons value values ih =>
    unfold Fields at found
    rw [List.mapM_cons] at found
    cases here : (evaluator% evalLedgerField) ctx env value with
    | error _ => rw [here] at found; cases found
    | ok v =>
      cases others : values.mapM ((evaluator% evalLedgerField) ctx env) with
      | error _ => rw [here, others] at found; cases found
      | ok us =>
        rw [here, others] at found
        cases found
        obtain ⟨_, _, _, _, eq, one, more, _⟩ := encodeFields_cons enc
        cases eq
        obtain ⟨payload, ran, back⟩ := payload_field one
        obtain ⟨fields, rest, same⟩ := ih others more
        refine ⟨(value.ty, payload) :: fields, ?_, ?_⟩
        · rw [List.mapM_cons, here, rest]
          simp only [bind, Except.bind, ran]
          rfl
        · rw [List.mapM_cons, back, same]
          rfl

/-- A record key that evaluates has fields that evaluate. -/
theorem record_fields {values : List LedgerFieldExpr} {k : Value}
    (ran : (evaluator% evaluateRecordKey) ctx env values = .ok k) :
    ∃ vs, Fields ctx env values vs := by
  rw [record_eval] at ran
  cases each : (values.mapM fun value =>
      (evaluator% evalLedgerField) ctx env value >>= fun v => payloadOf v >>= fun payload =>
        Except.ok (value.ty, payload)) with
  | error _ => rw [each] at ran; cases ran
  | ok fields =>
    clear ran
    unfold Fields
    induction values generalizing fields with
    | nil => exact ⟨[], rfl⟩
    | cons value values ih =>
      rw [List.mapM_cons] at each ⊢
      cases here : (evaluator% evalLedgerField) ctx env value with
      | error _ => rw [here] at each; cases each
      | ok v =>
        rw [here] at each
        simp only [bind, Except.bind] at each
        split at each
        · cases each
        split at each
        · cases each
        rename_i others
        obtain ⟨vs, rest⟩ := ih _ others
        exact ⟨v :: vs, by rw [rest]; rfl⟩

theorem act_readPath {ty : Ty} (path : Keys ctx env keys ks)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.readPath name dst keys ty)) =
      match (evaluator% treeLookup) root ks with
      | some (.scalar raw) => (raw.as ty).bind fun t =>
        if (evaluator% canonical) ctx ty t then some ((dst, Value.pack ty t) :: env, state)
        else none
      | _ => none := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeLookup) root ks with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    rename_i raw
    dsimp only
    cases raw.as ty with
    | none => rfl
    | some t =>
      simp only [Option.bind_some]
      cases (evaluator% canonical) ctx ty t <;> rfl

theorem act_memberPath (path : Keys ctx env keys ks)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.memberPath name dst keys)) =
      (result ((evaluator% treeMember) root ks)).map fun b => ((dst, .bool b) :: env, state) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeMember) root ks <;> rfl

theorem act_counterRead (path : Keys ctx env keys ks)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.counterRead name dst keys)) =
      (result ((evaluator% counterValueAt) ctx root ks)).map fun n =>
        ((dst, .uint (2 ^ 64 - 1) n) :: env, state) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases (evaluator% counterValueAt) ctx root ks <;> rfl

/-- A write that replaces the tree of a state. -/
def written (env : EvalEnv) (state : LedgerState) (name : String) (next : Option LedgerValue) :
    Option (EvalEnv × LedgerState) :=
  next.map fun root => (env, { state with trees := updateAssoc name root state.trees })

theorem act_putPath {ty : Ty} {e : Expr ty} {t : ty.Denote}
    (path : Keys ctx env keys ks) (value : e.eval ctx env = .ok t)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.insertPath name keys ty e)) = written env state name
      ((evaluator% treeSet) root ks (.scalar (Value.pack ty t))) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path, value,
    bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeSet) root ks (.scalar (Value.pack ty t)) <;> rfl

theorem act_writePath {ty : Ty} {e : Expr ty} :
    act ctx env state (.writePath name keys ty e) =
      act ctx env state (.insertPath name keys ty e) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only

theorem act_counterLessThan {e : Expr (.uint (2 ^ 64 - 1))} {limit : Nat}
    (path : Keys ctx env keys ks) (value : e.eval ctx env = .ok limit)
    (good : (evaluator% canonical) ctx (.uint (2 ^ 64 - 1)) limit = Bool.true)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.counterLessThan name dst keys e)) =
      (result ((evaluator% counterValueAt) ctx root ks)).map fun n =>
        ((dst, .bool (decide (n < limit))) :: env, state) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator counterLessThanValue
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path, value,
    good, ite_true, bind, Except.bind, pure, Except.pure]
  cases (evaluator% counterValueAt) ctx root ks <;> rfl

/-- Change a stored count as the source does. -/
def bumpTree (ctx : EvalContext) (subtract : _root_.Bool) (amount : Nat) (v : LedgerValue) :
    Option LedgerValue :=
  (result ((evaluator% counterValueAt) ctx v [])).bind fun n =>
    (result ((evaluator% adjustCounter) n amount subtract)).map fun m =>
      .scalar (.uint (2 ^ 64 - 1) m)

theorem counter_at : result ((evaluator% counterValueAt) ctx root ks) =
    ((evaluator% treeLookup) root ks).bind fun v =>
      result ((evaluator% counterValueAt) ctx v []) := by
  unfold_evaluator counterValueAt
  simp only [treeLookup_nil]
  cases (evaluator% treeLookup) root ks <;> rfl

def boundTree (ctx : EvalContext) (bound : CounterBound) (limit : Nat) (v : LedgerValue) :
    Option LedgerValue :=
  (result ((evaluator% counterValueAt) ctx v [])).map fun n =>
    .scalar (.uint (2 ^ 64 - 1) (bound.select n limit))

theorem act_counterBound {bound : CounterBound}
    {e : Expr (.uint (2 ^ 64 - 1))} {limit : Nat} (path : Keys ctx env keys ks)
    (value : e.eval ctx env = .ok limit)
    (good : (evaluator% canonical) ctx (.uint (2 ^ 64 - 1)) limit = Bool.true)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.counterBound name keys bound e)) =
      written env state name (treeChange (boundTree ctx bound limit) root ks) := by
  rw [treeChange_set]
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path, value,
    good, ite_true, bind, Except.bind, pure, Except.pure]
  have current := counter_at (ctx := ctx) (root := root) (ks := ks)
  cases count : (evaluator% counterValueAt) ctx root ks with
  | error _ =>
    rw [count] at current
    cases found : (evaluator% treeLookup) root ks with
    | none => rfl
    | some v =>
      rw [found, Option.bind_some] at current
      simp only [Option.bind_some, boundTree, ← current]
      rfl
  | ok n =>
    rw [count] at current
    cases found : (evaluator% treeLookup) root ks with
    | none => rw [found] at current; cases current
    | some v =>
      rw [found, Option.bind_some] at current
      simp only [Option.bind_some, boundTree, ← current]
      simp only [result, Option.map_some, Option.bind_some]
      cases (evaluator% treeSet) root ks (.scalar (.uint (2 ^ 64 - 1) (bound.select n limit))) <;> rfl

theorem act_counterAdjust {subtract : _root_.Bool}
    {e : Expr (.uint (2 ^ 32 - 1))} {amount : Nat} (path : Keys ctx env keys ks)
    (value : e.eval ctx env = .ok amount) (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.counterAdjust name keys subtract e)) =
      written env state name (treeChange (bumpTree ctx subtract amount) root ks) := by
  rw [treeChange_set]
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path, value,
    bind, Except.bind, pure, Except.pure]
  have current := counter_at (ctx := ctx) (root := root) (ks := ks)
  cases count : (evaluator% counterValueAt) ctx root ks with
  | error _ =>
    rw [count] at current
    cases found : (evaluator% treeLookup) root ks with
    | none => rfl
    | some v =>
      rw [found, Option.bind_some] at current
      simp only [Option.bind_some, bumpTree, ← current]
      rfl
  | ok n =>
    rw [count] at current
    cases found : (evaluator% treeLookup) root ks with
    | none => rw [found] at current; cases current
    | some v =>
      rw [found, Option.bind_some] at current
      simp only [Option.bind_some, bumpTree, ← current]
      simp only [result, Option.bind_some]
      cases (evaluator% adjustCounter) n amount subtract with
      | error _ => rfl
      | ok m =>
        simp only [Option.map_some, Option.bind_some]
        cases (evaluator% treeSet) root ks (.scalar (.uint (2 ^ 64 - 1) m)) <;> rfl

theorem act_counterReset (path : Keys ctx env keys ks)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.counterReset name keys)) = written env state name
      ((evaluator% treeSet) root ks (.scalar (.uint (2 ^ 64 - 1) 0))) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeSet) root ks (.scalar (.uint (2 ^ 64 - 1) 0)) <;> rfl

/-- The length of the list at a path. A popped empty list has none. -/
def lengthAt (root : LedgerValue) (ks : List Value) : Option Nat :=
  match (evaluator% treeLookup) root ks with
  | some (.list entries) => if entries.length < 2 ^ 64 then some entries.length else none
  | _ => none

theorem act_listLength (path : Keys ctx env keys ks)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.listLength name dst keys)) =
      (lengthAt root ks).map fun n => ((dst, .uint (2 ^ 64 - 1) n) :: env, state) := by
  unfold act lengthAt
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator listPayloadAt
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeLookup) root ks with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    rename_i entries
    by_cases fits : entries.length < 2 ^ 64
    · have : ¬ entries.length > 2 ^ 64 - 1 := by omega
      simp [fits, this, result]
    · have : entries.length > 2 ^ 64 - 1 := by omega
      simp [fits, this, result, throw, throwThe, MonadExceptOf.throw]

/-- Remove the head as the source does. -/
def popTree : LedgerValue → Option LedgerValue
  | .list entries => some (.list entries.tail)
  | _ => none

theorem act_listPopFront (path : Keys ctx env keys ks)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.listPopFront name keys)) =
      written env state name (treeChange popTree root ks) := by
  rw [treeChange_set]
  unfold act
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator listPayloadAt
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeLookup) root ks with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    rename_i entries
    simp only [Option.bind_some, popTree]
    cases (evaluator% treeSet) root ks (.list entries.tail) <;> rfl

/-- Add a head as the source does. -/
def pushTree (vs : List Value) : LedgerValue → Option LedgerValue
  | .list entries => if entries.length < 2 ^ 64 - 1 then some (.list (vs :: entries)) else none
  | _ => none

theorem act_listPushFront {type : Types.CompositeType}
    {items : List LedgerFieldExpr} {vs : List Value} (path : Keys ctx env keys ks)
    (fields : Fields ctx env items vs) (some_ : vs ≠ [])
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.listPushFront name keys type items)) =
      written env state name (treeChange (pushTree vs) root ks) := by
  rw [treeChange_set]
  have full : vs.isEmpty = Bool.false := by cases vs <;> first | contradiction | rfl
  unfold act
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator listPayloadAt
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    show items.mapM _ = _ from fields, full, bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeLookup) root ks with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    rename_i entries
    by_cases fits : entries.length < 2 ^ 64 - 1
    · have : ¬ entries.length ≥ 2 ^ 64 - 1 := by omega
      simp only [Option.bind_some, pushTree, fits, this, ite_true, ite_false, Bool.false_eq_true]
      cases (evaluator% treeSet) root ks (.list (vs :: entries)) <;> rfl
    · have : entries.length ≥ 2 ^ 64 - 1 := by omega
      simp only [Option.bind_some, pushTree, fits, this, ite_true, ite_false, Bool.false_eq_true]
      rfl

theorem act_listReset (path : Keys ctx env keys ks)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.listReset name keys)) =
      written env state name ((evaluator% treeSet) root ks (.list [])) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeSet) root ks (.list []) <;> rfl

theorem act_blockTimeCompare {before : _root_.Bool}
    {deadline : Expr (.uint (2 ^ 64 - 1))} {t : Nat} (value : deadline.eval ctx env = .ok t)
    (most : t < 2 ^ 64) : result (act ctx env state (.blockTimeCompare dst before deadline)) =
      (timeAt ctx).map fun n =>
        ((dst, .bool (if before then decide (n < t) else decide (t < n))) :: env, state) := by
  unfold act timeAt
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator blockTimeResult
  simp only [bind, Except.bind, pure, Except.pure]
  cases ctx.blockTimeSeconds with
  | none => rfl
  | some n =>
    by_cases fits : n < 2 ^ 64
    · simp only [value, fits, most, ite_true, Option.bind_some, Option.map_some, result]
    · simp only [fits, ite_false, Option.bind_some, Option.map_none, throw, throwThe,
        MonadExceptOf.throw, result]

theorem act_readContractAddress :
    result (act ctx env state (.readContractAddress dst)) =
      (addressAt ctx).map fun bytes => ((dst, .bytes 32 bytes) :: env, state) := by
  unfold act addressAt
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator contractAddressValue
  simp only [bind, Except.bind, pure, Except.pure]
  cases ctx.ownContractAddress with
  | none => rfl
  | some bytes =>
    by_cases fits : bytes.length = 32 ∧ ∀ b ∈ bytes, b < 256
    · have : (bytes.length == 32 && bytes.all (· < 256)) = Bool.true := by simpa using fits
      rw [Option.bind_some, ite_eq_left fits]
      simp only [this, ite_true]
      rfl
    · have : (bytes.length == 32 && bytes.all (· < 256)) = Bool.false := by
        rw [← Bool.not_eq_true]; simpa using fits
      rw [Option.bind_some, ite_eq_right fits]
      simp only [this, Bool.false_eq_true, ite_false]
      rfl

theorem act_setInsert (path : Keys ctx env keys ks)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.setInsert name keys)) =
      written env state name ((evaluator% treeSet) root ks .null) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator insertSetAt
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeSet) root ks .null <;> rfl

theorem act_emptyMapPath (path : Keys ctx env keys ks)
    (missing : state.maps.lookup name = none) (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.emptyMapPath name keys)) =
      written env state name ((evaluator% treeSet) root ks (.map [])) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator resetMapAt
  simp only [at_, missing, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure, Option.isSome_none, Bool.and_false, Bool.false_eq_true,
    ite_false]
  cases (evaluator% treeSet) root ks (.map []) <;> rfl

theorem act_emptyMap {entries : List (Value × Value)}
    (at_ : state.maps.lookup name = some entries) :
    act ctx env state (.emptyMapPath name []) =
      .ok (env, { state with maps := updateAssoc name [] state.maps }) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator resetMapAt
  unfold_evaluator evaluatePath
  simp [at_, bind, Except.bind, pure, Except.pure]

theorem act_removePath (path : Keys ctx env keys ks)
    (missing : state.maps.lookup name = none) (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.removePath name keys)) =
      written env state name ((evaluator% treeRemove) root ks) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator removeMapAt
  simp only [at_, missing, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeRemove) root ks <;> rfl

theorem act_removeKey {k : Value} {entries : List (Value × Value)}
    (path : Keys ctx env keys [k]) (at_ : state.maps.lookup name = some entries) :
    act ctx env state (.removePath name keys) = .ok (env, { state with
      maps := updateAssoc name (entries.filter fun e => !(e.1 == k)) state.maps }) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator removeMapAt
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  rfl

/-- The size of the map at a path. -/
def sizeOf (root : LedgerValue) (ks : List Value) : Option Nat :=
  match (evaluator% treeLookup) root ks with
  | some (.map entries) => if entries.length < 2 ^ 64 then some entries.length else none
  | _ => none

private theorem size_at (missing : state.maps.lookup name = none)
    (at_ : state.trees.lookup name = some root) :
    result ((evaluator% mapSizeAt) state name ks) =
      (sizeOf root ks).map (Value.uint (2 ^ 64 - 1)) := by
  unfold_evaluator mapSizeAt
  unfold sizeOf
  simp only [missing, at_, Option.bind_some]
  have fits (n : Nat) : n > 2 ^ 64 - 1 ↔ ¬ n < 2 ^ 64 := by omega
  cases (evaluator% treeLookup) root ks with
  | none => cases ks.isEmpty <;> rfl
  | some v =>
    cases v <;> try (cases ks.isEmpty <;> rfl)
    rename_i entries
    simp only [ite_self, bind, Except.bind, pure, Except.pure, fits]
    by_cases small : entries.length < 2 ^ 64
    · simp [small, result]
    · simp [small, result]
      rfl

private theorem size_map {entries : List (Value × Value)}
    (at_ : state.maps.lookup name = some entries) :
    result ((evaluator% mapSizeAt) state name []) =
      (sizeOf (.map (lifted entries)) []).map (Value.uint (2 ^ 64 - 1)) := by
  unfold_evaluator mapSizeAt
  unfold sizeOf
  have fits (n : Nat) : n > 2 ^ 64 - 1 ↔ ¬ n < 2 ^ 64 := by omega
  simp only [at_, treeLookup_nil, lifted_length, List.isEmpty_nil, ite_true, bind, Except.bind,
    pure, Except.pure, fits]
  by_cases small : entries.length < 2 ^ 64
  · simp [small, result]
  · simp [small, result]
    rfl

/-- A root that the size and reset of a map look up: a tree, or a whole scalar map. -/
def Rooted (state : LedgerState) (name : String) (root : LedgerValue) (ks : List Value) : Prop :=
  (state.maps.lookup name = none ∧ state.trees.lookup name = some root) ∨
    ∃ entries, state.maps.lookup name = some entries ∧ root = .map (lifted entries) ∧ ks = []

theorem act_mapSize (path : Keys ctx env keys ks)
    (rooted : Rooted state name root ks) :
    result (act ctx env state (.mapSize name dst keys)) =
      (sizeOf root ks).map fun n => ((dst, .uint (2 ^ 64 - 1) n) :: env, state) := by
  have size : result ((evaluator% mapSizeAt) state name ks) =
      (sizeOf root ks).map (Value.uint (2 ^ 64 - 1)) := by
    rcases rooted with ⟨missing, at_⟩ | ⟨entries, at_, rfl, rfl⟩
    · exact size_at missing at_
    · exact size_map at_
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases found : (evaluator% mapSizeAt) state name ks <;> rw [found] at size <;>
    cases sizes : sizeOf root ks <;> rw [sizes] at size <;> simp_all [result]

theorem act_mapIsEmpty (path : Keys ctx env keys ks)
    (rooted : Rooted state name root ks) :
    result (act ctx env state (.mapIsEmpty name dst keys)) =
      (sizeOf root ks).map fun n => ((dst, .bool (n == 0)) :: env, state) := by
  have size : result ((evaluator% mapSizeAt) state name ks) =
      (sizeOf root ks).map (Value.uint (2 ^ 64 - 1)) := by
    rcases rooted with ⟨missing, at_⟩ | ⟨entries, at_, rfl, rfl⟩
    · exact size_at missing at_
    · exact size_map at_
  unfold act
  unfold_evaluator runGuardedActiveEffect
  unfold_evaluator mapIsEmptyAt
  simp only [show (evaluator% evaluatePath) ctx env keys = _ from path,
    bind, Except.bind, pure, Except.pure]
  cases found : (evaluator% mapSizeAt) state name ks <;> rw [found] at size <;>
    cases sizes : sizeOf root ks <;> rw [sizes] at size <;> simp_all [result]

/-! ### Record keys and record values -/

/-- The evaluated keys of a path that ends in a record key. -/
structure Entry (ctx : EvalContext) (env : EvalEnv) (keys : List PathKey)
    (values : List LedgerFieldExpr) (parents : List Value) (last : Value) : Prop where
  path : Keys ctx env keys parents
  last : (evaluator% evaluateRecordKey) ctx env values = .ok last

variable {values : List LedgerFieldExpr} {parents : List Value} {last : Value}

/-- The effects that address a record key. -/
def entryOf : Effect → Option (List PathKey × List LedgerFieldExpr)
  | .readRecordMap _ _ _ values keys | .readRecordMapComposite _ _ _ values _ keys
  | .memberRecordMap _ _ values keys | .memberRecordSet _ _ keys values
  | .writeRecordMap _ values _ _ keys
  | .writeRecordMapComposite _ _ values _ keys | .setInsertRecord _ keys values
  | .removeRecordMap _ values keys | .removeRecordSet _ keys values => some (keys, values)
  | _ => none

/-- The evaluator runs these effects through its ungated entry point. -/
theorem act_entry {effect : Effect}
    (has : entryOf effect = some (keys, values)) :
    act ctx env state effect = runEffectWithEnv ctx effect env state := by
  unfold entryOf at has
  split at has <;> try contradiction
  all_goals
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [runEffectsWithEnv, List.foldlM_cons, List.foldlM_nil, bind,
      Except.bind, pure, Except.pure]
    generalize runEffectWithEnv ctx _ env state = r
    cases r <;> rfl

theorem act_readRecordMap {ty : Ty}
    (path : Entry ctx env keys values parents last) (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.readRecordMap name dst ty values keys)) =
      match (evaluator% treeLookup) root (parents ++ [last]) with
      | some (.scalar raw) => (raw.as ty).bind fun t =>
        if (evaluator% canonical) ctx ty t then some ((dst, Value.pack ty t) :: env, state)
        else none
      | _ => none := by
  rw [act_entry rfl]
  unfold runEffectWithEnv
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path.path,
    path.last, bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeLookup) root (parents ++ [last]) with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    rename_i raw
    dsimp only
    cases raw.as ty with
    | none => rfl
    | some t =>
      simp only [Option.bind_some]
      cases (evaluator% canonical) ctx ty t <;> rfl

theorem act_memberRecordMap (path : Entry ctx env keys values parents last)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.memberRecordMap name dst values keys)) =
      (result ((evaluator% treeMember) root (parents ++ [last]))).map fun b =>
        ((dst, .bool b) :: env, state) := by
  rw [act_entry rfl]
  unfold runEffectWithEnv
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path.path,
    path.last, bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeMember) root (parents ++ [last]) <;> rfl

theorem act_memberRecordSet (path : Entry ctx env keys values parents last)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.memberRecordSet name dst keys values)) =
      (result ((evaluator% treeMember) root (parents ++ [last]))).map fun b =>
        ((dst, .bool b) :: env, state) := by
  rw [treeMember_snoc]
  rw [act_entry rfl]
  unfold runEffectWithEnv
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path.path,
    path.last, bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeLookup) root parents with
  | none => rfl
  | some v =>
    have one := treeMember_snoc last [] v
    rw [treeLookup_nil, List.nil_append] at one
    dsimp only at one ⊢
    cases there : (evaluator% treeMember) v [last] with
    | error _ =>
      rw [there] at one
      cases v <;> first | rfl | cases one
    | ok b =>
      rw [there] at one
      cases v <;> cases one
      rfl

theorem act_writeRecordMap {ty : Ty} {e : Expr ty} {t : ty.Denote}
    (path : Entry ctx env keys values parents last) (value : e.eval ctx env = .ok t)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.writeRecordMap name values ty e keys)) = written env state name
      ((evaluator% treeSet) root (parents ++ [last]) (.scalar (Value.pack ty t))) := by
  rw [act_entry rfl]
  unfold runEffectWithEnv
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path.path,
    path.last, value, bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeSet) root (parents ++ [last]) (.scalar (Value.pack ty t)) <;> rfl

theorem act_writeRecordMapComposite {type : Types.CompositeType}
    {items : List LedgerFieldExpr} {vs : List Value}
    (path : Entry ctx env keys values parents last) (fields : Fields ctx env items vs)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.writeRecordMapComposite name type values items keys)) =
      written env state name
        ((evaluator% treeSet) root (parents ++ [last]) (.composite type vs)) := by
  rw [act_entry rfl]
  unfold runEffectWithEnv
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path.path,
    path.last, show items.mapM _ = _ from fields, bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeSet) root (parents ++ [last]) (.composite type vs) <;> rfl

theorem act_writeCompositePath {type : Types.CompositeType}
    {items : List LedgerFieldExpr} {vs : List Value} (path : Keys ctx env keys ks)
    (fields : Fields ctx env items vs) (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.writeCompositePath name keys type items)) =
      written env state name ((evaluator% treeSet) root ks (.composite type vs)) := by
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path,
    show items.mapM _ = _ from fields, bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeSet) root ks (.composite type vs) <;> rfl

theorem act_setInsertRecord (path : Entry ctx env keys values parents last)
    (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.setInsertRecord name keys values)) =
      written env state name ((evaluator% treeSet) root (parents ++ [last]) .null) := by
  rw [act_entry rfl]
  unfold runEffectWithEnv
  unfold_evaluator insertSetAt
  simp only [at_, show (evaluator% evaluatePath) ctx env keys = _ from path.path,
    path.last, bind, Except.bind, pure, Except.pure]
  cases (evaluator% treeSet) root (parents ++ [last]) .null <;> rfl

theorem act_removeRecordMap (path : Entry ctx env keys values parents last)
    (missing : state.maps.lookup name = none) (at_ : state.trees.lookup name = some root) :
    result (act ctx env state (.removeRecordMap name values keys)) =
      written env state name ((evaluator% treeRemove) root (parents ++ [last])) := by
  rw [act_entry rfl]
  unfold runEffectWithEnv
  unfold_evaluator removeMapAt
  simp only [at_, missing,
    show (evaluator% evaluatePath) ctx env keys = _ from path.path, path.last, bind, Except.bind,
    pure, Except.pure]
  generalize parents ++ [last] = ks
  cases (evaluator% treeRemove) root ks <;> rcases ks with _ | ⟨_, _ | _⟩ <;> rfl

theorem act_removeRecordSet :
    act ctx env state (.removeRecordSet name keys values) =
      act ctx env state (.removeRecordMap name values keys) := by
  rw [act_entry rfl, act_entry rfl]
  unfold runEffectWithEnv
  rfl

/-! ### Operands of an effect that ran -/

set_option hygiene false in
local macro "refuses " value:ident : tactic => `(tactic| (
  unfold act
  unfold_evaluator runGuardedActiveEffect
  try unfold_evaluator counterLessThanValue
  simp only [$value:ident, bind, Except.bind]
  repeat' first | rfl | split))

private theorem eval_ran {α : Type} {r : Except String α} {out : EvalEnv × LedgerState}
    {effect : Effect} (ran : act ctx env state effect = .ok out)
    (refuse : ∀ err, r = .error err → result (act ctx env state effect) = none) :
    ∃ v, r = .ok v := by
  cases value : r with
  | ok v => exact ⟨v, rfl⟩
  | error err =>
    have := refuse err value
    rw [ran] at this
    cases this

variable {out : EvalEnv × LedgerState}

theorem ran_require {e : Expr .bool}
    (ran : act ctx env state (.require e) = .ok out) : ∃ v, e.eval ctx env = .ok v :=
  eval_ran ran fun _ value => by refuses value

theorem ran_emitEvent {kind : EventKind}
    {e : Expr (.bytes kind.payloadSize)} (ran : act ctx env state (.emitEvent kind e) = .ok out) :
    ∃ v, e.eval ctx env = .ok v :=
  eval_ran ran fun _ value => by refuses value

theorem ran_readMap {keyTy ty : Ty} {e : Expr keyTy}
    (ran : act ctx env state (.readMap name dst keyTy ty e) = .ok out) :
    ∃ v, e.eval ctx env = .ok v :=
  eval_ran ran fun _ value => by refuses value

theorem ran_readMember {keyTy ty : Ty} {e : Expr keyTy}
    (ran : act ctx env state (.readMember name dst keyTy ty e) = .ok out) :
    ∃ v, e.eval ctx env = .ok v :=
  eval_ran ran fun _ value => by refuses value

theorem ran_requireAbsent {keyTy : Ty} {e : Expr keyTy}
    (ran : act ctx env state (.requireAbsent name keyTy e) = .ok out) :
    ∃ v, e.eval ctx env = .ok v :=
  eval_ran ran fun _ value => by refuses value

theorem ran_writeCell {ty : Ty} {e : Expr ty}
    (ran : act ctx env state (.writeCell name ty e) = .ok out) : ∃ v, e.eval ctx env = .ok v :=
  eval_ran ran fun _ value => by refuses value

theorem ran_writeMap {keyTy ty : Ty} {e : Expr keyTy} {item : Expr ty}
    (ran : act ctx env state (.writeMap name keyTy ty e item) = .ok out) :
    (∃ v, e.eval ctx env = .ok v) ∧ ∃ v, item.eval ctx env = .ok v := by
  obtain ⟨k, key⟩ := eval_ran (r := e.eval ctx env) ran fun _ value => by refuses value
  exact ⟨⟨k, key⟩, eval_ran ran fun _ value => by
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [key, value, bind, Except.bind]
    repeat' first | rfl | split⟩

/-- The effects that evaluate a path first. -/
def pathOf : Effect → Option (List PathKey)
  | .readPath _ _ keys _ | .memberPath _ _ keys | .mapSize _ _ keys | .mapIsEmpty _ _ keys
  | .counterBound _ keys _ _
  | .counterRead _ _ keys | .counterLessThan _ _ keys _ | .counterAdjust _ keys _ _
  | .insertPath _ keys _ _ | .writePath _ keys _ _ | .setInsert _ keys
  | .emptyMapPath _ keys | .counterReset _ keys | .removePath _ keys
  | .writeCompositePath _ keys _ _ | .listLength _ _ keys | .listPopFront _ keys
  | .listPushFront _ keys _ _ | .listReset _ keys | .readCompositePath _ _ keys _ _
  | .listHead _ _ keys _ _ => some keys
  | _ => none

theorem ran_path {effect : Effect} (has : pathOf effect = some keys)
    (ran : act ctx env state effect = .ok out) : ∃ ks, Keys ctx env keys ks := by
  refine eval_ran ran fun _ value => ?_
  unfold pathOf at has
  split at has <;> cases has
  all_goals refuses value

theorem ran_entry {effect : Effect}
    (has : entryOf effect = some (keys, values)) (ran : act ctx env state effect = .ok out) :
    ∃ parents last, Entry ctx env keys values parents last := by
  have path : ∃ ks, Keys ctx env keys ks := by
    refine eval_ran ran fun _ value => ?_
    unfold entryOf at has
    split at has <;> cases has
    all_goals
      rw [act_entry rfl]
      unfold runEffectWithEnv
      simp only [value, bind, Except.bind]
      repeat' first | rfl | split
  obtain ⟨parents, path⟩ := path
  have last : ∃ k, (evaluator% evaluateRecordKey) ctx env values = .ok k := by
    refine eval_ran ran fun _ value => ?_
    replace path : (evaluator% evaluatePath) ctx env keys = .ok parents := path
    unfold entryOf at has
    split at has <;> cases has
    all_goals
      rw [act_entry rfl]
      unfold runEffectWithEnv
      simp only [path, value, bind, Except.bind]
      repeat' first | rfl | split
  exact ⟨parents, last.choose, path, last.choose_spec⟩

theorem ran_writeRecordMap {ty : Ty} {e : Expr ty}
    (path : Entry ctx env keys values parents last)
    (ran : act ctx env state (.writeRecordMap name values ty e keys) = .ok out) :
    ∃ v, e.eval ctx env = .ok v :=
  eval_ran ran fun _ value => by
    rw [act_entry rfl]
    unfold runEffectWithEnv
    simp only [show (evaluator% evaluatePath) ctx env keys = _ from path.path,
      path.last, value, bind, Except.bind]
    repeat' first | rfl | split

theorem ran_writeRecordMapComposite {type : Types.CompositeType}
    {items : List LedgerFieldExpr} (path : Entry ctx env keys values parents last)
    (ran : act ctx env state (.writeRecordMapComposite name type values items keys) = .ok out) :
    ∃ vs, Fields ctx env items vs :=
  eval_ran ran fun _ value => by
    rw [act_entry rfl]
    unfold runEffectWithEnv
    simp only [show (evaluator% evaluatePath) ctx env keys = _ from path.path,
      path.last, value, bind, Except.bind]
    repeat' first | rfl | split

theorem ran_writeCompositePath {type : Types.CompositeType}
    {items : List LedgerFieldExpr} (path : Keys ctx env keys ks)
    (ran : act ctx env state (.writeCompositePath name keys type items) = .ok out) :
    ∃ vs, Fields ctx env items vs :=
  eval_ran ran fun _ value => by
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [show (evaluator% evaluatePath) ctx env keys = _ from path, value,
      bind, Except.bind]
    repeat' first | rfl | split

theorem ran_listPushFront {type : Types.CompositeType}
    {items : List LedgerFieldExpr} (path : Keys ctx env keys ks)
    (ran : act ctx env state (.listPushFront name keys type items) = .ok out) :
    ∃ vs, Fields ctx env items vs :=
  eval_ran ran fun _ value => by
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [show (evaluator% evaluatePath) ctx env keys = _ from path, value,
      bind, Except.bind]
    repeat' first | rfl | split

theorem ran_blockTimeCompare {before : _root_.Bool}
    {deadline : Expr (.uint (2 ^ 64 - 1))}
    (ran : act ctx env state (.blockTimeCompare dst before deadline) = .ok out) :
    ∃ v, deadline.eval ctx env = .ok v :=
  eval_ran ran fun _ value => by
    unfold act
    unfold_evaluator runGuardedActiveEffect
    unfold_evaluator blockTimeResult
    simp only [value, bind, Except.bind]
    cases ctx.blockTimeSeconds with
    | none => rfl
    | some n => by_cases fits : n < 2 ^ 64 <;> simp only [fits, ite_true, ite_false] <;> rfl

theorem ran_counterLessThan {e : Expr (.uint (2 ^ 64 - 1))}
    (path : Keys ctx env keys ks)
    (ran : act ctx env state (.counterLessThan name dst keys e) = .ok out) :
    ∃ v, e.eval ctx env = .ok v :=
  eval_ran ran fun _ value => by
    unfold act
    unfold_evaluator runGuardedActiveEffect
    unfold_evaluator counterLessThanValue
    simp only [show (evaluator% evaluatePath) ctx env keys = _ from path, value,
      bind, Except.bind]
    rfl

theorem ran_counterBound {bound : CounterBound}
    {e : Expr (.uint (2 ^ 64 - 1))} (path : Keys ctx env keys ks)
    (ran : act ctx env state (.counterBound name keys bound e) = .ok out) :
    ∃ v, e.eval ctx env = .ok v :=
  eval_ran ran fun _ value => by
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [show (evaluator% evaluatePath) ctx env keys = _ from path, value,
      bind, Except.bind]
    repeat' first | rfl | split

theorem ran_counterAdjust {subtract : _root_.Bool}
    {e : Expr (.uint (2 ^ 32 - 1))} (path : Keys ctx env keys ks)
    (ran : act ctx env state (.counterAdjust name keys subtract e) = .ok out) :
    ∃ v, e.eval ctx env = .ok v :=
  eval_ran ran fun _ value => by
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [show (evaluator% evaluatePath) ctx env keys = _ from path, value,
      bind, Except.bind]
    repeat' first | rfl | split

theorem ran_insertPath {ty : Ty} {e : Expr ty} (path : Keys ctx env keys ks)
    (ran : act ctx env state (.insertPath name keys ty e) = .ok out) :
    ∃ v, e.eval ctx env = .ok v :=
  eval_ran ran fun _ value => by
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [show (evaluator% evaluatePath) ctx env keys = _ from path, value,
      bind, Except.bind]
    repeat' first | rfl | split

/-! ### Paths that end in a key -/

/-- Split a typed path at its last key. -/
theorem keys_last {s inner : Shape} {tys : List Key} {ks : List Value} {cs : List Cell}
    (at_ : s.at tys = some inner) (keys : encodeKeys tys ks = some cs) (some_ : cs ≠ []) :
    ∃ tp tl kp kl cp cl, tys = tp ++ [tl] ∧ ks = kp ++ [kl] ∧ cs = cp ++ [cl] ∧
      s.at tp = some (.map tl inner) ∧ encodeKeys tp kp = some cp ∧
      encodeKey tl kl = some cl := by
  induction ks generalizing s tys cs with
  | nil => cases tys <;> cases keys; exact absurd rfl some_
  | cons k ks ih =>
    obtain ⟨ty, tys, c, cs, rfl, rfl, one, two⟩ := encodeKeys_cons keys
    cases s <;> simp only [Shape.at, reduceCtorEq] at at_
    split at at_ <;> try contradiction
    rename_i agree
    subst agree
    cases cs with
    | nil =>
      cases ks with
      | cons _ _ => obtain ⟨_, _, _, _, _, h, _⟩ := encodeKeys_cons two; cases h
      | nil =>
        cases tys <;> cases two
        rename_i value
        have whole : value.at [] = some value := by cases value <;> rfl
        cases Option.some.inj (whole.symm.trans at_)
        exact ⟨[], _, [], k, [], c, rfl, rfl, rfl, rfl, rfl, one⟩
    | cons d cs =>
      obtain ⟨tp, tl, kp, kl, cp, cl, rfl, rfl, more, shape, front, last⟩ :=
        ih at_ two (by simp)
      refine ⟨_ :: tp, tl, k :: kp, kl, c :: cp, cl, rfl, rfl, by rw [more]; rfl, ?_, ?_, last⟩
      · simp only [Shape.at, ite_true, shape]
      · simp only [encodeKeys, one, front, Option.bind_some, Option.map_some]

/-- Storing an encoded value at a path stores the encoding of the source update. -/
theorem put_agrees {decls : List StateDecl} {xs : List Node} {i : Nat} {s inner : Shape}
    (encoded : encodeState decls state = some xs) (found : slotOf decls name = some (i, d, s))
    {tys : List Key} {cs parents : List Cell} {last : Cell} (at_ : s.at tys = some inner)
    (keys : encodeKeys tys ks = some cs) {value : LedgerValue} {node : Node}
    (enc : encodeTree inner value = some node) (split_ : slotCell i :: cs = parents ++ [last]) :
    ∃ root, stored state d = some root ∧ match (evaluator% treeSet) root ks value with
      | some root' => ∃ n, nodeChange (store · last node) (.array xs) parents =
          some (.array (xs.set i n)) ∧ encodeTree s root' = some n
      | none => nodeChange (store · last node) (.array xs) parents = none := by
  by_cases empty : cs = []
  · subst empty
    cases ks with
    | cons _ _ => obtain ⟨_, _, _, _, _, h, _⟩ := encodeKeys_cons keys; cases h
    | nil =>
      cases tys <;> cases keys
      cases Option.some.inj ((show s.at [] = some s by cases s <;> rfl).symm.trans at_)
      obtain ⟨root, n, have_, _, get⟩ := slot_stored encoded found
      have : parents = [] ∧ last = slotCell i := by
        cases parents with
        | nil => cases split_; exact ⟨rfl, rfl⟩
        | cons p ps => cases ps <;> cases split_
      obtain ⟨rfl, rfl⟩ := this
      refine ⟨root, have_, ?_⟩
      unfold_evaluator treeSet
      exact ⟨node, store_slot (slotOf_some found).2.2.2 get, enc⟩
  · obtain ⟨tp, tl, kp, kl, cp, cl, rfl, rfl, rfl, shape, front, one⟩ := keys_last at_ keys empty
    have : parents = slotCell i :: cp ∧ last = cl := by
      rw [← List.cons_append] at split_
      obtain ⟨a, b⟩ := List.append_inj' split_ rfl
      cases b
      exact ⟨a.symm, rfl⟩
    obtain ⟨rfl, rfl⟩ := this
    have := slot_change (F := putTree kl value) (f := (store · last node)) encoded found shape
      (fun v n stored => by
        obtain ⟨entries, nodes, rfl, rfl, eq⟩ := encodeTree_map stored
        refine ⟨_, rfl, ?_⟩
        simp only [encodeTree, entries_update encodeKey_beq eq one enc, Option.map_some])
      rfl front
    obtain ⟨root, have_, agree⟩ := this
    refine ⟨root, have_, ?_⟩
    rw [treeSet_snoc]
    exact agree

/-- Removing a key at a path removes the key of the source update. -/
theorem drop_agrees {decls : List StateDecl} {xs : List Node} {i : Nat} {s inner : Shape}
    (encoded : encodeState decls state = some xs) (found : slotOf decls name = some (i, d, s))
    {tys : List Key} {cs parents : List Cell} {last : Cell} (at_ : s.at tys = some inner)
    (keys : encodeKeys tys ks = some cs) (some_ : cs ≠ [])
    (split_ : slotCell i :: cs = parents ++ [last]) :
    ∃ root, stored state d = some root ∧ match (evaluator% treeRemove) root ks with
      | some root' => ∃ n, nodeChange (removeKey last) (.array xs) parents =
          some (.array (xs.set i n)) ∧ encodeTree s root' = some n
      | none => nodeChange (removeKey last) (.array xs) parents = none := by
  obtain ⟨tp, tl, kp, kl, cp, cl, rfl, rfl, rfl, shape, front, one⟩ := keys_last at_ keys some_
  have : parents = slotCell i :: cp ∧ last = cl := by
    rw [← List.cons_append] at split_
    obtain ⟨a, b⟩ := List.append_inj' split_ rfl
    cases b
    exact ⟨a.symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := this
  have := slot_change (F := dropTree kl) (f := removeKey last) encoded found shape
    (fun v n stored => by
      obtain ⟨entries, nodes, rfl, rfl, eq⟩ := encodeTree_map stored
      refine ⟨_, rfl, ?_⟩
      simp only [encodeTree, entries_filter encodeKey_beq eq one, Option.map_some])
    rfl front
  obtain ⟨root, have_, agree⟩ := this
  refine ⟨root, have_, ?_⟩
  rw [treeRemove_snoc]
  exact agree

end Noctium.EffectCall
