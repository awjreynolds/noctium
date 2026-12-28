import proofs.EffectCallEffects

/-! Every compiled effect runs in the source exactly when its instructions run. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step}
  {decls : List StateDecl} {Γ : Symbols} {env : EvalEnv} {state : LedgerState}
  {below : List (_root_.Bool × Node)} {xs : List Node} {name : String} {r : Reach}
  {used : Cells} {ks : List Value} {i : Nat} {inner : Shape} {d : StateDecl} {s : Shape}
  {root : LedgerValue}

/-! ### The addressed state -/

theorem Placed.named (p : Placed decls state xs w name r used ks i inner d s root) :
    d.name = name := (slotOf_some p.slot).2.1

theorem Placed.shaped (p : Placed decls state xs w name r used ks i inner d s root) :
    declShape d = some s := (slotOf_some p.slot).2.2.1

theorem Placed.encodes (p : Placed decls state xs w name r used ks i inner d s root)
    (encoded : encodeState decls state = some xs) : ∃ n, encodeTree s root = some n := by
  obtain ⟨_, n, stored, enc, _⟩ := slot_stored encoded p.slot
  cases Option.some.inj (p.stored.symm.trans stored)
  exact ⟨n, enc⟩

private theorem keys_nil {ks : List Value} {cs : List Cell}
    (keys : encodeKeys [] ks = some cs) : ks = [] := by
  cases ks with
  | nil => rfl
  | cons _ _ => cases keys

private theorem at_nil {s inner : Shape} (at_ : s.at [] = some inner) : s = inner :=
  Option.some.inj ((show s.at [] = some s by cases s <;> rfl).symm.trans at_)

/-- A cell effect addresses a scalar cell with an encodable value. -/
theorem Placed.cell (p : Placed decls state xs w name .cell used ks i inner d s root)
    (none_ : used.tys = []) (encoded : encodeState decls state = some xs) : ∃ ty v c,
      d.kind = .cell ty ∧ inner = .scalar ty ∧ ks = [] ∧ root = .scalar v ∧
        state.cells.lookup name = some v ∧ encodeValue ty v = some c := by
  have reach := p.reach
  have shaped := p.shaped
  unfold declShape at shaped
  have shape := p.shape
  have keys := p.keys
  rw [none_] at shape keys
  unfold Reach.admits at reach
  split at reach <;> try contradiction
  rename_i ty kind
  rw [kind] at shaped
  cases shaped
  obtain ⟨v, at_, rfl⟩ := stored_cell kind p.stored
  obtain ⟨n, enc⟩ := p.encodes encoded
  obtain ⟨c, enc, _⟩ := Option.map_eq_some_iff.mp enc
  rw [p.named] at at_
  exact ⟨ty, v, c, kind, (at_nil shape).symm, keys_nil keys, rfl, at_, enc⟩

/-- A map effect addresses a scalar map with encodable entries. -/
theorem Placed.flat {keyTy : Ty} (p : Placed decls state xs w name .flat used ks i inner d s root)
    (one : used.tys = [.scalar keyTy]) (encoded : encodeState decls state = some xs) : ∃ ty entries,
      d.kind = .map keyTy ty ∧ inner = .scalar ty ∧ root = .map (lifted entries) ∧
        state.maps.lookup name = some entries ∧ ∀ e ∈ entries,
          (∃ c, encodeValue keyTy e.1 = some c) ∧ ∃ c, encodeValue ty e.2 = some c := by
  have reach := p.reach
  have shaped := p.shaped
  unfold declShape at shaped
  have shape := p.shape
  rw [one] at shape
  unfold Reach.admits at reach
  split at reach <;> try contradiction
  rename_i key ty kind
  rw [kind] at shaped
  cases shaped
  simp only [Shape.at] at shape
  split at shape <;> try contradiction
  rename_i agree
  cases agree
  obtain ⟨entries, at_, rfl⟩ := stored_map kind p.stored
  obtain ⟨n, enc⟩ := p.encodes encoded
  obtain ⟨_, nodes, same, _, enc⟩ := encodeTree_map enc
  cases same
  rw [p.named] at at_
  refine ⟨ty, entries, kind, (Option.some.inj shape).symm, rfl, at_, fun e inside => ?_⟩
  obtain ⟨left, n, right⟩ := entries_typed enc (e.1, .scalar e.2)
    (List.mem_map.mpr ⟨e, inside, rfl⟩)
  obtain ⟨c, right, _⟩ := Option.map_eq_some_iff.mp right
  exact ⟨left, c, right⟩

theorem Placed.tree (p : Placed decls state xs w name .tree used ks i inner d s root) :
    ∃ t, d.kind = .tree t ∧ state.maps.lookup name = none ∧
      state.trees.lookup name = some root := by
  have reach := p.reach
  unfold Reach.admits at reach
  split at reach <;> try contradiction
  rename_i t kind
  exact ⟨t, kind, p.named ▸ stored_tree kind p.stored⟩

/-- A whole scalar map, or any path of a tree. -/
theorem Placed.whole (p : Placed decls state xs w name .whole used ks i inner d s root) :
    (∃ t, d.kind = .tree t ∧ state.maps.lookup name = none ∧
      state.trees.lookup name = some root) ∨
    ∃ key ty entries, d.kind = .map key ty ∧ ks = [] ∧ root = .map (lifted entries) ∧
      state.maps.lookup name = some entries := by
  have reach := p.reach
  have keys := p.keys
  unfold Reach.admits at reach
  split at reach <;> try contradiction
  · rename_i key ty kind
    have none_ : used.tys = [] := List.length_eq_zero_iff.mp (of_decide_eq_true reach)
    rw [none_] at keys
    obtain ⟨entries, at_, rfl⟩ := stored_map kind p.stored
    exact .inr ⟨key, ty, entries, kind, keys_nil keys, rfl, p.named ▸ at_⟩
  · rename_i t kind
    exact .inl ⟨t, kind, p.named ▸ stored_tree kind p.stored⟩

theorem Placed.rooted (p : Placed decls state xs w name .whole used ks i inner d s root) :
    Rooted state name root ks := by
  rcases p.whole with ⟨_, _, at_⟩ | ⟨_, _, entries, _, rfl, rfl, at_⟩
  · exact .inl at_
  · exact .inr ⟨entries, at_, rfl, rfl⟩

/-- One key of a scalar map, or any path of a tree. -/
theorem Placed.removal (p : Placed decls state xs w name .removal used ks i inner d s root) :
    (∃ t, d.kind = .tree t ∧ state.maps.lookup name = none ∧
      state.trees.lookup name = some root) ∨
    ∃ key ty k entries, d.kind = .map key ty ∧ ks = [k] ∧ root = .map (lifted entries) ∧
      state.maps.lookup name = some entries := by
  have reach := p.reach
  have keys := p.keys
  unfold Reach.admits at reach
  split at reach <;> try contradiction
  · rename_i key ty kind
    obtain ⟨_, one⟩ := List.length_eq_one_iff.mp (of_decide_eq_true reach)
    rw [one] at keys
    obtain ⟨entries, at_, rfl⟩ := stored_map kind p.stored
    cases ks with
    | nil => cases keys
    | cons k ks =>
      obtain ⟨_, _, _, _, same, _, _, more⟩ := encodeKeys_cons keys
      cases same
      cases keys_nil more
      exact .inr ⟨key, ty, k, entries, kind, rfl, rfl, p.named ▸ at_⟩
  · rename_i t kind
    exact .inl ⟨t, kind, p.named ▸ stored_tree kind p.stored⟩

theorem writes_tree {effect : Effect} {t : LedgerValueType} (kind : d.kind = .tree t)
    (named : d.name = name) (missing : state.maps.lookup name = none) {next : Option LedgerValue}
    (acted : result (act ctx env state effect) = written env state name next) :
    Writes ctx env state effect d next := by
  subst named
  cases next with
  | none => exact acted
  | some root => exact ⟨_, result_some.mp acted, replace_tree kind missing root⟩

private theorem counter_value {v : LedgerValue} {n : Node}
    (enc : encodeTree .counter v = some n) :
    ∃ count, v = .scalar (.uint (2 ^ 64 - 1) count) ∧ count ≤ 2 ^ 64 - 1 := by
  unfold encodeTree at enc
  split at enc <;> try contradiction
  rw [Option.ite_none_right_eq_some] at enc
  obtain ⟨⟨rfl, most⟩, _⟩ := enc
  exact ⟨_, rfl, most⟩

private theorem set_flat (k v : Value) (entries : List (Value × Value)) :
    (evaluator% treeSet) (.map (lifted entries)) [k] (.scalar v) =
      some (.map (lifted (updateAssoc k v entries))) := by
  rw [← lifted_update]
  exact treeSet_snoc (.scalar v) k [] _

private theorem drop_flat (k : Value) (entries : List (Value × Value)) :
    (evaluator% treeRemove) (.map (lifted entries)) [k] =
      some (.map (lifted (entries.filter fun e => !(e.1 == k)))) := by
  rw [← lifted_filter]
  exact treeRemove_snoc k [] _

private theorem fresh_fine {tag : Nat} : ∀ s ∈ fresh tag, s.Fine w :=
  List.forall_mem_cons.mpr ⟨push_fine (by simp [Part.Fine]),
    List.forall_mem_singleton.mpr (plain_fine (by simp [Sym.fields, lit]))⟩

/-! ### One effect -/

section
variable (ready : Ready ctx w steps decls Γ env state xs)
include ready

omit ready in
private theorem cell_good {ty : Ty} {e : Expr ty} {p : Piece} {effect : Effect} {m : Machine}
    (tried : Tried ctx hash w steps p effect env state m)
    (ran : ∀ {out}, act ctx env state effect = .ok out → ∃ v, e.eval ctx env = .ok v) :
    Good ctx hash w steps (e.eval ctx env) :=
  tried.imp And.left fun ⟨law, _, _, went, _⟩ => ⟨law, ran went⟩

private theorem path_good {effect : Effect} {keys : List PathKey}
    (found : locateKeys steps Γ keys = some used) (has : pathOf effect = some keys) {p : Piece}
    {m : Machine} (tried : Tried ctx hash w steps p effect env state m) :
    ∃ ks, Keys ctx env keys ks ∧ encodeKeys used.tys ks = some (used.cells.map (·.read w)) ∧
      used.Ok ctx hash w :=
  locateKeys_sound ready.modulus ready.defined ready.bound found
    (tried.imp And.left fun ⟨law, _, _, went, _⟩ => ⟨law, ran_path has went⟩)

theorem readCell_agrees {dst : String} {ty : Ty} {p : Piece}
    (compiled : compileEffect steps decls Γ (.readCell name dst ty) = some p) :
    Agrees ctx hash w steps decls p (.readCell name dst ty) env state below xs := by
  refine loadScalar_agrees (ks := []) ready compiled ⟨by simp, by simp, by simp⟩ rfl
    fun i d s root placed => ?_
  obtain ⟨_, v, c, _, same, _, rfl, at_, enc⟩ := placed.cell rfl ready.encoded
  cases same
  obtain ⟨t, rfl, typed, canon⟩ := encodeValue_typed (ctx := ctx) ready.modulus enc
  rw [act_readCell at_ typed canon]
  simp [scalarAt, treeLookup_nil, typed, canon, result]

/-- One located key with its value. -/
private theorem key_cell {keyTy : Ty} {key : Expr keyTy}
    (found : locateCell steps Γ key = some used)
    (good : Good ctx hash w steps (key.eval ctx env)) :
    ∃ k, key.eval ctx env = .ok k ∧ used.tys = [.scalar keyTy] ∧
      encodeKeys used.tys [Value.pack keyTy k] = some (used.cells.map (·.read w)) ∧
      used.Ok ctx hash w := by
  obtain ⟨k, c, value, _, tys, cells, enc, ok⟩ :=
    locateCell_sound (hash := hash) ready.modulus ready.defined ready.bound found good
  refine ⟨k, value, tys, ?_, ok⟩
  rw [tys, cells]
  simp only [encodeKeys, encodeKey, enc, Option.bind_some, Option.map_some, List.map_cons,
    List.map_nil]

theorem readMap_agrees {dst : String} {keyTy ty : Ty} {key : Expr keyTy} {p : Piece}
    (compiled : compileEffect steps decls Γ (.readMap name dst keyTy ty key) = some p) :
    Agrees ctx hash w steps decls p (.readMap name dst keyTy ty key) env state below xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨k, value, tys, keys, ok⟩ := key_cell ready found
    (cell_good tried (ran_readMap))
  refine loadScalar_agrees ready compiled ok keys (fun i d s root placed => ?_) tried
  obtain ⟨_, entries, _, same, rfl, at_, _⟩ := placed.flat tys ready.encoded
  cases same
  rw [act_readMap value at_]
  simp only [scalarAt, treeLookup_cons, lifted_lookup]
  cases entries.lookup (Value.pack keyTy k) with
  | none => rfl
  | some raw =>
    simp only [Option.map_some, Option.bind_some, treeLookup_nil]
    cases raw.as ty with
    | none => rfl
    | some t => simp only [Option.bind_some]; split <;> rfl

theorem readPath_agrees {dst : String} {keys : List PathKey} {ty : Ty} {p : Piece}
    (compiled : compileEffect steps decls Γ (.readPath name dst keys ty) = some p) :
    Agrees ctx hash w steps decls p (.readPath name dst keys ty) env state below xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready found rfl tried
  refine loadScalar_agrees ready compiled ok keys (fun i d s root placed => ?_) tried
  obtain ⟨_, _, _, at_⟩ := placed.tree
  rw [act_readPath path at_, scalarAt]
  cases (evaluator% treeLookup) root ks with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    rename_i raw
    dsimp only
    cases raw.as ty with
    | none => rfl
    | some t => simp only [Option.bind_some]; split <;> rfl

omit ready in
/-- Encoded entries of a scalar map are canonical. -/
private theorem flat_canonical (modulus : ctx.modulus = Field.modulus) {keyTy ty : Ty}
    {entries : List (Value × Value)} (typed : ∀ e ∈ entries,
      (∃ c, encodeValue keyTy e.1 = some c) ∧ ∃ c, encodeValue ty e.2 = some c) :
    ∀ e ∈ entries, ∃ a b, e.1.as keyTy = some a ∧ e.2.as ty = some b ∧
      (evaluator% canonical) ctx keyTy a = Bool.true ∧
      (evaluator% canonical) ctx ty b = Bool.true := by
  intro e inside
  obtain ⟨⟨_, left⟩, _, right⟩ := typed e inside
  obtain ⟨a, _, one, good⟩ := encodeValue_typed (ctx := ctx) modulus left
  obtain ⟨b, _, two, fine⟩ := encodeValue_typed (ctx := ctx) modulus right
  exact ⟨a, b, one, two, good, fine⟩

theorem readMember_agrees {dst : String} {keyTy ty : Ty} {key : Expr keyTy} {p : Piece}
    (compiled : compileEffect steps decls Γ (.readMember name dst keyTy ty key) = some p) :
    Agrees ctx hash w steps decls p (.readMember name dst keyTy ty key) env state below xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨j, shape⟩, place_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, same, loaded⟩ := Option.bind_eq_some_iff.mp compiled
  have same : shape = .scalar ty := by simpa [guard] using same
  subst same
  obtain ⟨k, value, tys, keys, ok⟩ := key_cell ready found
    (cell_good tried (ran_readMember))
  refine loadMember_agrees ready loaded ok keys (fun i inner d s root placed => ?_) tried
  obtain ⟨_, _, _, other⟩ := place_some (state := state) ready.encoded place_ keys
  cases Option.some.inj (placed.slot.symm.trans other.slot)
  obtain ⟨_, entries, kind, same, rfl, at_, typed⟩ := placed.flat tys ready.encoded
  obtain ⟨_, _, kind', same', _⟩ := other.flat tys ready.encoded
  cases kind.symm.trans kind'
  cases same'
  rw [act_readMember value at_ (flat_canonical ready.modulus typed), memberAt,
    show [Value.pack keyTy k] = [] ++ [Value.pack keyTy k] from rfl, treeMember_snoc,
    treeLookup_nil]
  simp only [lifted_lookup, Option.isSome_map]
  rfl

/-- An absent key is a membership read that finds nothing. -/
theorem absent_member {dst : String} {keyTy ty : Ty}
    {key : Expr keyTy} {p : Piece}
    (compiled : compileEffect steps decls Γ (.readMember name dst keyTy ty key) = some p)
    (good : Good ctx hash w steps (key.eval ctx env)) :
    ∃ b, act ctx env state (.readMember name dst keyTy ty key) =
        .ok ((dst, .bool b) :: env, state) ∧
      result (act ctx env state (.requireAbsent name keyTy key)) =
        if b then none else some (env, state) := by
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨j, shape⟩, place_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, same, _⟩ := Option.bind_eq_some_iff.mp compiled
  have same : shape = .scalar ty := by simpa [guard] using same
  subst same
  obtain ⟨k, value, tys, keys, _⟩ := key_cell ready found good
  obtain ⟨d, s, root, placed⟩ := place_some (state := state) ready.encoded place_ keys
  obtain ⟨_, entries, _, same, _, at_, typed⟩ := placed.flat tys ready.encoded
  cases same
  exact ⟨_, act_readMember value at_ (flat_canonical ready.modulus typed),
    act_requireAbsent value at_⟩

theorem memberPath_agrees {dst : String} {keys : List PathKey} {p : Piece}
    (compiled : compileEffect steps decls Γ (.memberPath name dst keys) = some p) :
    Agrees ctx hash w steps decls p (.memberPath name dst keys) env state below xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready found rfl tried
  refine loadMember_agrees ready compiled ok keys (fun i inner d s root placed => ?_) tried
  obtain ⟨_, _, _, at_⟩ := placed.tree
  exact act_memberPath path at_

theorem mapSize_agrees {dst : String} {keys : List PathKey} {p : Piece}
    (compiled : compileEffect steps decls Γ (.mapSize name dst keys) = some p) :
    Agrees ctx hash w steps decls p (.mapSize name dst keys) env state below xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready found rfl tried
  exact loadSize_agrees ready compiled ok keys
    (fun _ _ _ _ _ placed => act_mapSize path placed.rooted) tried

theorem mapIsEmpty_agrees {dst : String} {keys : List PathKey} {p : Piece}
    (compiled : compileEffect steps decls Γ (.mapIsEmpty name dst keys) = some p) :
    Agrees ctx hash w steps decls p (.mapIsEmpty name dst keys) env state below xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready found rfl tried
  exact loadEmpty_agrees ready compiled ok keys
    (fun _ _ _ _ _ placed => act_mapIsEmpty path placed.rooted) tried

omit ready in
/-- The evaluator accepts every encoded count. -/
private theorem count_value (modulus : ctx.modulus = Field.modulus) {count : Nat}
    (most : count ≤ 2 ^ 64 - 1) :
    (evaluator% counterValueAt) ctx (.scalar (.uint (2 ^ 64 - 1) count)) [] = .ok count := by
  have fits : count < Field.modulus := Nat.lt_of_le_of_lt most (show 2 ^ 64 - 1 < _ by decide)
  have wide : 18446744073709551615 ≤ ScalarPolicy.maxUint := by decide
  unfold_evaluator counterValueAt
  simp [treeLookup_nil, Value.as, canonical_eq, modulus, most, fits, wide, pure,
    Except.pure]

private theorem count_at (placed : Placed decls state xs w name r used ks i .counter d s root) :
    result ((evaluator% counterValueAt) ctx root ks) = countAt root ks := by
  obtain ⟨_, _, look⟩ := read_agrees ready.encoded placed.slot placed.shape placed.keys
  cases Option.some.inj (placed.stored.symm.trans ‹_›)
  rw [counter_at]
  unfold countAt
  revert look
  cases (evaluator% treeLookup) root ks with
  | none => intro _; rfl
  | some v =>
    rintro ⟨n, _, enc⟩
    obtain ⟨count, rfl, most⟩ := counter_value enc
    rw [Option.bind_some, count_value ready.modulus most]
    simp [result, most]

theorem counterRead_agrees {dst : String} {keys : List PathKey} {p : Piece}
    (compiled : compileEffect steps decls Γ (.counterRead name dst keys) = some p) :
    Agrees ctx hash w steps decls p (.counterRead name dst keys) env state below xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready found rfl tried
  refine loadCount_agrees ready compiled ok keys (fun i d s root placed => ?_) tried
  obtain ⟨_, _, _, at_⟩ := placed.tree
  rw [act_counterRead path at_, count_at ready placed]

theorem counterLessThan_agrees {dst : String} {keys : List PathKey}
    {limit : Expr (.uint (2 ^ 64 - 1))} {p : Piece}
    (compiled : compileEffect steps decls Γ (.counterLessThan name dst keys limit) = some p) :
    Agrees ctx hash w steps decls p (.counterLessThan name dst keys limit) env state below xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨a, more⟩, word, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready found rfl tried
  obtain ⟨t, value, canon, at_, most, _, extra⟩ := locateWord_sound (hash := hash) ready.modulus
    ready.defined ready.bound word (cell_good tried (ran_counterLessThan path))
  refine loadLess_agrees ready compiled ok extra keys at_ (Nat.lt_of_le_of_lt most (by decide))
    (fun i d s root placed => ?_) tried
  obtain ⟨_, _, _, held⟩ := placed.tree
  rw [act_counterLessThan path value canon held, count_at ready placed]

theorem counterBound_agrees {keys : List PathKey} {bound : CounterBound}
    {threshold : Expr (.uint (2 ^ 64 - 1))} {p : Piece}
    (compiled : compileEffect steps decls Γ (.counterBound name keys bound threshold) = some p) :
    Agrees ctx hash w steps decls p (.counterBound name keys bound threshold) env state below
      xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨a, more⟩, word, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready found rfl tried
  obtain ⟨t, value, canon, at_, most, _, extra⟩ := locateWord_sound (hash := hash) ready.modulus
    ready.defined ready.bound word (cell_good tried (ran_counterBound path))
  refine revise_agrees ready (F := boundTree ctx bound t)
    (f := boundCount bound (a.read w.native)) compiled ok extra keys (fun n => ?_)
    (fun path n _ _ => ?_) rfl (fun inner shape v n enc => ?_)
    (fun i inner d s root placed => ?_) tried
  · cases bound <;> simp only [boundSyms, List.cons_append, List.nil_append,
      List.forall_mem_cons] <;>
      exact ⟨push_fine (by simp [countSym, Part.Fine]),
        plain_fine (by simp [Sym.fields, lit]), plain_fine (by simp [Sym.fields, lit]),
        plain_fine (by simp [Sym.fields, lit]), plain_fine (by simp [Sym.fields, lit]),
        plain_fine (by simp [Sym.fields, lit]), plain_fine (by simp [Sym.fields, lit]),
        plain_fine (by simp [Sym.fields, lit]), nofun⟩
  · cases bound with
    | raiseTo => exact bound_run .raiseTo (a.read w.native) path n
    | lowerTo => exact bound_run .lowerTo (a.read w.native) path n
  · cases of_decide_eq_true shape
    obtain ⟨count, rfl, fits⟩ := counter_value enc
    have small : count < 2 ^ 64 := Nat.lt_of_le_of_lt fits (by decide)
    have valid : t < 2 ^ 64 := Nat.lt_of_le_of_lt most (by decide)
    have wide : (scalar count).val = count := scalar_no_wrap _ (Nat.lt_trans small (by decide))
    have same : a.read w.native = scalar t :=
      Fin.ext (at_.trans (scalar_no_wrap _ (Nat.lt_trans valid (by decide))).symm)
    simp only [encodeTree, true_and, fits, ite_true, Option.some.injEq] at enc
    subst enc
    simp only [boundTree, count_value ready.modulus fits, result, Option.map_some, boundCount,
      countCell, number_one, Option.bind_eq_bind, Option.bind_some, wide, at_, valid, small, ite_true]
    cases bound with
    | raiseTo =>
      by_cases keep : t < count
      · simp [CounterBound.select, keep, Nat.max_eq_left (Nat.le_of_lt keep), encodeTree, fits, countCell]
      · simp [CounterBound.select, keep, Nat.max_eq_right (Nat.le_of_not_gt keep), encodeTree, most,
          countCell, same]
    | lowerTo =>
      by_cases keep : count < t
      · simp [CounterBound.select, keep, Nat.min_eq_left (Nat.le_of_lt keep), encodeTree, fits, countCell]
      · simp [CounterBound.select, keep, Nat.min_eq_right (Nat.le_of_not_gt keep), encodeTree, most,
          countCell, same]
  · obtain ⟨_, kind, missing, held⟩ := placed.tree
    exact writes_tree kind placed.named missing (act_counterBound path value canon held)

theorem counterAdjust_agrees {keys : List PathKey} {subtract : _root_.Bool}
    {amount : Expr (.uint (2 ^ 32 - 1))} {p : Piece}
    (compiled : compileEffect steps decls Γ (.counterAdjust name keys subtract amount) = some p) :
    Agrees ctx hash w steps decls p (.counterAdjust name keys subtract amount) env state below
      xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨a, more⟩, word, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready found rfl tried
  obtain ⟨t, value, _, at_, most, _, extra⟩ := locateWord_sound (hash := hash) ready.modulus
    ready.defined ready.bound word (cell_good tried (ran_counterAdjust path))
  refine revise_agrees ready (F := bumpTree ctx subtract t)
    (f := bumpCount subtract (a.read w.native).val) compiled ok extra keys (fun n => ?_)
    (fun path n _ _ => bump_run subtract _ path n) rfl (fun inner shape v n enc => ?_)
    (fun i inner d s root placed => ?_) tried
  · refine List.forall_mem_cons.mpr ⟨plain_fine (by simp [Sym.fields, lit]) ?_,
      List.forall_mem_singleton.mpr (plain_fine (by simp [Sym.fields, lit]))⟩
    change (a.read w.native).val < 2 ^ 32
    rw [at_]
    exact Nat.lt_of_le_of_lt most (by decide)
  · cases of_decide_eq_true shape
    rw [at_]
    obtain ⟨count, rfl, fits⟩ := counter_value enc
    have small : count < 2 ^ 64 := Nat.lt_of_le_of_lt fits (by decide)
    have wide : (scalar count).val = count := scalar_no_wrap _ (Nat.lt_trans small (by decide))
    simp only [encodeTree, true_and, fits, ite_true, Option.some.injEq] at enc
    subst enc
    simp only [bumpTree, count_value ready.modulus fits, result, Option.bind_some, bumpCount,
      countCell, number_one, wide, small, ite_true]
    unfold_evaluator adjustCounter
    unfold adjusted
    cases subtract
    · by_cases over : count + t < 2 ^ 64
      · have : ¬ count > 2 ^ 64 - 1 - t := by omega
        have top : count + t ≤ 2 ^ 64 - 1 := by omega
        simp [this, over, top, encodeTree, countCell, pure, Except.pure]
      · have : count > 2 ^ 64 - 1 - t := by omega
        simp [this, over, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · by_cases under : t ≤ count
      · have : ¬ count < t := by omega
        have top : count - t ≤ 2 ^ 64 - 1 := by omega
        simp [this, under, small, top, encodeTree, countCell, pure, Except.pure]
      · have : count < t := by omega
        simp [this, under, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · obtain ⟨_, kind, missing, held⟩ := placed.tree
    exact writes_tree kind placed.named missing (act_counterAdjust path value held)

/-- A located value for a write, evaluated on both sides. -/
private theorem value_cell {ty : Ty} {e : Expr ty} {more : Cells}
    (found : locateCell steps Γ e = some more) (good : Good ctx hash w steps (e.eval ctx env)) :
    ∃ v c, e.eval ctx env = .ok v ∧ more.cells = [c] ∧
      encodeValue ty (Value.pack ty v) = some (c.read w) ∧ more.Ok ctx hash w := by
  obtain ⟨v, c, value, _, _, cells, enc, ok⟩ :=
    locateCell_sound (hash := hash) ready.modulus ready.defined ready.bound found good
  exact ⟨v, c, value, cells, enc, ok⟩

private theorem storeScalar_agrees {ty : Ty} {v : ty.Denote} {more : Cells}
    {c : SymCell} {p : Piece} {effect : Effect}
    (compiled : storeScalar decls name r used more ty = some p) (ok : used.Ok ctx hash w)
    (extra : more.Ok ctx hash w) (cells : more.cells = [c])
    (enc : encodeValue ty (Value.pack ty v) = some (c.read w))
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (acted : ∀ i d s root, Placed decls state xs w name r used ks i (.scalar ty) d s root →
      Writes ctx env state effect d ((evaluator% treeSet) root ks (.scalar (Value.pack ty v)))) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  obtain ⟨pushes, enc⟩ := scalar_pushes enc
  unfold storeScalar at compiled
  rw [cells] at compiled
  exact store_agrees ready compiled ok extra keys pushes
    (List.forall_mem_singleton.mpr (push_fine (extra.fine c (by simp [cells])))) enc
    fun i inner d s root placed same => by
      cases of_decide_eq_true same
      exact acted i d s root placed

theorem writeCell_agrees {ty : Ty} {e : Expr ty} {p : Piece}
    (compiled : compileEffect steps decls Γ (.writeCell name ty e) = some p) :
    Agrees ctx hash w steps decls p (.writeCell name ty e) env state below xs := by
  intro tried
  obtain ⟨more, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨v, c, value, cells, enc, extra⟩ := value_cell ready found
    (cell_good tried (ran_writeCell))
  refine storeScalar_agrees (ks := []) ready compiled ⟨by simp, by simp, by simp⟩ extra cells enc
    rfl (fun i d s root placed => ?_) tried
  obtain ⟨_, old, _, kind, same, _, rfl, at_, old_enc⟩ := placed.cell rfl ready.encoded
  cases same
  obtain ⟨_, _, typed, _⟩ := encodeValue_typed (ctx := ctx) ready.modulus old_enc
  rw [← placed.named] at at_ ⊢
  exact ⟨_, act_writeCell value at_ (by rw [typed]; rfl), replace_cell kind _⟩

theorem writeMap_agrees {keyTy ty : Ty} {key : Expr keyTy} {e : Expr ty} {p : Piece}
    (compiled : compileEffect steps decls Γ (.writeMap name keyTy ty key e) = some p) :
    Agrees ctx hash w steps decls p (.writeMap name keyTy ty key e) env state below xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨more, two, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨k, item, tys, keys, ok⟩ := key_cell ready one
    (cell_good tried fun ran => (ran_writeMap ran).1)
  obtain ⟨v, c, value, cells, enc, extra⟩ := value_cell ready two
    (cell_good tried fun ran => (ran_writeMap ran).2)
  refine storeScalar_agrees ready compiled ok extra cells enc keys
    (fun i d s root placed => ?_) tried
  obtain ⟨_, entries, kind, same, rfl, at_, typed⟩ := placed.flat tys ready.encoded
  cases same
  rw [set_flat]
  rw [← placed.named] at at_ ⊢
  refine ⟨_, act_writeMap item value at_ fun e inside => ?_, replace_map kind _⟩
  obtain ⟨⟨_, left⟩, _, right⟩ := typed e inside
  obtain ⟨a, _, one, _⟩ := encodeValue_typed (ctx := ctx) ready.modulus left
  obtain ⟨b, _, two, _⟩ := encodeValue_typed (ctx := ctx) ready.modulus right
  exact ⟨a, b, one, two⟩

theorem insertPath_agrees {keys : List PathKey} {ty : Ty} {e : Expr ty} {p : Piece}
    (compiled : compileEffect steps decls Γ (.insertPath name keys ty e) = some p) :
    Agrees ctx hash w steps decls p (.insertPath name keys ty e) env state below xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨more, two, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready one rfl tried
  obtain ⟨v, c, value, cells, enc, extra⟩ := value_cell ready two
    (cell_good tried (ran_insertPath path))
  refine storeScalar_agrees ready compiled ok extra cells enc keys
    (fun i d s root placed => ?_) tried
  obtain ⟨_, kind, missing, at_⟩ := placed.tree
  exact writes_tree kind placed.named missing (act_putPath path value at_)

theorem writePath_agrees {keys : List PathKey} {ty : Ty} {e : Expr ty} {p : Piece}
    (compiled : compileEffect steps decls Γ (.writePath name keys ty e) = some p) :
    Agrees ctx hash w steps decls p (.writePath name keys ty e) env state below xs := by
  have same := act_writePath (ctx := ctx) (env := env) (state := state) (name := name)
    (keys := keys) (e := e)
  intro tried
  unfold Tried Sourced at tried
  rw [same] at tried
  obtain ⟨new, state', xs', ran⟩ := insertPath_agrees ready compiled tried
  exact ⟨new, state', xs', { ran with source := same.trans ran.source }⟩

theorem setInsert_agrees {keys : List PathKey} {p : Piece}
    (compiled : compileEffect steps decls Γ (.setInsert name keys) = some p) :
    Agrees ctx hash w steps decls p (.setInsert name keys) env state below xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready one rfl tried
  refine store_agrees ready compiled ok ⟨by simp, by simp, by simp⟩ keys
    (value := .null) (node := .null) (fun _ _ => rfl) fresh_fine
    (fun inner same => by cases of_decide_eq_true same; rfl)
    (fun i inner d s root placed _ => ?_) tried
  obtain ⟨_, kind, missing, at_⟩ := placed.tree
  exact writes_tree kind placed.named missing (act_setInsert path at_)

theorem counterReset_agrees {keys : List PathKey} {p : Piece}
    (compiled : compileEffect steps decls Γ (.counterReset name keys) = some p) :
    Agrees ctx hash w steps decls p (.counterReset name keys) env state below xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready one rfl tried
  refine store_agrees ready compiled ok ⟨by simp, by simp, by simp⟩ keys
    (value := .scalar (.uint (2 ^ 64 - 1) 0)) (node := .cell (countCell 0)) (fun _ _ => rfl)
    (List.forall_mem_singleton.mpr (push_fine (by simp [Part.Fine])))
    (fun inner same => by cases of_decide_eq_true same; rfl)
    (fun i inner d s root placed _ => ?_) tried
  obtain ⟨_, kind, missing, at_⟩ := placed.tree
  exact writes_tree kind placed.named missing (act_counterReset path at_)

theorem blockTime_agrees (scene : Surrounds ctx below) {dst : String} {before : _root_.Bool}
    {deadline : Expr (.uint (2 ^ 64 - 1))} {p : Piece}
    (compiled : compileEffect steps decls Γ (.blockTimeCompare dst before deadline) = some p) :
    Agrees ctx hash w steps decls p (.blockTimeCompare dst before deadline) env state below
      xs := by
  intro tried
  obtain ⟨⟨a, more⟩, word, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨t, value, _, at_, most, _, extra⟩ := locateWord_sound (hash := hash) ready.modulus
    ready.defined ready.bound word (cell_good tried (ran_blockTimeCompare))
  have most : t < 2 ^ 64 := Nat.lt_of_le_of_lt most (by decide)
  exact loadTime_agrees ready scene compiled extra at_ most
    (act_blockTimeCompare value most) tried

theorem listLength_agrees {dst : String} {keys : List PathKey} {p : Piece}
    (compiled : compileEffect steps decls Γ (.listLength name dst keys) = some p) :
    Agrees ctx hash w steps decls p (.listLength name dst keys) env state below xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready found rfl tried
  refine loadLength_agrees ready compiled ok keys (fun i inner d s root placed => ?_) tried
  obtain ⟨_, _, _, at_⟩ := placed.tree
  exact act_listLength path at_

theorem listPopFront_agrees {keys : List PathKey} {p : Piece}
    (compiled : compileEffect steps decls Γ (.listPopFront name keys) = some p) :
    Agrees ctx hash w steps decls p (.listPopFront name keys) env state below xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready found rfl tried
  refine revise_agrees ready (F := popTree) (f := dropHead) compiled ok
    ⟨by simp, by simp, by simp⟩ keys (fun n => ?_) (fun path n _ _ => drop_run path n) rfl
    (fun inner shape v n enc => ?_) (fun i inner d s root placed => ?_) tried
  · simp only [popSyms, List.forall_mem_cons]
    exact ⟨plain_fine (by simp [Sym.fields, lit]), item_fine 0,
      plain_fine (by simp [Sym.fields, lit]), plain_fine (by simp [Sym.fields, lit]), item_fine 1,
      plain_fine (by simp [Sym.fields, lit]), nofun⟩
  · cases inner <;> simp only [Bool.false_eq_true] at shape
    obtain ⟨entries, rfl, most, node⟩ := list_value enc
    cases entries with
    | nil => cases node; exact ⟨_, rfl, enc⟩
    | cons vs rest =>
      obtain ⟨head, first, node⟩ := Option.bind_eq_some_iff.mp node
      obtain ⟨tail, more, rfl⟩ := Option.map_eq_some_iff.mp node
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp first
      refine ⟨tail, rfl, ?_⟩
      have : rest.length < 2 ^ 64 := Nat.lt_of_succ_lt most
      simp only [encodeTree, List.tail_cons, this, ite_true, more]
  · obtain ⟨_, kind, missing, at_⟩ := placed.tree
    exact writes_tree kind placed.named missing (act_listPopFront path at_)

theorem listPushFront_agrees {keys : List PathKey} {items : List LedgerFieldExpr}
    {type : Types.CompositeType} {p : Piece}
    (compiled : compileEffect steps decls Γ (.listPushFront name keys type items) = some p) :
    Agrees ctx hash w steps decls p (.listPushFront name keys type items) env state below
      xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨more, two, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, some_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready one rfl tried
  obtain ⟨vs, fields, _, head, extra⟩ := locateFields_sound (hash := hash) ready.modulus
    ready.defined ready.bound two (tried.imp And.left fun ⟨law, _, _, went, _⟩ =>
      ⟨law, ran_listPushFront path went⟩)
  have some_ : vs ≠ [] := by
    rintro rfl
    have some_ : more.tys ≠ [] := by simpa [guard] using some_
    cases tys : more.tys with
    | nil => exact some_ tys
    | cons _ _ => rw [tys] at head; cases head
  have parts := extra.fine _ (List.mem_singleton.mpr rfl)
  refine revise_agrees ready (F := pushTree vs) (f := addHead (.cell (more.whole.read w)))
    compiled ok extra keys (fun n => ?_) (fun path n _ _ => add_run _ path n) rfl
    (fun inner shape v n enc => ?_) (fun i inner d s root placed => ?_) tried
  · have plain {s : Sym} (none_ : ∀ p ∈ s.fields, p.flag = Bool.false)
        (small : s.Small w := by exact trivial) : s.Fine w := plain_fine none_ small
    simp only [pushSyms, List.forall_mem_cons]
    exact ⟨plain (by simp [Sym.fields, lit]), item_fine 2,
      plain (by simp [Sym.fields, lit]) (show (scalar 1).val < 2 ^ 32 by decide),
      first_fine parts, plain (by simp [Sym.fields, lit]),
      push_fine (by simp [itemSym, lit, Part.Fine]), plain (by simp [Sym.fields, lit]),
      plain (by simp [Sym.fields, lit]), plain (by simp [Sym.fields, lit]),
      push_fine (by simp [itemSym, lit, Part.Fine]), plain (by simp [Sym.fields, lit]),
      plain (by simp [Sym.fields, lit]), nofun⟩
  · cases of_decide_eq_true shape
    obtain ⟨entries, rfl, most, node⟩ := list_value enc
    have wide : (scalar entries.length).val = entries.length :=
      scalar_no_wrap _ (Nat.lt_trans most (by decide))
    unfold addHead pushTree
    simp only [list_count node, Option.bind_some, bumpCount, countCell, number_one, wide, most, ite_true, adjusted,
      Bool.false_eq_true, ite_false]
    by_cases fits : entries.length < 2 ^ 64 - 1
    · have next : entries.length + 1 < 2 ^ 64 := by omega
      simp only [fits, next, ite_true, Option.map_some]
      refine ⟨_, rfl, ?_⟩
      simp only [encodeTree, List.length_cons, next, ite_true]
      unfold listNode
      rw [node, head]
      rfl
    · have next : ¬ entries.length + 1 < 2 ^ 64 := by omega
      simp only [fits, next, ite_false, Option.map_none]
  · obtain ⟨_, kind, missing, at_⟩ := placed.tree
    exact writes_tree kind placed.named missing
      (act_listPushFront path fields some_ at_)

theorem listReset_agrees {keys : List PathKey} {p : Piece}
    (compiled : compileEffect steps decls Γ (.listReset name keys) = some p) :
    Agrees ctx hash w steps decls p (.listReset name keys) env state below xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready one rfl tried
  refine store_agrees ready compiled ok ⟨by simp, by simp, by simp⟩ keys (value := .list [])
    (node := .array [.null, .null, .cell (countCell 0)]) (fun _ _ => rfl)
    (List.forall_mem_singleton.mpr (plain_fine (by simp [Sym.fields, lit])))
    (fun inner same => by cases inner <;> first | rfl | cases same)
    (fun i inner d s root placed _ => ?_) tried
  obtain ⟨_, kind, missing, at_⟩ := placed.tree
  exact writes_tree kind placed.named missing (act_listReset path at_)

theorem emptyMap_agrees {keys : List PathKey} {p : Piece}
    (compiled : compileEffect steps decls Γ (.emptyMapPath name keys) = some p) :
    Agrees ctx hash w steps decls p (.emptyMapPath name keys) env state below xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys_, ok⟩ := path_good ready one rfl tried
  refine store_agrees ready compiled ok ⟨by simp, by simp, by simp⟩ keys_
    (value := .map []) (node := .map []) (fun _ _ => rfl) fresh_fine
    (fun inner same => by cases inner <;> first | rfl | cases same)
    (fun i inner d s root placed _ => ?_) tried
  rcases placed.whole with ⟨_, kind, missing, at_⟩ | ⟨_, _, entries, kind, rfl, rfl, at_⟩
  · exact writes_tree kind placed.named missing (act_emptyMapPath path missing at_)
  · have : keys = [] := by
      cases keys with
      | nil => rfl
      | cons head rest => exact absurd path (path_some head rest)
    subst this
    rw [← placed.named] at at_ ⊢
    exact ⟨_, act_emptyMap at_, replace_map kind []⟩

theorem removePath_agrees {keys : List PathKey} {p : Piece}
    (compiled : compileEffect steps decls Γ (.removePath name keys) = some p) :
    Agrees ctx hash w steps decls p (.removePath name keys) env state below xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys_, ok⟩ := path_good ready one rfl tried
  refine remove_agrees ready compiled ok keys_ (fun i inner d s root placed => ?_) tried
  rcases placed.removal with ⟨_, kind, missing, at_⟩ | ⟨_, _, k, entries, kind, rfl, rfl, at_⟩
  · exact writes_tree kind placed.named missing (act_removePath path missing at_)
  · rw [drop_flat]
    rw [← placed.named] at at_ ⊢
    exact ⟨_, act_removeKey path at_, replace_map kind _⟩

/-! ### Record keys and record values -/

private theorem entry_good {effect : Effect} {keys : List PathKey} {values : List LedgerFieldExpr}
    (found : locateEntry steps Γ keys values = some used)
    (has : entryOf effect = some (keys, values)) {p : Piece} {m : Machine}
    (tried : Tried ctx hash w steps p effect env state m) :
    ∃ parents last, Entry ctx env keys values parents last ∧
      encodeKeys used.tys (parents ++ [last]) = some (used.cells.map (·.read w)) ∧
      used.Ok ctx hash w :=
  locateEntry_sound ready.modulus ready.defined ready.bound found
    (tried.imp And.left fun ⟨law, _, _, went, _⟩ => ⟨law, ran_entry has went⟩)

theorem readRecordMap_agrees {dst : String} {keys : List PathKey} {values : List LedgerFieldExpr}
    {ty : Ty} {p : Piece}
    (compiled : compileEffect steps decls Γ (.readRecordMap name dst ty values keys) = some p) :
    Agrees ctx hash w steps decls p (.readRecordMap name dst ty values keys) env state below
      xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨parents, last, path, keys, ok⟩ := entry_good ready found rfl tried
  refine loadScalar_agrees ready compiled ok keys (fun i d s root placed => ?_) tried
  obtain ⟨_, _, _, at_⟩ := placed.tree
  rw [act_readRecordMap path at_, scalarAt]
  cases (evaluator% treeLookup) root (parents ++ [last]) with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    rename_i raw
    dsimp only
    cases raw.as ty with
    | none => rfl
    | some t => simp only [Option.bind_some]; split <;> rfl

theorem memberRecordMap_agrees {dst : String} {keys : List PathKey}
    {values : List LedgerFieldExpr} {p : Piece}
    (compiled : compileEffect steps decls Γ (.memberRecordMap name dst values keys) = some p) :
    Agrees ctx hash w steps decls p (.memberRecordMap name dst values keys) env state below
      xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨parents, last, path, keys, ok⟩ := entry_good ready found rfl tried
  refine loadMember_agrees ready compiled ok keys (fun i inner d s root placed => ?_) tried
  obtain ⟨_, _, _, at_⟩ := placed.tree
  exact act_memberRecordMap path at_

theorem memberRecordSet_agrees {dst : String} {keys : List PathKey}
    {values : List LedgerFieldExpr} {p : Piece}
    (compiled : compileEffect steps decls Γ (.memberRecordSet name dst keys values) = some p) :
    Agrees ctx hash w steps decls p (.memberRecordSet name dst keys values) env state below
      xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨parents, last, path, keys, ok⟩ := entry_good ready found rfl tried
  refine loadMember_agrees ready compiled ok keys (fun i inner d s root placed => ?_) tried
  obtain ⟨_, _, _, at_⟩ := placed.tree
  exact act_memberRecordSet path at_

theorem writeRecordMap_agrees {keys : List PathKey} {values : List LedgerFieldExpr} {ty : Ty}
    {e : Expr ty} {p : Piece}
    (compiled : compileEffect steps decls Γ (.writeRecordMap name values ty e keys) = some p) :
    Agrees ctx hash w steps decls p (.writeRecordMap name values ty e keys) env state below
      xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨more, two, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨parents, last, path, keys, ok⟩ := entry_good ready one rfl tried
  obtain ⟨v, c, value, cells, enc, extra⟩ := value_cell ready two
    (cell_good tried (ran_writeRecordMap path))
  refine storeScalar_agrees ready compiled ok extra cells enc keys
    (fun i d s root placed => ?_) tried
  obtain ⟨_, kind, missing, at_⟩ := placed.tree
  exact writes_tree kind placed.named missing (act_writeRecordMap path value at_)

private theorem storeRecord_agrees {type : Types.CompositeType} {vs : List Value} {more : Joined}
    {p : Piece} {effect : Effect} (compiled : storeRecord decls name used more type = some p)
    (ok : used.Ok ctx hash w) (extra : more.value.Ok ctx hash w)
    (enc : encodeFields more.tys vs = some (more.whole.read w))
    (keys : encodeKeys used.tys ks = some (used.cells.map (·.read w)))
    (acted : ∀ root, state.trees.lookup name = some root →
      result (act ctx env state effect) = written env state name
        ((evaluator% treeSet) root ks (.composite type vs))) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  obtain ⟨pushes, enc⟩ := record_pushes enc
  refine store_agrees ready compiled ok extra keys pushes
    (List.forall_mem_singleton.mpr (push_fine (extra.fine _ (List.mem_singleton.mpr rfl))))
    enc fun i inner d s root placed _ => ?_
  obtain ⟨_, kind, missing, at_⟩ := placed.tree
  exact writes_tree kind placed.named missing (acted root at_)

theorem writeRecordMapComposite_agrees {keys : List PathKey} {values items : List LedgerFieldExpr}
    {type : Types.CompositeType} {p : Piece} (compiled : compileEffect steps decls Γ
      (.writeRecordMapComposite name type values items keys) = some p) :
    Agrees ctx hash w steps decls p (.writeRecordMapComposite name type values items keys) env
      state below xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨more, two, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨parents, last, path, keys, ok⟩ := entry_good ready one rfl tried
  obtain ⟨vs, fields, _, enc, extra⟩ := locateFields_sound (hash := hash) ready.modulus
    ready.defined ready.bound two (tried.imp And.left fun ⟨law, _, _, went, _⟩ =>
      ⟨law, ran_writeRecordMapComposite path went⟩)
  exact storeRecord_agrees ready compiled ok extra enc keys
    (fun _ at_ => act_writeRecordMapComposite path fields at_) tried

theorem writeCompositePath_agrees {keys : List PathKey} {items : List LedgerFieldExpr}
    {type : Types.CompositeType} {p : Piece}
    (compiled : compileEffect steps decls Γ (.writeCompositePath name keys type items) = some p) :
    Agrees ctx hash w steps decls p (.writeCompositePath name keys type items) env state below
      xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨more, two, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨ks, path, keys, ok⟩ := path_good ready one rfl tried
  obtain ⟨vs, fields, _, enc, extra⟩ := locateFields_sound (hash := hash) ready.modulus
    ready.defined ready.bound two (tried.imp And.left fun ⟨law, _, _, went, _⟩ =>
      ⟨law, ran_writeCompositePath path went⟩)
  exact storeRecord_agrees ready compiled ok extra enc keys
    (fun _ at_ => act_writeCompositePath path fields at_) tried

theorem setInsertRecord_agrees {keys : List PathKey} {values : List LedgerFieldExpr} {p : Piece}
    (compiled : compileEffect steps decls Γ (.setInsertRecord name keys values) = some p) :
    Agrees ctx hash w steps decls p (.setInsertRecord name keys values) env state below xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨parents, last, path, keys, ok⟩ := entry_good ready one rfl tried
  refine store_agrees ready compiled ok ⟨by simp, by simp, by simp⟩ keys
    (value := .null) (node := .null) (fun _ _ => rfl) fresh_fine
    (fun inner same => by cases of_decide_eq_true same; rfl)
    (fun i inner d s root placed _ => ?_) tried
  obtain ⟨_, kind, missing, at_⟩ := placed.tree
  exact writes_tree kind placed.named missing (act_setInsertRecord path at_)

theorem removeRecordMap_agrees {keys : List PathKey} {values : List LedgerFieldExpr} {p : Piece}
    (compiled : compileEffect steps decls Γ (.removeRecordMap name values keys) = some p) :
    Agrees ctx hash w steps decls p (.removeRecordMap name values keys) env state below xs := by
  intro tried
  obtain ⟨used, one, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨parents, last, path, keys_, ok⟩ := entry_good ready one rfl tried
  refine remove_agrees ready compiled ok keys_ (fun i inner d s root placed => ?_) tried
  obtain ⟨_, kind, missing, at_⟩ := placed.tree
  exact writes_tree kind placed.named missing (act_removeRecordMap path missing at_)

theorem removeRecordSet_agrees {keys : List PathKey} {values : List LedgerFieldExpr} {p : Piece}
    (compiled : compileEffect steps decls Γ (.removeRecordSet name keys values) = some p) :
    Agrees ctx hash w steps decls p (.removeRecordSet name keys values) env state below xs := by
  have same := act_removeRecordSet (ctx := ctx) (env := env) (state := state) (name := name)
    (keys := keys) (values := values)
  intro tried
  unfold Tried Sourced at tried
  rw [same] at tried
  obtain ⟨new, state', xs', ran⟩ := removeRecordMap_agrees ready compiled tried
  exact ⟨new, state', xs', { ran with source := same.trans ran.source }⟩

theorem emitEvent_agrees {kind : EventKind} {e : Expr (.bytes kind.payloadSize)} {p : Piece}
    (compiled : compileEffect steps decls Γ (.emitEvent kind e) = some p) :
    Agrees ctx hash w steps decls p (.emitEvent kind e) env state below xs := by
  intro tried
  obtain ⟨used, found, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨bs, c, value, cells, enc, ok⟩ := locatePayload_sound (hash := hash) ready.modulus
    ready.defined ready.bound found (cell_good tried (ran_emitEvent))
  simp only [cells] at compiled
  cases compiled
  exact event_agrees ready value cells ok enc tried

/-- An effect that this check compiles runs on both sides or on neither. -/
theorem effect_agrees {effect : Effect} {p : Piece}
    (scene : contextual effect = Bool.true → Surrounds ctx below)
    (compiled : compileEffect steps decls Γ effect = some p) :
    Agrees ctx hash w steps decls p effect env state below xs := by
  cases effect
  case readCell => exact readCell_agrees ready compiled
  case readMap => exact readMap_agrees ready compiled
  case readPath => exact readPath_agrees ready compiled
  case readMember => exact readMember_agrees ready compiled
  case memberPath => exact memberPath_agrees ready compiled
  case mapSize => exact mapSize_agrees ready compiled
  case mapIsEmpty => exact mapIsEmpty_agrees ready compiled
  case counterRead => exact counterRead_agrees ready compiled
  case «counterLessThan» => exact counterLessThan_agrees ready compiled
  case counterBound => exact counterBound_agrees ready compiled
  case «counterAdjust» => exact counterAdjust_agrees ready compiled
  case writeCell => exact writeCell_agrees ready compiled
  case writeMap => exact writeMap_agrees ready compiled
  case insertPath => exact insertPath_agrees ready compiled
  case writePath => exact writePath_agrees ready compiled
  case setInsert => exact setInsert_agrees ready compiled
  case emptyMapPath => exact emptyMap_agrees ready compiled
  case counterReset => exact counterReset_agrees ready compiled
  case blockTimeCompare => exact blockTime_agrees ready (scene rfl) compiled
  case readContractAddress =>
    exact loadAddress_agrees ready (scene rfl) compiled (act_readContractAddress)
  case listLength => exact listLength_agrees ready compiled
  case listPushFront => exact listPushFront_agrees ready compiled
  case listPopFront => exact listPopFront_agrees ready compiled
  case listReset => exact listReset_agrees ready compiled
  case removePath => exact removePath_agrees ready compiled
  case readRecordMap => exact readRecordMap_agrees ready compiled
  case memberRecordMap => exact memberRecordMap_agrees ready compiled
  case memberRecordSet => exact memberRecordSet_agrees ready compiled
  case writeRecordMap => exact writeRecordMap_agrees ready compiled
  case writeRecordMapComposite => exact writeRecordMapComposite_agrees ready compiled
  case writeCompositePath => exact writeCompositePath_agrees ready compiled
  case setInsertRecord => exact setInsertRecord_agrees ready compiled
  case removeRecordMap => exact removeRecordMap_agrees ready compiled
  case removeRecordSet => exact removeRecordSet_agrees ready compiled
  case «emitEvent» => exact emitEvent_agrees ready compiled
  case «require» => exact require_agrees ready compiled
  all_goals cases compiled

end

end Noctium.EffectCall
