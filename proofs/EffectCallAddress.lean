import proofs.EffectCallEffects

/-! The state that an effect addresses, on both sides. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step}
  {decls : List StateDecl} {Γ : Symbols} {env : EvalEnv} {state : LedgerState}
  {below : List (_root_.Bool × Node)} {xs : List Node} {name : String} {r : Reach}
  {used : Cells} {ks : List Value} {i : Nat} {inner : Shape} {d : StateDecl} {s : Shape}
  {root : LedgerValue}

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

end Noctium.EffectCall
