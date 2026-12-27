import proofs.ConfidentialTokenNativeAccess

/-! Each ledger write runs in the source exactly when its instructions run in the machine,
and both leave the same encoded ledger. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution (Concrete evaluate instantiate key)
open ConfidentialTokenMintImpactPlan (Term Operation RecordKind)
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenBurnFrom.NativeEscrow (start)
open ConfidentialTokenMintSupply (uint128Max)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step} {Γ : Symbols}
  {env host : EvalEnv} {state : LedgerState} {xs : Ledger} {reads : List Cell}

/-- One write. Both sides replace the same slot, or both fail. -/
theorem write_ran {effect : Effect} {items : List Item} {name : String} {i depth : Nat}
    {content : Content} {after : Option LedgerValue} {next : Option Node}
    (at_ : treeSlot name = some (i, depth, content))
    (ready : Ready ctx w steps host Γ [] env state xs)
    (run : match after with
      | some root => act ctx env state effect =
        .ok (env, { state with trees := updateAssoc name root state.trees })
      | none => ∃ e, act ctx env state effect = .error e)
    (native : runItems ctx host items (start xs reads) =
      next.map fun node => start (xs.set i node) reads)
    (agrees : Agree? (nested depth content.encode) after next)
    (quiet : cells effect [] = [])
    (tried : Tried ctx hash w steps host { items } effect env state xs reads) :
    Ran ctx hash w host { items } effect env state xs reads := by
  cases after <;> cases next <;> try contradiction
  · rcases tried with ⟨_, m, ran⟩ | ⟨_, _, _, ran, _⟩
    · exact absurd (native.symm.trans ran) (by simp)
    · obtain ⟨e, run⟩ := run
      rw [run] at ran; cases ran
  · refine ⟨[], _, _, .inl run, encode_update ready.encoded at_ agrees, trivial, by simp, by simp,
      ?_⟩
    rw [native]
    simp [quiet]

/-- The emitted write replaces the value at the end of the path. -/
private theorem write_items {name : String} {path : List PathKey} {names : List String}
    {i depth : Nat} {content : Content} {ks : List (List Nat)} {root : LedgerValue}
    {node value : Node} {make : List Operation} {cs : List Concrete} {items : List Item}
    (here : At ctx env host state xs name path names i depth content ks root node)
    (written : writeOps i names make = some items)
    (made : make.mapM (instantiate ctx host) = some cs)
    (pushes : ∀ stack, performs (cs.map op) ⟨stack, reads⟩ =
      some ⟨⟨Bool.true, value⟩ :: stack, reads⟩) :
    ks ≠ [] ∧ runItems ctx host items (start xs reads) =
      (setPath node ks value).map fun next => start (xs.set i next) reads := by
  obtain ⟨last, ending, written⟩ := Option.bind_eq_some_iff.mp written
  cases written
  obtain ⟨parents, k, rfl, size, front, final⟩ := last_key ending here.plan
  refine ⟨by simp, ?_⟩
  have items := unguarded_run (ctx := ctx) (host := host)
    (ops := .indexPath i Bool.true (names.dropLast.map .ref) ::
      .push Bool.false .bytes32 (.ref last) :: make ++ [.insert (names.dropLast.length + 2)])
    (cs := .indexPath i Bool.true parents :: .pushBytes Bool.false k ::
      cs ++ [.scalar (.insert (parents.length + 2))])
    (by
      simp only [List.cons_append, List.mapM_cons, List.mapM_append, List.mapM_nil, instantiate,
        front, final, made, size, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        ConfidentialTokenMintImpactExecution.aligned]) (start xs reads)
  rw [items]
  simp only [List.map_cons, List.map_append, List.map_nil, List.cons_append]
  have ran := write_run (xs := xs) (reads := reads) here.small parents k value (cs.map op) pushes
  rw [List.cons_append, List.cons_append] at ran
  rw [ran, update, here.slot, Option.bind_some]
  simp [Option.map_map, Function.comp_def]

theorem empty_ran {name : String} {path : List PathKey} {p : Piece}
    (compiled : effectPiece steps Γ (.emptyMapPath name path) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p (.emptyMapPath name path) env state xs reads) :
    Ran ctx hash w host p (.emptyMapPath name path) env state xs reads := by
  obtain ⟨⟨i, depth, content⟩, at_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨names, named, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨items, written, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨ks, root, node, here⟩ := path_at ready at_ named
  have short : names.length < depth := by simpa [guard] using checked
  obtain ⟨more, rfl⟩ : ∃ more, depth = ks.length + (more + 1) :=
    ⟨depth - ks.length - 1, by have := here.length; omega⟩
  have child := here.encoded
  rw [nested_nested] at child
  obtain ⟨full, native⟩ := write_items (reads := reads) (value := .map [])
    (cs := [.scalar (.push (NativeState.field (scalar 2)) Bool.false), .newMap]) here written
    (by
      simp only [List.mapM_cons, List.mapM_nil, instantiate, evaluate,
        ImpactScalarPrimitives.nativeLiteral, ready.modulus]
      rfl) (fun _ => rfl)
  have agrees := set_agrees child here.bytes (value := .map []) rfl
  rw [← nested_nested] at agrees
  refine write_ran at_ ready ?_ native agrees rfl tried
  have run : act ctx env state (.emptyMapPath name path) = (do
      let some updated := (mint_semantics_helper% treeSet) root (keys ks) (.map [])
        | throw s!"nested map or set parent is missing or not a map '{name}'"
      pure (env, { state with trees := updateAssoc name updated state.trees })) := by
    unfold act
    mint_unfold_semantics runGuardedActiveEffect
    simp only [here.source, Bind.bind, Except.bind]
    mint_unfold_semantics resetMapAt
    have some_ : (keys ks).isEmpty = Bool.false := by simpa using full
    simp only [some_, Bool.false_and, Bool.false_eq_true, ite_false, here.stored]
    cases (mint_semantics_helper% treeSet) root (keys ks) (.map []) <;> rfl
  cases one : (mint_semantics_helper% treeSet) root (keys ks) (.map []) <;> rw [one] at run
  · exact ⟨_, run⟩
  · exact run

theorem reset_ran {name : String} {path : List PathKey} {p : Piece}
    (compiled : effectPiece steps Γ (.counterReset name path) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p (.counterReset name path) env state xs reads) :
    Ran ctx hash w host p (.counterReset name path) env state xs reads := by
  obtain ⟨⟨i, depth, content⟩, at_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases content <;> try contradiction
  obtain ⟨names, named, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨items, written, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨ks, root, node, here⟩ := path_at ready at_ named
  have deep : names.length = depth := by simpa [guard] using checked
  have child := here.encoded
  rw [← deep, ← here.length] at child
  obtain ⟨_, native⟩ := write_items (reads := reads) (value := .cell (.u64 0))
    (cs := [.pushU64 Bool.true 0]) here written
    (by
      simp only [List.mapM_cons, List.mapM_nil, instantiate, evaluate,
        ImpactScalarPrimitives.uintLiteral, ready.modulus]
      rfl) (fun _ => rfl)
  have agrees := set_agrees child here.bytes (number_encode (Nat.zero_le _))
  rw [here.length, deep] at agrees
  refine write_ran at_ ready ?_ native agrees rfl tried
  have run : act ctx env state (.counterReset name path) = (do
      let some updated := (mint_semantics_helper% treeSet) root (keys ks)
          (.scalar (.uint (2 ^ 64 - 1) 0))
        | throw s!"nested Counter parent is missing or not a map '{name}'"
      pure (env, { state with trees := updateAssoc name updated state.trees })) := by
    unfold act
    mint_unfold_semantics runGuardedActiveEffect
    simp only [here.source, here.stored, Bind.bind, Except.bind]
    cases (mint_semantics_helper% treeSet) root (keys ks) (.scalar (.uint (2 ^ 64 - 1) 0)) <;>
      rfl
  cases one : (mint_semantics_helper% treeSet) root (keys ks)
      (.scalar (.uint (2 ^ 64 - 1) 0)) <;> rw [one] at run
  · exact ⟨_, run⟩
  · exact run

/-- Located record fields have the same values in the source and on the host. -/
private theorem fields_sound (modulus : ctx.modulus = Field.modulus)
    (bound : Bound ctx w Γ env) (hosts : Hosts host w Γ) {values : List LedgerFieldExpr}
    {terms : List Term} (found : values.mapM (fieldTerm Γ) = some terms) :
    ∃ ns : List Nat, ns.length = terms.length ∧ (∀ n ∈ ns, n < Field.modulus) ∧
      values.mapM ((mint_semantics_helper% evalLedgerField) ctx env) =
        .ok (ns.map Value.native) ∧
      terms.mapM (fun term => do
        let .native n ← evaluate ctx host term | none
        return scalar n) = some (ns.map scalar) := by
  induction values generalizing terms with
  | nil => cases found; exact ⟨[], rfl, by simp, rfl, rfl⟩
  | cons head values ih =>
    rw [List.mapM_cons] at found
    obtain ⟨term, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest, two, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    obtain ⟨ns, len, small, source, plan⟩ := ih two
    unfold fieldTerm at one
    split at one <;> try contradiction
    · rename_i n
      rw [Option.ite_none_right_eq_some] at one
      obtain ⟨fits, one⟩ := one
      cases one
      refine ⟨n :: ns, by simp [len], List.forall_mem_cons.mpr ⟨fits, small⟩, ?_, ?_⟩
      · rw [List.mapM_cons, source]
        mint_unfold_semantics evalLedgerField
        simp [Expr.eval, canonical_eq, modulus, fits, Bind.bind, Except.bind, pure, Except.pure,
          Value.pack]
      · rw [List.mapM_cons, plan]
        simp [evaluate, ImpactScalarPrimitives.nativeLiteral, modulus, fits]
    rename_i e _
    obtain ⟨n, ref_, one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨⟨ty, rep⟩, look, one⟩ := Option.bind_eq_some_iff.mp one
    split at one <;> cases one
    rename_i same _ _
    cases same
    obtain ⟨n, at_, is, value⟩ := ref_host modulus bound hosts look rfl
    have fine := is.canonical modulus
    have fits : n < Field.modulus := by simpa [canonical_eq, modulus] using fine
    refine ⟨n :: ns, by simp [len], List.forall_mem_cons.mpr ⟨fits, small⟩, ?_, ?_⟩
    · have ok := (refOf_eval (ctx := ctx) (env := env) ref_).trans (ref_eval modulus at_ is)
      rw [List.mapM_cons, source]
      mint_unfold_semantics evalLedgerField
      dsimp only
      rw [ok]
      simp only [Bind.bind, Except.bind, fine]
      rfl
    · rw [List.mapM_cons, value.1, plan]
      rfl

theorem write_composite_ran {name : String} {path : List PathKey} {ty : Types.CompositeType}
    {values : List LedgerFieldExpr} {p : Piece}
    (compiled : effectPiece steps Γ (.writeCompositePath name path ty values) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p (.writeCompositePath name path ty values) env state
      xs reads) :
    Ran ctx hash w host p (.writeCompositePath name path ty values) env state xs reads := by
  obtain ⟨⟨i, depth, content⟩, at_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases content <;> try contradiction
  rename_i kind
  obtain ⟨names, named, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨fields, given, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨items, written, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨ks, root, node, here⟩ := path_at ready at_ named
  obtain ⟨deep, rfl, length⟩ : names.length = depth ∧ ty = shape kind ∧
      fields.length = kind.fields.length := by simpa [guard] using checked
  have child := here.encoded
  rw [← deep, ← here.length] at child
  obtain ⟨ns, size, small, source, plan⟩ :=
    fields_sound ready.modulus ready.bound ready.hosts given
  have pushed : ConfidentialTokenMintImpactExecution.fields ctx host kind
      fields = some (ns.map scalar) := by
    simp only [ConfidentialTokenMintImpactExecution.fields, length,
      beq_self_eq_true, guard, ite_true]
    exact plan
  obtain ⟨_, native⟩ := write_items (reads := reads)
    (value := .cell (.record kind (ns.map scalar)))
    (cs := [.pushFields Bool.true kind (ns.map scalar)]) here written
    (by
      simp only [List.mapM_cons, List.mapM_nil, instantiate, pushed]
      rfl) (fun _ => rfl)
  have agrees := set_agrees child here.bytes (record_encode (size.trans length) small)
  rw [here.length, deep] at agrees
  refine write_ran at_ ready ?_ native agrees rfl tried
  have run : act ctx env state (.writeCompositePath name path (shape kind) values) = (do
      let some updated := (mint_semantics_helper% treeSet) root (keys ks)
          (.composite (shape kind) (ns.map Value.native))
        | throw s!"nested map parent is missing or not a map '{name}'"
      pure (env, { state with trees := updateAssoc name updated state.trees })) := by
    unfold act
    mint_unfold_semantics runGuardedActiveEffect
    simp only [here.source, here.stored, source, Bind.bind, Except.bind]
    cases (mint_semantics_helper% treeSet) root (keys ks)
      (.composite (shape kind) (ns.map Value.native)) <;> rfl
  change match (mint_semantics_helper% treeSet) root (keys ks)
    (.composite (shape kind) (ns.map Value.native)) with
    | some _ => _
    | none => _
  cases one : (mint_semantics_helper% treeSet) root (keys ks)
      (.composite (shape kind) (ns.map Value.native)) <;> rw [one] at run
  · exact ⟨_, run⟩
  · exact run

theorem remove_ran {name : String} {path : List PathKey} {p : Piece}
    (compiled : effectPiece steps Γ (.removePath name path) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p (.removePath name path) env state xs reads) :
    Ran ctx hash w host p (.removePath name path) env state xs reads := by
  obtain ⟨⟨i, depth, content⟩, at_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨names, named, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨ks, root, node, here⟩ := path_at ready at_ named
  obtain ⟨short, long⟩ : names.length ≤ depth ∧ 2 ≤ names.length := by
    simpa [guard] using checked
  obtain ⟨more, rfl⟩ : ∃ more, depth = ks.length + more :=
    ⟨depth - ks.length, by have := here.length; omega⟩
  have child := here.encoded
  rw [nested_nested] at child
  have native : runItems ctx host [⟨none, .drop i (names.map .ref)⟩] (start xs reads) =
      (dropPath node ks).map fun next => start (xs.set i next) reads := by
    have size := here.length
    obtain ⟨parents, k, rfl⟩ : ∃ parents k, ks = parents ++ [k] :=
      ⟨_, _, (List.dropLast_concat_getLast (by intro none_; subst none_; simp at size; omega)).symm⟩
    simp only [runItems, List.foldlM_cons, List.foldlM_nil, runItem, runOp, here.plan,
      Option.bind_eq_bind, Option.bind_some, remove_run here.small, update, here.slot,
      Option.map_map, Function.comp_def]
    cases dropPath node (parents ++ [k]) <;> rfl
  refine write_ran at_ ready ?_ native ?_ rfl tried
    (after := (mint_semantics_helper% treeRemove) root (keys ks))
  · have run : act ctx env state (.removePath name path) = (do
        let some updated := (mint_semantics_helper% treeRemove) root (keys ks)
          | throw s!"nested map or set parent is missing or not a map '{name}'"
        pure (env, { state with trees := updateAssoc name updated state.trees })) := by
      unfold act
      mint_unfold_semantics runGuardedActiveEffect
      simp only [here.source, Bind.bind, Except.bind]
      mint_unfold_semantics removeMapAt
      have size := here.length
      match ks, size with
      | [], size | [_], size => simp at size; omega
      | a :: b :: rest, _ =>
        simp only [List.map_cons, here.stored]
        cases (mint_semantics_helper% treeRemove) root
          (Value.bytes 32 a :: Value.bytes 32 b :: rest.map (Value.bytes 32)) <;> rfl
    cases one : (mint_semantics_helper% treeRemove) root (keys ks) <;> rw [one] at run
    · exact ⟨_, run⟩
    · exact run
  · rw [nested_nested]
    exact drop_agrees child here.bytes

theorem adjust_ran {name : String} {path : List PathKey} {amount : Nat} {p : Piece}
    (compiled : effectPiece steps Γ
      (.counterAdjust name path Bool.false (.uint (2 ^ 32 - 1) amount)) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p
      (.counterAdjust name path Bool.false (.uint (2 ^ 32 - 1) amount)) env state xs reads) :
    Ran ctx hash w host p (.counterAdjust name path Bool.false (.uint (2 ^ 32 - 1) amount)) env
      state xs reads := by
  obtain ⟨⟨i, depth, content⟩, at_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases content <;> try contradiction
  obtain ⟨names, named, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨ks, root, node, here⟩ := path_at ready at_ named
  obtain ⟨deep, small⟩ : names.length = depth ∧ amount < 2 ^ 32 := by
    simpa [guard] using checked
  have child := here.encoded
  rw [← deep, ← here.length] at child
  have agrees := get_agrees child
  have items := unguarded_run (ctx := ctx) (host := host)
    (ops := [.indexPath i Bool.true (names.map .ref), .addImmediate amount,
      .insert (names.length + 1)])
    (cs := [.indexPath i Bool.true ks, .addImmediate amount, .scalar (.insert (ks.length + 1))])
    (by simp only [List.mapM_cons, List.mapM_nil, instantiate, here.plan, here.length,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]) (start xs reads)
  simp only [List.map_cons, List.map_nil] at items
  rw [add_run here.small, here.slot, Option.bind_some] at items
  have run : act ctx env state (.counterAdjust name path Bool.false (.uint (2 ^ 32 - 1) amount)) =
      (do
      let current ← (mint_semantics_helper% counterValueAt) ctx root (keys ks)
      let value ← (mint_semantics_helper% adjustCounter) current amount Bool.false
      let some updated := (mint_semantics_helper% treeSet) root (keys ks)
          (.scalar (.uint (2 ^ 64 - 1) value))
        | throw s!"nested Counter parent is missing or not a map '{name}'"
      pure (env, { state with trees := updateAssoc name updated state.trees })) := by
    have value : (Expr.uint (2 ^ 32 - 1) amount).eval ctx env = .ok amount := by
      rw [Expr.eval]
      have wide : 2 ^ 32 - 1 ≤ ScalarPolicy.maxUint := by decide
      have fits : amount ≤ 2 ^ 32 - 1 := by omega
      have bound : amount < ctx.modulus := by
        rw [ready.modulus]
        exact Nat.lt_trans small (by decide)
      exact ite_eq_left (by simp [canonical_eq, wide, fits, bound])
    unfold act
    mint_unfold_semantics runGuardedActiveEffect
    simp only [here.source, here.stored, value, Bind.bind, Except.bind]
    cases (mint_semantics_helper% counterValueAt) ctx root (keys ks) <;> rfl
  rw [counter_value ready.modulus] at run
  cases one : (mint_semantics_helper% treeLookup) root (keys ks) <;>
    cases two : getPath node ks <;> rw [one, two] at agrees <;> try contradiction
  · rw [one] at run
    rw [two] at items
    exact write_ran (after := none) (next := none) at_ ready ⟨_, run⟩ items trivial rfl tried
  rename_i a b
  obtain ⟨n, rfl, rfl, fits⟩ := number_encoded agrees
  rw [one] at run
  rw [two] at items
  simp only [fits, ite_true] at run
  by_cases room : n + amount < 2 ^ 64
  · have added : (mint_semantics_helper% adjustCounter) n amount Bool.false = .ok (n + amount) := by
      mint_unfold_semantics adjustCounter
      have : ¬n > 2 ^ 64 - 1 - amount := by omega
      simp only [this, ite_false, Bool.false_eq_true]
      rfl
    have agrees := set_agrees child here.bytes (number_encode (n := n + amount) (by omega))
    rw [here.length, deep] at agrees
    simp only [small, room, and_self, ite_true, update, here.slot, Option.bind_some,
      Option.map_map, Function.comp_def] at items
    refine write_ran at_ ready ?_ items agrees rfl tried
    simp only [added, Bind.bind, Except.bind] at run
    cases one : (mint_semantics_helper% treeSet) root (keys ks)
        (.scalar (.uint (2 ^ 64 - 1) (n + amount))) <;> rw [one] at run
    · exact ⟨_, run⟩
    · exact run
  · have full : ∃ e, (mint_semantics_helper% adjustCounter) n amount Bool.false = .error e := by
      mint_unfold_semantics adjustCounter
      have : n > 2 ^ 64 - 1 - amount := by omega
      simp only [this, ite_true, Bool.false_eq_true, ite_false]
      exact ⟨_, rfl⟩
    obtain ⟨e, full⟩ := full
    simp only [full, Bind.bind, Except.bind] at run
    simp only [room, and_false, ite_false] at items
    exact write_ran (after := none) (next := none) at_ ready ⟨_, run⟩ items trivial rfl tried

theorem list_reset_ran {name : String} {path : List PathKey} {p : Piece}
    (compiled : effectPiece steps Γ (.listReset name path) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p (.listReset name path) env state xs reads) :
    Ran ctx hash w host p (.listReset name path) env state xs reads := by
  obtain ⟨⟨i, depth, content⟩, at_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases content <;> try contradiction
  obtain ⟨names, named, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨ks, root, node, here⟩ := path_at ready at_ named
  obtain ⟨deep, one_⟩ : names.length = depth ∧ depth = 1 := by simpa [guard] using checked
  obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp (here.length.trans (deep.trans one_))
  have child := here.encoded
  rw [← deep, ← here.length] at child
  have agrees := set_agrees child here.bytes (value := .list []) (next := emptyList) rfl
  rw [here.length, deep] at agrees
  have items := unguarded_run (ctx := ctx) (host := host)
    (ops := [.listReset i (names.map .ref)]) (cs := [.listReset i [k]])
    (by simp only [List.mapM_cons, List.mapM_nil, instantiate, here.plan, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]) (start xs reads)
  simp only [List.map_cons, List.map_nil, performs, List.foldlM_cons, List.foldlM_nil, bind_pure,
    list_reset_run here.small, update, here.slot, Option.bind_some, Option.map_map,
    Function.comp_def] at items
  refine write_ran at_ ready ?_ items agrees rfl tried
  have run : act ctx env state (.listReset name path) = (do
      let some updated := (mint_semantics_helper% treeSet) root (keys [k]) (.list [])
        | throw s!"nested List parent is missing or not a map '{name}'"
      pure (env, { state with trees := updateAssoc name updated state.trees })) := by
    unfold act
    mint_unfold_semantics runGuardedActiveEffect
    simp only [here.source, here.stored, Bind.bind, Except.bind]
    cases (mint_semantics_helper% treeSet) root (keys [k]) (.list []) <;> rfl
  cases one : (mint_semantics_helper% treeSet) root (keys [k]) (.list []) <;> rw [one] at run
  · exact ⟨_, run⟩
  · exact run

theorem list_push_ran {name : String} {path : List PathKey} {ty : Types.CompositeType}
    {values : List LedgerFieldExpr} {p : Piece}
    (compiled : effectPiece steps Γ (.listPushFront name path ty values) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p (.listPushFront name path ty values) env state
      xs reads) :
    Ran ctx hash w host p (.listPushFront name path ty values) env state xs reads := by
  obtain ⟨⟨i, depth, content⟩, at_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases content <;> try contradiction
  obtain ⟨names, named, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨fields, given, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨ks, root, node, here⟩ := path_at ready at_ named
  obtain ⟨deep, one_, _, length⟩ : names.length = depth ∧ depth = 1 ∧ ty = shape .memo ∧
      fields.length = RecordKind.memo.fields.length := by simpa [guard] using checked
  obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp (here.length.trans (deep.trans one_))
  have child := here.encoded
  rw [← deep, ← here.length] at child
  have agrees := get_agrees child
  obtain ⟨ns, size, small, source, plan⟩ :=
    fields_sound ready.modulus ready.bound ready.hosts given
  have pushed : ConfidentialTokenMintImpactExecution.fields ctx host .memo
      fields = some (ns.map scalar) := by
    simp only [ConfidentialTokenMintImpactExecution.fields, length,
      beq_self_eq_true, guard, ite_true]
    exact plan
  have items := unguarded_run (ctx := ctx) (host := host)
    (ops := [.listPushFront i (names.map .ref) .memo fields])
    (cs := [.listPushFront i [k] .memo (ns.map scalar)])
    (by simp only [List.mapM_cons, List.mapM_nil, instantiate, here.plan, pushed,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]) (start xs reads)
  simp only [List.map_cons, List.map_nil, performs, List.foldlM_cons, List.foldlM_nil, bind_pure,
    list_push_run here.small, update, here.slot, Option.bind_some, Option.map_map,
    Function.comp_def] at items
  have run : act ctx env state (.listPushFront name path ty values) = (do
      let some (.list memos) := (mint_semantics_helper% treeLookup) root (keys [k])
        | throw "missing or non-list state value"
      if memos.length ≥ 2 ^ 64 - 1 then throw "List length overflow"
      let some updated := (mint_semantics_helper% treeSet) root (keys [k])
          (.list (ns.map Value.native :: memos))
        | throw s!"nested List parent is missing or not a map '{name}'"
      pure (env, { state with trees := updateAssoc name updated state.trees })) := by
    have some_ : (ns.map Value.native).isEmpty = Bool.false := by
      rw [List.isEmpty_eq_false_iff]
      rintro none_
      have := size.trans length
      rw [List.map_eq_nil_iff.mp none_] at this
      cases this
    unfold act
    mint_unfold_semantics runGuardedActiveEffect
    simp only [here.source, here.stored, source, some_, Bind.bind, Except.bind]
    mint_unfold_semantics listPayloadAt
    cases (mint_semantics_helper% treeLookup) root (keys [k]) with
    | none => rfl
    | some leaf => cases leaf <;> rfl
  cases one : (mint_semantics_helper% treeLookup) root (keys [k]) <;>
    cases two : getPath node [k] <;> rw [one, two] at agrees <;> try contradiction
  · rw [one] at run
    rw [two] at items
    exact write_ran (after := none) (next := none) at_ ready ⟨_, run⟩ items trivial rfl tried
  rename_i a b
  obtain ⟨memos, rfl, encoded⟩ := memos_encoded agrees
  rw [one] at run
  rw [two] at items
  have pushed := memos_push encoded (size.trans length) small
  simp only [Option.bind_some] at items
  cases extended : consNode (ns.map scalar) b with
  | none =>
    rw [extended] at pushed items
    have full : memos.length ≥ 2 ^ 64 - 1 := by have := pushed; omega
    simp only [full, ite_true, Bind.bind, Except.bind] at run
    exact write_ran (after := none) (next := none) at_ ready ⟨_, run⟩ items trivial rfl tried
  | some next =>
    rw [extended] at pushed items
    have room : ¬memos.length ≥ 2 ^ 64 - 1 := by have := pushed.1; omega
    simp only [room, ite_false, Bind.bind, Except.bind] at run
    have agrees := set_agrees child here.bytes pushed.2
    rw [here.length, deep] at agrees
    refine write_ran at_ ready ?_ items agrees rfl tried
    cases one : (mint_semantics_helper% treeSet) root (keys [k])
        (.list (ns.map Value.native :: memos)) <;> rw [one] at run
    · exact ⟨_, run⟩
    · exact run

/-- Names in scope have equal values on the host and in the source. -/
theorem scope_same {names : List String} (found : scope Γ = some names)
    (bound : Bound ctx w Γ env) (hosts : Hosts host w Γ) :
    ∀ n ∈ names, host.lookup n = env.lookup n := by
  unfold scope at found
  split at found <;> cases found
  rename_i all
  intro n mem
  obtain ⟨⟨name, ty, rep⟩, inside, rfl⟩ := List.mem_map.mp mem
  cases look : Γ.lookup name with
  | none => exact absurd (List.lookup_eq_none_iff.mp look _ inside) (by simp)
  | some found =>
    obtain ⟨ty, rep⟩ := found
    obtain ⟨v, at_, is⟩ := bound _ _ _ look
    obtain ⟨_, _, split⟩ := List.lookup_eq_some_iff.mp look
    have kind := List.all_eq_true.mp all (name, ty, rep) (by rw [split.1]; simp)
    rw [at_, hosts _ _ _ look, value_of_is kind is]

/-- The supply write. The located rows fix the written value on both sides. -/
theorem supply_ran {maximum : Nat} {value : Expr (.uint maximum)} {p : Piece}
    (compiled : effectPiece steps Γ (.writeCell "totalSupply" (.uint maximum) value) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p (.writeCell "totalSupply" (.uint maximum) value) env
      state xs reads) :
    Ran ctx hash w host p (.writeCell "totalSupply" (.uint maximum) value) env state xs
      reads := by
  obtain ⟨_, same, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain rfl : maximum = uint128Max := by simpa [guard] using same
  obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨names, inScope, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨t, term, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨old, _, stored, slot⟩ := amount_at ready.encoded
  have run : act ctx env state (.writeCell "totalSupply" (.uint uint128Max) value) =
      (value.eval ctx env).map fun n => (env, { state with
        cells := updateAssoc "totalSupply" (.uint uint128Max n) state.cells }) := by
    unfold act
    mint_unfold_semantics runGuardedActiveEffect
    simp only [stored, Bind.bind, Except.bind, Bool.false_eq_true,
      ite_false, Value.as, beq_self_eq_true, ite_true, Option.isNone_some]
    cases value.eval ctx env <;> rfl
  have good : Good ctx hash w steps (value.eval ctx env) := by
    refine tried.imp And.left fun ⟨law, _, _, ran, _⟩ => ⟨law, ?_⟩
    rw [run] at ran
    cases got : value.eval ctx env with
    | error _ => rw [got] at ran; cases ran
    | ok v => exact ⟨v, rfl⟩
  obtain ⟨n, got, is, fine⟩ :=
    locate_sound ready.modulus ready.defined located ready.bound good
  obtain ⟨at_, valid⟩ := term_sound ready.modulus _ _ term
    (scope_same inScope ready.bound ready.hosts) got
  have bounds : ImpactScalarPrimitives.canonical ctx.modulus (.uint uint128Max n) = Bool.true :=
    valid
  simp only [ImpactScalarPrimitives.canonical, Bool.and_eq_true, decide_eq_true_eq] at bounds
  have cast_ := cast_yields ready.modulus at_ valid
  have six : evaluate ctx host (.field 6) = some (.native 6) := by
    rw [evaluate, ImpactScalarPrimitives.nativeLiteral, ready.modulus]
    rfl
  have held : (NativeState.sized 16 (scalar n)).Fits :=
    ConfidentialTokenMintImpactExecution.supply_fits n bounds.1.2
  have slotFits : (NativeState.sized 1 (scalar 6)).Fits := by decide
  have items := unguarded_run (ctx := ctx) (host := host)
    (ops := [.push Bool.false (.bytes 1) (.field 6), .push Bool.true (.bytes 16) (.cast .native t),
      .insert 1])
    (cs := [.scalar (.push (NativeState.slotKey 6) Bool.false),
      .scalar (.push (NativeState.sized 16 (scalar n)) Bool.true), .scalar (.insert 1)])
    (by simp only [List.mapM_cons, List.mapM_nil, instantiate, cast_, six, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def, ConfidentialTokenMintImpactExecution.aligned, held,
          slotFits, NativeState.slotKey, ite_true])
    (start xs reads)
  have inside : 6 < xs.length := (List.getElem?_eq_some_iff.mp slot).1
  refine ⟨[], _, _, .inl (by rw [run, got]; rfl), encode_amount ready.encoded bounds.1.2, trivial,
    fine.rows, fine.bits, ?_⟩
  rw [items]
  exact (cell_run (by decide) inside _).trans (by simp [cells, uint128Cell])

/-- Each compiled effect runs on both sides once it runs on one. -/
theorem effect_ran {effect : Effect} {p : Piece} (compiled : effectPiece steps Γ effect = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p effect env state xs reads) :
    Ran ctx hash w host p effect env state xs reads := by
  unfold effectPiece at compiled
  split at compiled
  · exact cell_ran compiled ready tried
  · exact member_ran compiled ready tried
  · exact composite_ran compiled ready tried
  · exact counter_ran compiled ready tried
  · exact empty_ran compiled ready tried
  · exact reset_ran compiled ready tried
  · exact write_composite_ran compiled ready tried
  · exact adjust_ran compiled ready tried
  · exact remove_ran compiled ready tried
  · exact list_reset_ran compiled ready tried
  · exact list_push_ran compiled ready tried
  · exact amount_ran compiled ready tried
  · exact supply_ran compiled ready tried
  · contradiction

end OpenZeppelinPort.ConfidentialTokenNative
