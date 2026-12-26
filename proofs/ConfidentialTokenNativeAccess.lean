import proofs.ConfidentialTokenNativeCheck

/-! Each ledger effect runs in the source exactly when its instructions run in the
machine, provided the wires carry the values that the effect reads. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution (Concrete evaluate instantiate key)
open ConfidentialTokenMintImpactPlan (Term Operation RecordKind)
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint ValidDigest littleEndian)
open ConfidentialTokenBurnFrom.NativeEscrow (start)
open ConfidentialTokenMintSupply (uint128Max)
open ConfidentialTokenBurnFrom.SourceEncoding (Encoder)

/-- One active effect of the source interpreter. -/
abbrev act (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (effect : Effect) :
    Except String (EvalEnv × LedgerState) :=
  (mint_semantics_helper% runGuardedActiveEffect) ctx env state effect

/-- The scalar that the transcript carries for a value read from the ledger. -/
def wireOf : Value → Scalar
  | .native n | .uint _ n => scalar n
  | .bool b => bit b
  | _ => zero

def Wired (w : Witness) (name : String) (value : Value) : Prop :=
  w.native ("%input_" ++ name) = wireOf value

/-- The machine observations of an effect that read these values. -/
def cells : Effect → List Value → List Cell
  | .readCell .., [.bool b] => [bitCell b]
  | .memberPath .., [.bool b] => [bitCell b]
  | .readCell .., [.uint _ n] => [uint128Cell n]
  | .counterRead .., [.uint _ n] => [.u64 n]
  | .readCompositePath _ _ _ ty _, values => match kindOf ty with
    | some kind => [.record kind (values.map wireOf)]
    | none => []
  | _, _ => []

/-- Each new binding has the value that its wires carry. -/
def New (ctx : EvalContext) (w : Witness) : Symbols → EvalEnv → Prop
  | [], [] => True
  | bind :: binds, item :: items => (bind.1 = item.1 ∧ Wired w bind.1 item.2 ∧
      ∃ v, item.2 = Value.pack bind.2.1 v ∧ bind.2.2.Is ctx w bind.2.1 v) ∧ New ctx w binds items
  | _, _ => False

/-- The host reads every located name from its wires. -/
def Hosts (host : EvalEnv) (w : Witness) (Γ : Symbols) : Prop :=
  ∀ name ty rep, Γ.lookup name = some (ty, rep) → host.lookup name = some (rep.value w ty)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step} {Γ : Symbols}
  {env host : EvalEnv} {state : LedgerState} {xs : Ledger} {reads : List Cell}

theorem value_of_is {ty : Ty} {rep : Rep} {v : ty.Denote} (kind : hosted ty = Bool.true)
    (is : rep.Is ctx w ty v) : rep.value w ty = Value.pack ty v := by
  cases rep <;> cases ty <;> simp only [Rep.Is] at is <;> try contradiction
  case field.native => rw [Rep.value, is]; rfl
  case field.bool => rw [Rep.value, is]; cases v <;> rfl
  case field.uint => rw [Rep.value, is.1]; rfl
  case bytes.bytes n =>
    by_cases h : n = 32
    · subst h
      simp only at is
      rw [Rep.value, is.2.1, is.2.2]
      exact congrArg (Value.bytes 32)
        (ConfidentialTokenMintSeedCompleteness.unpack is.1).2.2.symm
    · simp [h] at is
  case point.jubjubPoint => rw [Rep.value, is.1]; rfl

/-- A located reference has one value in the source, on the wires and on the host. -/
theorem ref_host (modulus : ctx.modulus = Field.modulus) (bound : Bound ctx w Γ env)
    (hosts : Hosts host w Γ) {name : String} {ty : Ty} {rep : Rep}
    (found : Γ.lookup name = some (ty, rep)) (kind : hosted ty = Bool.true) :
    ∃ v, env.lookup name = some (Value.pack ty v) ∧ rep.Is ctx w ty v ∧
      Yields ctx host (.ref name) (Value.pack ty v) := by
  obtain ⟨v, at_, is⟩ := bound _ _ _ found
  refine ⟨v, at_, is, term_sound (env := host) modulus [name] (.ref name) ?_ (fun _ _ => rfl) ?_⟩
  · simp [termOf, kind]
  · have look := hosts _ _ _ found
    rw [value_of_is kind is] at look
    exact ref_eval modulus look is

theorem refOf_eval {ty : Ty} {e : Expr ty} {name : String} (found : refOf e = some name) :
    e.eval ctx env = (Expr.ref name : Expr ty).eval ctx env := by
  induction e using refOf.induct with
  | case1 => cases found; rfl
  | case2 _ _ value ih => exact (disclose_evaluation ..).trans (ih found)
  | case3 => simp_all [refOf]

private theorem digest_key {v : List Nat} (valid : ValidDigest v) : byteKey v = Bool.true := by
  simp only [byteKey, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  exact valid

private theorem key_eval {name : String} {k : List Nat} :
    key ctx host (.ref name) = some k ↔ evaluate ctx host (.ref name) = some (.bytes 32 k) := by
  unfold key
  cases evaluate ctx host (.ref name) with
  | none => simp
  | some v =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
    split
    · simp
    · rename_i other
      simp only [reduceCtorEq, false_iff]
      exact other k

/-- A located path has the same keys in the source and on the host. -/
theorem keys_sound (modulus : ctx.modulus = Field.modulus) (bound : Bound ctx w Γ env)
    (hosts : Hosts host w Γ) {path : List PathKey} {names : List String}
    (found : path.mapM (keyName Γ) = some names) :
    ∃ ks, ks.length = names.length ∧ (∀ k ∈ ks, byteKey k = Bool.true) ∧
      (mint_semantics_helper% evaluatePath) ctx env path = .ok (keys ks) ∧
      (names.map Term.ref).mapM (key ctx host) = some ks := by
  induction path generalizing names with
  | nil => cases found; exact ⟨[], rfl, by simp, rfl, rfl⟩
  | cons head path ih =>
    rw [List.mapM_cons] at found
    obtain ⟨name, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest, two, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    obtain ⟨ks, len, valid, source, plan⟩ := ih two
    unfold keyName at one
    split at one <;> try contradiction
    rename_i e
    obtain ⟨n, ref_, one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨⟨ty, rep⟩, look, one⟩ := Option.bind_eq_some_iff.mp one
    split at one <;> cases one
    rename_i same
    cases same
    obtain ⟨k, at_, is, value⟩ := ref_host modulus bound hosts look rfl
    refine ⟨k :: ks, by simp [len], List.forall_mem_cons.mpr ⟨digest_key is.1, valid⟩, ?_, ?_⟩
    · have ok := (refOf_eval (ctx := ctx) (env := env) ref_).trans (ref_eval modulus at_ is)
      mint_unfold_semantics evaluatePath
      rw [List.mapM_cons, source]
      dsimp only
      rw [ok]
      simp only [Bind.bind, Except.bind, is.canonical modulus]
      rfl
    · rw [List.map_cons, List.mapM_cons, key_eval.mpr value.1, plan]
      rfl

/-- Split a path at its last key. -/
theorem last_key {names : List String} {last : String} {ks : List (List Nat)}
    (at_ : names.getLast? = some last)
    (plan : (names.map Term.ref).mapM (key ctx host) = some ks) :
    ∃ parents k, ks = parents ++ [k] ∧ parents.length = names.dropLast.length ∧
      (names.dropLast.map Term.ref).mapM (key ctx host) = some parents ∧
      evaluate ctx host (.ref last) = some (.bytes 32 k) := by
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp at_
  rw [List.map_append, List.mapM_append] at plan
  obtain ⟨parents, one, plan⟩ := Option.bind_eq_some_iff.mp plan
  obtain ⟨tail, two, plan⟩ := Option.bind_eq_some_iff.mp plan
  cases plan
  rw [List.map_singleton, List.mapM_cons, List.mapM_nil] at two
  obtain ⟨k, found, two⟩ := Option.bind_eq_some_iff.mp two
  cases two
  refine ⟨parents, k, rfl, ?_, by rwa [List.dropLast_concat], key_eval.mp found⟩
  rw [mapM_length one, List.length_map, List.dropLast_concat]

/-- Unguarded items run as the instructions that they instantiate to. -/
theorem unguarded_run {ops : List Operation} {cs : List Concrete}
    (found : ops.mapM (instantiate ctx host) = some cs) (m : Machine) :
    runItems ctx host (unguarded ops) m = performs (cs.map op) m := by
  induction ops generalizing cs m with
  | nil => cases found; rfl
  | cons o ops ih =>
    rw [List.mapM_cons] at found
    obtain ⟨c, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest, two, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    have first : runItem ctx host m ⟨none, .base o⟩ = op c m := by
      simp only [runItem, runOp, one, Option.bind_eq_bind, Option.bind_some, op]
    unfold runItems unguarded performs at *
    simp only [List.map_cons, List.foldlM_cons, first, ih two]

/-- The effect ran on both sides and the wires carry what it read. -/
def Ran (ctx : EvalContext) (hash : Hash) (w : Witness) (host : EvalEnv) (p : Piece)
    (effect : Effect) (env : EvalEnv) (state : LedgerState) (xs : Ledger) (reads : List Cell) :
    Prop :=
  ∃ new state' xs', (act ctx env state effect = .ok (new ++ env, state') ∨
      act ctx env state effect = .ok (env ++ new, state')) ∧
    encodeState state' = some xs' ∧ New ctx w p.binds new ∧
    (∀ step ∈ p.rows, Holds ctx hash w step) ∧
    (∀ a ∈ p.bits, a.read w.native = zero ∨ a.read w.native = one) ∧
    runItems ctx host p.items (start xs reads) =
      some (start xs' (reads ++ cells effect (new.map Prod.snd)))

/-- The effect ran on at least one side. On the source side the wires carry its reads. -/
def Tried (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Step) (host : EvalEnv)
    (p : Piece) (effect : Effect) (env : EvalEnv) (state : LedgerState) (xs : Ledger)
    (reads : List Cell) : Prop :=
  ((∀ step ∈ steps, Holds ctx hash w step) ∧
    ∃ m, runItems ctx host p.items (start xs reads) = some m) ∨
  Coordinates ctx ∧ ∃ env' state', act ctx env state effect = .ok (env', state') ∧
    ∀ b ∈ p.binds, ∀ v, env'.lookup b.1 = some v → Wired w b.1 v

/-- What holds before each effect. -/
structure Ready (ctx : EvalContext) (w : Witness) (steps : List Step) (host : EvalEnv)
    (Γ : Symbols) (binds : Symbols) (env : EvalEnv) (state : LedgerState) (xs : Ledger) :
    Prop where
  modulus : ctx.modulus = Field.modulus
  defined : ∀ step ∈ steps, Defines ctx w step
  bound : Bound ctx w Γ env
  hosts : Hosts host w Γ
  hosted : ∀ b ∈ binds, host.lookup b.1 = some (b.2.2.value w b.2.1)
  fresh : ∀ b ∈ binds, env.lookup b.1 = none
  distinct : (binds.map Prod.fst).Nodup
  encoded : encodeState state = some xs

private theorem canonical_of {ty : Ty} {rep : Rep} {v : ty.Denote} (is : rep.Is ctx w ty v)
    (modulus : ctx.modulus = Field.modulus) (kind : hosted ty = Bool.true) :
    ConfidentialTokenMintImpactExecution.valid ctx (Value.pack ty v) = Bool.true := by
  let one : EvalEnv := [("", Value.pack ty v)]
  have look : one.lookup "" = some (Value.pack ty v) := rfl
  exact (term_sound (env := one) (host := one) (t := .ref "") modulus [""] (.ref "")
    (by simp [termOf, kind]) (fun _ _ => rfl) (ref_eval modulus look is)).2

theorem ref_yields {name : String} {ty : Ty} {rep : Rep} {v : ty.Denote}
    (modulus : ctx.modulus = Field.modulus) (kind : hosted ty = Bool.true)
    (is : rep.Is ctx w ty v) (at_ : host.lookup name = some (rep.value w ty)) :
    evaluate ctx host (.ref name) = some (Value.pack ty v) := by
  rw [value_of_is kind is] at at_
  simp [evaluate, at_, ConfidentialTokenMintImpactExecution.validated,
    canonical_of is modulus kind]

/-- One scalar read. The source reads `r`, and the instructions accept only that value. -/
private theorem read_ran {effect : Effect} {d : String} {ty : Ty} {f : Found} {items : List Item}
    {r : Except String ty.Denote} (kind : ty = .bool ∨ ∃ m, ty = .uint m)
    (located : locateInput steps d .«public» ty = some f)
    (ready : Ready ctx w steps host Γ [(d, (ty, f.rep))] env state xs)
    (run : act ctx env state effect = r.map fun v => ((d, Value.pack ty v) :: env, state))
    (typed : ∀ v, r = .ok v → (mint_semantics_helper% canonical) ctx ty v = Bool.true)
    (native : ∀ v, evaluate ctx host (.ref d) = some (Value.pack ty v) →
      (r = .ok v → runItems ctx host items (start xs reads) =
        some (start xs (reads ++ cells effect [Value.pack ty v]))) ∧
      ∀ m, runItems ctx host items (start xs reads) = some m → r = .ok v)
    (tried : Tried ctx hash w steps host ⟨[(d, (ty, f.rep))], items, f.rows, f.bits, []⟩ effect
      env state xs reads) :
    Ran ctx hash w host ⟨[(d, (ty, f.rep))], items, f.rows, f.bits, []⟩ effect env state xs
      reads := by
  have hosted_ : hosted ty = Bool.true := by rcases kind with rfl | ⟨m, rfl⟩ <;> rfl
  have single (v : ty.Denote) : Wired w d (Value.pack ty v) ↔
      (inputWires d .«public» ty).map w.native = encode .«public» ty v := by
    rcases kind with rfl | ⟨m, rfl⟩ <;> simp [inputWires, encode, Wired, wireOf, Value.pack]
  have result : ∃ v, r = .ok v ∧ Wired w d (Value.pack ty v) ∧ f.rep.Is ctx w ty v ∧
      f.Ok ctx hash w := by
    rcases tried with ⟨all, m, ran⟩ | ⟨_, env', state', ran, wired⟩
    · obtain ⟨v, carries, is, fine⟩ := locateInput_sound (hash := hash) ready.modulus
        ready.defined located (.inl all)
      have at_ := ref_yields ready.modulus hosted_ is (ready.hosted _ (List.mem_singleton.mpr rfl))
      exact ⟨v, (native v at_).2 m ran, (single v).mpr carries.wires, is, fine⟩
    · rw [run] at ran
      cases got : r with
      | error _ => rw [got] at ran; cases ran
      | ok v =>
        rw [got] at ran
        cases ran
        have wire := wired _ (List.mem_singleton.mpr rfl) (Value.pack ty v) List.lookup_cons_self
        have admitted : Admitted ctx ty v := by
          rcases kind with rfl | ⟨m, rfl⟩ <;> exact typed v got
        obtain ⟨u, carries, is, fine⟩ := locateInput_sound (hash := hash) ready.modulus
          ready.defined located (.inr ⟨v, admitted, (single v).mp wire⟩)
        have same : u = v := by
          have eq := carries.wires.symm.trans ((single v).mp wire)
          have cu := carries.admitted
          rcases kind with rfl | ⟨m, rfl⟩
          · simp only [encode, List.cons.injEq, and_true] at eq
            cases u <;> cases v <;> first | rfl | exact absurd eq (by decide)
          · simp only [encode, List.cons.injEq, and_true] at eq
            change (mint_semantics_helper% canonical) ctx (.uint m) u = Bool.true at cu
            have cv := typed v got
            simp only [canonical_eq, Bool.and_eq_true, decide_eq_true_eq, ready.modulus] at cu cv
            have := congrArg Fin.val eq
            rwa [scalar_no_wrap _ cu.2, scalar_no_wrap _ cv.2] at this
        subst same
        exact ⟨u, rfl, wire, is, fine⟩
  obtain ⟨v, got, wire, is, fine⟩ := result
  have at_ := ref_yields ready.modulus hosted_ is (ready.hosted _ (List.mem_singleton.mpr rfl))
  refine ⟨[(d, Value.pack ty v)], state, xs, .inl (by rw [run, got]; rfl), ready.encoded,
    ⟨⟨rfl, wire, v, rfl, is⟩, trivial⟩, fine.rows, fine.bits, (native v at_).1 got⟩

/-- Two agreeing parents are both absent, or are both maps with the same keys. -/
private theorem map_agrees {n : Nat} {f : Encoder} {a : Option LedgerValue} {b : Option Node}
    (agrees : Agree? (nested (n + 1) f) a b) : (a = none ∧ b = none) ∨
      ∃ xs ys, a = some (.map xs) ∧ b = some (.map ys) ∧
        ∀ k, (xs.lookup (.bytes 32 k)).isSome = (ys.lookup k).isSome := by
  cases a <;> cases b <;> try contradiction
  · exact .inl ⟨rfl, rfl⟩
  · obtain ⟨xs, ys, rfl, rfl, ok⟩ := map_pair agrees
    refine .inr ⟨xs, ys, rfl, rfl, fun k => ?_⟩
    have := child_agrees ok k
    revert this
    cases xs.lookup (.bytes 32 k) <;> cases ys.lookup k <;> simp [Agree?]

private theorem member_source {root : LedgerValue} (parents : List (List Nat)) (k : List Nat) :
    (mint_semantics_helper% treeMember) root (keys (parents ++ [k])) =
      match (mint_semantics_helper% treeLookup) root (keys parents) with
      | some (.map entries) => .ok (entries.lookup (.bytes 32 k)).isSome
      | some _ => .error "nested membership parent is not a map"
      | none => .error "nested membership parent is missing" := by
  mint_unfold_semantics treeMember
  have front : (keys (parents ++ [k])).take ((keys (parents ++ [k])).length - 1) =
      keys parents := by simp
  have last : (keys (parents ++ [k])).getLast? = some (.bytes 32 k) := by simp
  have some_ : (keys (parents ++ [k])).isEmpty = Bool.false := by simp
  simp only [front, last, some_, Bool.false_eq_true, ite_false]
  cases (mint_semantics_helper% treeLookup) root (keys parents) with
  | none => rfl
  | some parent => cases parent <;> rfl

private theorem act_member
    {name d : String} {path : List PathKey} {ks : List Value} {root : LedgerValue}
    (source : (mint_semantics_helper% evaluatePath) ctx env path = .ok ks)
    (stored : state.trees.lookup name = some root) :
    act ctx env state (.memberPath name d path) =
      ((mint_semantics_helper% treeMember) root ks).map fun b => ((d, .bool b) :: env, state) := by
  unfold act
  mint_unfold_semantics runGuardedActiveEffect
  simp only [source, stored, Bind.bind, Except.bind]
  cases (mint_semantics_helper% treeMember) root ks <;> rfl

theorem member_ran {name d : String} {path : List PathKey} {p : Piece}
    (compiled : effectPiece steps Γ (.memberPath name d path) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p (.memberPath name d path) env state xs reads) :
    Ran ctx hash w host p (.memberPath name d path) env state xs reads := by
  obtain ⟨⟨i, depth, content⟩, at_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨names, named, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, short, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨last, ending, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨ks, len, valid, source, plan⟩ := keys_sound ready.modulus ready.bound ready.hosts named
  obtain ⟨parents, k, rfl, size, front, final⟩ := last_key ending plan
  obtain ⟨root, node, stored, slot, child⟩ := tree_at ready.encoded at_
  have short : names.length ≤ depth := by simpa [guard] using short
  obtain ⟨more, rfl⟩ : ∃ more, depth = parents.length + (more + 1) :=
    ⟨depth - parents.length - 1, by
      rw [List.length_append, List.length_singleton] at len; omega⟩
  rw [nested_nested] at child
  have agrees := get_agrees child
  have run := act_member (d := d) source stored
  rw [member_source] at run
  refine read_ran (.inl rfl) located ready run (fun _ _ => rfl) (fun u value => ?_) tried
  have native := member_run (xs := xs) (reads := reads) (slot_small at_) parents k u
  rw [slot, Option.bind_some] at native
  have items := unguarded_run (ctx := ctx) (host := host) (ops := [.dup,
      .indexPath i Bool.false (names.dropLast.map .ref), .push Bool.false .bytes32 (.ref last),
      .member, .popeq .bit (.ref d)])
    (cs := [.scalar .dup, .indexPath i Bool.false parents,
      .pushBytes Bool.false k, .scalar .member, .scalar (.popeq (NativeState.boolean u))])
    (by simp only [List.mapM_cons, List.mapM_nil, instantiate, front, final, value, Value.pack,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          ConfidentialTokenMintImpactExecution.aligned]) (start xs reads)
  simp only [List.map_cons, List.map_nil] at items
  rw [items, native]
  rcases map_agrees agrees with ⟨one, two⟩ | ⟨one', two', one, two, same⟩
  · rw [one, two]
    exact ⟨(nomatch ·), nofun⟩
  · rw [one, two]
    dsimp only
    rw [same k]
    constructor
    · intro h
      cases h
      simp [cells, Value.pack]
    · intro m h
      split at h
      · rename_i eq; rw [eq]
      · cases h

/-- A located ledger path, with its keys and its value on both sides. -/
structure At (ctx : EvalContext) (env host : EvalEnv) (state : LedgerState) (xs : Ledger)
    (name : String) (path : List PathKey) (names : List String) (i depth : Nat)
    (content : Content) (ks : List (List Nat)) (root : LedgerValue) (node : Node) : Prop where
  length : ks.length = names.length
  bytes : ∀ k ∈ ks, byteKey k = Bool.true
  source : (mint_semantics_helper% evaluatePath) ctx env path = .ok (keys ks)
  plan : (names.map Term.ref).mapM (key ctx host) = some ks
  stored : state.trees.lookup name = some root
  slot : xs[i]? = some node
  small : i < 256
  encoded : nested depth content.encode root = some node

theorem path_at {binds : Symbols} {name : String} {path : List PathKey}
    {names : List String} {i depth : Nat} {content : Content}
    (ready : Ready ctx w steps host Γ binds env state xs)
    (at_ : treeSlot name = some (i, depth, content))
    (named : path.mapM (keyName Γ) = some names) :
    ∃ ks root node, At ctx env host state xs name path names i depth content ks root node := by
  obtain ⟨ks, len, valid, source, plan⟩ := keys_sound ready.modulus ready.bound ready.hosts named
  obtain ⟨root, node, stored, slot, encoded⟩ := tree_at ready.encoded at_
  exact ⟨ks, root, node, len, valid, source, plan, stored, slot, slot_small at_, encoded⟩

theorem cell_ran {d : String} {p : Piece}
    (compiled : effectPiece steps Γ (.readCell "initialized" d .bool) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p (.readCell "initialized" d .bool) env state xs reads) :
    Ran ctx hash w host p (.readCell "initialized" d .bool) env state xs reads := by
  obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨b, stored, slot⟩ := flag_at ready.encoded
  refine read_ran (.inl rfl) located ready (r := .ok b) ?_ (fun _ _ => rfl) (fun u value => ?_)
    tried
  · unfold act
    mint_unfold_semantics runGuardedActiveEffect
    simp only [stored, Bind.bind, Except.bind, Bool.false_eq_true, ite_false, Value.as, canonical_eq]
    rfl
  · have cast_ : evaluate ctx host (.cast .native (.ref d)) = some (.native (bit u).val) := by
      rw [evaluate, value]
      cases u <;> simp [Value.pack, ImpactScalarPrimitives.cast, guard, ready.modulus,
        ImpactScalarPrimitives.canonical, ImpactScalarPrimitives.scalarNumber?,
        ImpactScalarPrimitives.nativeLiteral, bit] <;> decide
    have made : ConfidentialTokenMintImpactExecution.aligned none (.bytes 1)
        (.native (bit u).val) = some (.scalar (.popeq (NativeState.boolean u))) := by
      cases u <;> rfl
    have items := unguarded_run (ctx := ctx) (host := host) (ops := [.dup, .index 5 Bool.false,
        .popeq (.bytes 1) (.cast .native (.ref d))])
      (cs := [.scalar .dup, .scalar (.index 5 Bool.false),
        .scalar (.popeq (NativeState.boolean u))])
      (by simp only [List.mapM_cons, List.mapM_nil, instantiate, cast_, Option.bind_eq_bind,
            Option.bind_some, Option.pure_def, made])
      (start xs reads)
    have native := read_run (xs := xs) (reads := reads) (i := 5) (by decide) []
      (bitCell u) (.scalar (.popeq (NativeState.boolean u)))
      (op_popeq · _)
    rw [slot, Option.bind_some, getPath] at native
    simp only [List.map_cons, List.map_nil] at items
    have same : performs [op (.scalar .dup), op (.scalar (.index 5 Bool.false)),
        op (.scalar (.popeq (NativeState.boolean u)))] (start xs reads) = _ :=
      native
    rw [items, same]
    dsimp only
    constructor
    · intro h
      cases h
      simp [cells, Value.pack]
    · intro m h
      split at h
      · rename_i eq
        cases b <;> cases u <;> first | rfl | exact absurd eq (by decide)
      · cases h

/-- The host converts a bounded number to the field element that carries it. -/
theorem cast_yields (modulus : ctx.modulus = Field.modulus) {t : Term} {maximum n : Nat}
    (at_ : evaluate ctx host t = some (.uint maximum n))
    (fine : ImpactScalarPrimitives.canonical ctx.modulus (.uint maximum n) = Bool.true) :
    evaluate ctx host (.cast .native t) = some (.native n) := by
  have small := fine
  simp only [ImpactScalarPrimitives.canonical, Bool.and_eq_true, decide_eq_true_eq] at small
  rw [modulus] at fine small
  rw [evaluate, at_]
  simp only [ImpactScalarPrimitives.cast, guard, fine, modulus, small.2,
    ImpactScalarPrimitives.scalarNumber?, ImpactScalarPrimitives.nativeLiteral,
    Option.bind_eq_bind, Option.bind_some, ite_true]
  rfl

theorem amount_ran {d : String} {maximum : Nat} {p : Piece}
    (compiled : effectPiece steps Γ (.readCell "totalSupply" d (.uint maximum)) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p (.readCell "totalSupply" d (.uint maximum)) env state
      xs reads) :
    Ran ctx hash w host p (.readCell "totalSupply" d (.uint maximum)) env state xs reads := by
  obtain ⟨_, same, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain rfl : maximum = uint128Max := by simpa [guard] using same
  obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨n, fits, stored, slot⟩ := amount_at ready.encoded
  have wide : uint128Max ≤ ScalarPolicy.maxUint := by decide
  have within : uint128Max < Field.modulus := by decide
  have good : (mint_semantics_helper% canonical) ctx (.uint uint128Max) n = Bool.true := by
    simp [canonical_eq, ready.modulus, fits, wide, Nat.lt_of_le_of_lt fits within]
  refine read_ran (.inr ⟨_, rfl⟩) located ready (r := .ok n) ?_
    (fun v eq => by cases eq; exact good) (fun u value => ?_) tried
  · unfold act
    mint_unfold_semantics runGuardedActiveEffect
    simp only [stored, Bind.bind, Except.bind, Bool.false_eq_true, ite_false, Value.as, beq_self_eq_true, ite_true, good]
    rfl
  · have fine : ImpactScalarPrimitives.canonical ctx.modulus (.uint uint128Max u) = Bool.true := by
      rw [evaluate] at value
      obtain ⟨v, _, value⟩ := Option.bind_eq_some_iff.mp value
      unfold ConfidentialTokenMintImpactExecution.validated at value
      split at value <;> cases value
      rename_i ok
      exact ok
    have small : u < Field.modulus := by
      simp only [ImpactScalarPrimitives.canonical, Bool.and_eq_true, decide_eq_true_eq] at fine
      exact ready.modulus ▸ fine.2
    have cast_ := cast_yields ready.modulus value fine
    have held : (NativeState.sized 16 (scalar u)).Fits :=
      ConfidentialTokenMintImpactExecution.supply_fits u (by
        simp only [ImpactScalarPrimitives.canonical, Bool.and_eq_true, decide_eq_true_eq] at fine
        exact fine.1.2)
    have items := unguarded_run (ctx := ctx) (host := host) (ops := [.dup, .index 6 Bool.false,
        .popeq (.bytes 16) (.cast .native (.ref d))])
      (cs := [.scalar .dup, .scalar (.index 6 Bool.false),
        .scalar (.popeq (NativeState.sized 16 (scalar u)))])
      (by simp only [List.mapM_cons, List.mapM_nil, instantiate, cast_, Option.bind_eq_bind,
            Option.bind_some, Option.pure_def, ConfidentialTokenMintImpactExecution.aligned, held,
            ite_true])
      (start xs reads)
    have native := read_run (xs := xs) (reads := reads) (i := 6) (by decide) [] (uint128Cell u)
      (.scalar (.popeq (NativeState.sized 16 (scalar u)))) (op_popeq · _)
    rw [slot, Option.bind_some, getPath] at native
    simp only [List.map_cons, List.map_nil] at items
    have same : performs [op (.scalar .dup), op (.scalar (.index 6 Bool.false)),
        op (.scalar (.popeq (NativeState.sized 16 (scalar u))))] (start xs reads) = _ := native
    rw [items, same]
    dsimp only
    constructor
    · intro h
      cases h
      simp [cells, Value.pack]
    · intro m h
      split at h
      · rename_i eq
        have eq : scalar n = scalar u := by simpa [uint128Cell, NativeState.sized] using eq
        have eq := congrArg Fin.val eq
        rw [scalar_no_wrap _ (Nat.lt_of_le_of_lt fits within), scalar_no_wrap _ small] at eq
        rw [eq]
      · cases h

theorem counter_value (modulus : ctx.modulus = Field.modulus) {root : LedgerValue}
    {ks : List Value} : (mint_semantics_helper% counterValueAt) ctx root ks =
      match (mint_semantics_helper% treeLookup) root ks with
      | some (.scalar (.uint maximum n)) => if maximum = 2 ^ 64 - 1 then
          if n ≤ 2 ^ 64 - 1 then .ok n else .error "noncanonical nested Counter value"
        else .error "nested Counter value type mismatch"
      | some (.scalar _) => .error "nested Counter value type mismatch"
      | _ => .error "missing nested Counter value" := by
  mint_unfold_semantics counterValueAt
  cases (mint_semantics_helper% treeLookup) root ks with
  | none => rfl
  | some leaf =>
    cases leaf <;> try rfl
    rename_i raw
    cases raw <;> try rfl
    rename_i maximum n
    by_cases same : maximum = 2 ^ 64 - 1
    · subst same
      by_cases fits : n ≤ 2 ^ 64 - 1
      · have small : n < Field.modulus := Nat.lt_of_le_of_lt fits (by decide)
        have wide : 2 ^ 64 - 1 ≤ ScalarPolicy.maxUint := by decide
        simp only [Value.as, beq_self_eq_true, canonical_eq, modulus, fits, small, wide,
          decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
        rfl
      · simp only [Value.as, beq_self_eq_true, canonical_eq, fits, ite_true, ite_false,
          decide_false, Bool.and_false, Bool.false_and, Bool.not_false]
        rfl
    · simp only [Value.as, same, beq_eq_false_iff_ne.mpr (Ne.symm same), Bool.false_eq_true,
        ite_false]
      rfl

theorem counter_ran {name d : String} {path : List PathKey} {p : Piece}
    (compiled : effectPiece steps Γ (.counterRead name d path) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p (.counterRead name d path) env state xs reads) :
    Ran ctx hash w host p (.counterRead name d path) env state xs reads := by
  obtain ⟨⟨i, depth, content⟩, at_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases content <;> try contradiction
  obtain ⟨names, named, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, deep, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨ks, root, node, here⟩ := path_at ready at_ named
  have deep : names.length = depth := by simpa [guard] using deep
  have child := here.encoded
  rw [← deep, ← here.length] at child
  have agrees := get_agrees child
  refine read_ran (.inr ⟨_, rfl⟩) located ready
    (r := (mint_semantics_helper% counterValueAt) ctx root (keys ks)) ?_ (fun v got => ?_)
    (fun u value => ?_) tried
  · unfold act
    mint_unfold_semantics runGuardedActiveEffect
    simp only [here.source, here.stored, Bind.bind, Except.bind]
    cases (mint_semantics_helper% counterValueAt) ctx root (keys ks) <;> rfl
  · rw [counter_value ready.modulus] at got
    split at got <;> try cases got
    split at got <;> try cases got
    split at got <;> cases got
    rename_i fits
    simp only [canonical_eq, ready.modulus, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by decide, fits⟩, Nat.lt_of_le_of_lt fits (by decide)⟩
  · have items := unguarded_run (ctx := ctx) (host := host) (ops := [.dup,
        .indexPath i Bool.false (names.map .ref), .popeq .u64 (.ref d)])
      (cs := [.scalar .dup, .indexPath i Bool.false ks, .popeqU64 u])
      (by simp only [List.mapM_cons, List.mapM_nil, instantiate, here.plan, value, Value.pack,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true,
            ConfidentialTokenMintImpactExecution.aligned]) (start xs reads)
    have native := read_run (xs := xs) (reads := reads) here.small ks (.u64 u) (.popeqU64 u)
      (single · _)
    rw [here.slot, Option.bind_some] at native
    simp only [List.map_cons, List.map_nil] at items
    rw [items, native]
    rw [counter_value ready.modulus]
    cases one : (mint_semantics_helper% treeLookup) root (keys ks) <;>
      cases two : getPath node ks <;> rw [one, two] at agrees <;> try contradiction
    · exact ⟨nofun, nofun⟩
    · rename_i a b
      obtain ⟨n, rfl, rfl, fits⟩ := number_encoded agrees
      simp only [fits, ite_true]
      constructor
      · intro h
        cases h
        simp [cells, Value.pack]
      · intro m h
        split at h
        · rename_i eq; cases eq; rfl
        · cases h

/-! ### Record reads -/

/-- The bindings of a record read. -/
private def recordEnv (destinations : List (String × Ty)) (ns : List Nat) : EvalEnv :=
  destinations.zipWith (fun d n => (d.1, .native n)) ns

abbrev recordBinds (destinations : List (String × Ty)) : Symbols :=
  destinations.map fun d => (d.1, (.native, .field (.reference ("%input_" ++ d.1))))

private abbrev recordWires (w : Witness) (destinations : List (String × Ty)) : List Scalar :=
  destinations.map fun d => w.native ("%input_" ++ d.1)

private theorem record_bindings (modulus : ctx.modulus = Field.modulus) {e f : String}
    {destinations : List (String × Ty)} {ns : List Nat}
    (native : ∀ d ∈ destinations, d.2 = .native) (length : ns.length = destinations.length)
    (small : ∀ n ∈ ns, n < Field.modulus) :
    (mint_semantics_helper% checkedRecordBindings) ctx destinations (ns.map Value.native) e f =
      .ok (recordEnv destinations ns) := by
  mint_unfold_semantics checkedRecordBindings
  have all : (destinations.zip (ns.map Value.native)).mapM (m := Except String)
      (fun ((destination, ty), raw) => do
        let some value := raw.as ty | throw e
        unless (mint_semantics_helper% canonical) ctx ty value do throw f
        pure (destination, Value.pack ty value)) = .ok (recordEnv destinations ns) := by
    induction destinations generalizing ns with
    | nil => rfl
    | cons d ds ih =>
      cases ns with
      | nil => cases length
      | cons n ns =>
        obtain ⟨one, rest⟩ := List.forall_mem_cons.mp small
        obtain ⟨here, others⟩ := List.forall_mem_cons.mp native
        obtain ⟨name, ty⟩ := d
        cases here
        rw [List.map_cons, List.zip_cons_cons, List.mapM_cons, ih others (by simpa using length)
          rest]
        simp [Value.as, canonical_eq, modulus, one, Bind.bind, Except.bind, pure, Except.pure,
          Value.pack, recordEnv]
  simp only [List.length_map, length, beq_self_eq_true, ite_true]
  exact all

private theorem record_new {destinations : List (String × Ty)} {ns : List Nat}
    (small : ∀ n ∈ ns, n < Field.modulus) (same : ns.map scalar = recordWires w destinations) :
    New ctx w (recordBinds destinations) (recordEnv destinations ns) := by
  induction destinations generalizing ns with
  | nil => exact trivial
  | cons d ds ih =>
    cases ns with
    | nil => cases same
    | cons n ns =>
      obtain ⟨one, rest⟩ := List.forall_mem_cons.mp small
      simp only [List.map_cons, List.cons.injEq] at same
      refine ⟨⟨rfl, same.1.symm, n, rfl, ?_⟩, ih rest same.2⟩
      change (w.native ("%input_" ++ d.1)).val = n
      rw [← same.1, scalar_no_wrap _ one]

/-- The wires carry the record when they carry each binding of the source. -/
private theorem record_wired {destinations : List (String × Ty)} {ns : List Nat}
    (length : ns.length = destinations.length) (distinct : (destinations.map Prod.fst).Nodup)
    (wired : ∀ d ∈ destinations, ∀ v, (recordEnv destinations ns).lookup d.1 = some v →
      Wired w d.1 v) : ns.map scalar = recordWires w destinations := by
  induction destinations generalizing ns with
  | nil => rw [List.length_nil, List.length_eq_zero_iff] at length; rw [length]; rfl
  | cons d ds ih =>
    cases ns with
    | nil => cases length
    | cons n ns =>
      rw [List.map_cons, List.nodup_cons] at distinct
      obtain ⟨one, rest⟩ := List.forall_mem_cons.mp wired
      have here := one (.native n) List.lookup_cons_self
      simp only [recordWires, List.map_cons, List.cons.injEq]
      refine ⟨here.symm, ih (by simpa using length) distinct.2 fun e at_ v look => ?_⟩
      refine rest e at_ v ?_
      have ne : (e.1 == d.1) = Bool.false :=
        beq_eq_false_iff_ne.mpr fun eq => distinct.1 (eq ▸ List.mem_map_of_mem at_)
      change ((d.1, Value.native n) :: recordEnv ds ns).lookup e.1 = some v
      rw [List.lookup_cons, ne]
      exact look

private theorem record_fields {kind : RecordKind} {destinations : List (String × Ty)}
    (modulus : ctx.modulus = Field.modulus) (length : destinations.length = kind.fields.length)
    (hosted : ∀ b ∈ recordBinds destinations, host.lookup b.1 = some (b.2.2.value w b.2.1)) :
    ConfidentialTokenMintImpactExecution.fields ctx host kind
      (destinations.map fun d => .ref d.1) = some (recordWires w destinations) := by
  unfold ConfidentialTokenMintImpactExecution.fields
  simp only [List.length_map, length, beq_self_eq_true, guard, ite_true]
  change List.mapM _ _ = _
  clear length
  induction destinations with
  | nil => rfl
  | cons d ds ih =>
    simp only [recordBinds, List.map_cons, List.forall_mem_cons] at hosted
    have is : (Rep.field (.reference ("%input_" ++ d.1))).Is ctx w .native
        (w.native ("%input_" ++ d.1)).val := rfl
    have value := ref_yields modulus rfl is hosted.1
    rw [List.map_cons, List.mapM_cons, value, ih hosted.2]
    simp [Value.pack, scalar_val]

private theorem kind_of_shape (kind : RecordKind) : kindOf (shape kind) = some kind := by
  cases kind <;> simp [kindOf, shape, layout]

private theorem record_cells {destinations : List (String × Ty)} {ns : List Nat}
    (length : ns.length = destinations.length) :
    (recordEnv destinations ns).map (wireOf ∘ Prod.snd) = ns.map scalar := by
  induction destinations generalizing ns with
  | nil => rw [List.length_nil, List.length_eq_zero_iff] at length; rw [length]; rfl
  | cons d ds ih =>
    cases ns with
    | nil => cases length
    | cons n ns => exact congrArg (scalar n :: ·) (ih (by simpa using length))

theorem composite_ran {name id : String} {path : List PathKey} {ty : Types.CompositeType}
    {destinations : List (String × Ty)} {p : Piece}
    (compiled : effectPiece steps Γ (.readCompositePath name id path ty destinations) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : Tried ctx hash w steps host p (.readCompositePath name id path ty destinations)
      env state xs reads) :
    Ran ctx hash w host p (.readCompositePath name id path ty destinations) env state xs
      reads := by
  obtain ⟨⟨i, depth, content⟩, at_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases content <;> try contradiction
  rename_i kind
  obtain ⟨names, named, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨ks, root, node, here⟩ := path_at ready at_ named
  obtain ⟨deep, rfl, length, native⟩ : names.length = depth ∧ ty = shape kind ∧
      destinations.length = kind.fields.length ∧ ∀ d ∈ destinations, d.2 = .native := by
    simpa [guard] using checked
  have child := here.encoded
  rw [← deep, ← here.length] at child
  have agrees := get_agrees child
  have items := unguarded_run (ctx := ctx) (host := host) (ops := [.dup,
      .indexPath i Bool.false (names.map .ref),
      .popeqFields kind (destinations.map fun d => .ref d.1)])
    (cs := [.scalar .dup, .indexPath i Bool.false ks,
      .popeqFields kind (recordWires w destinations)])
    (by simp only [List.mapM_cons, List.mapM_nil, instantiate, here.plan,
          record_fields ready.modulus length ready.hosted,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]) (start xs reads)
  have ran := read_run (xs := xs) (reads := reads) here.small ks
    (.record kind (recordWires w destinations)) (.popeqFields kind (recordWires w destinations))
    (single · _)
  rw [here.slot, Option.bind_some] at ran
  simp only [List.map_cons, List.map_nil] at items
  rw [ran] at items
  have run : act ctx env state (.readCompositePath name id path (shape kind) destinations) = (do
      let some (.composite found leaves) := (mint_semantics_helper% treeLookup) root (keys ks)
        | throw s!"missing or non-composite nested map value '{name}'"
      unless found == shape kind do
        throw s!"nested composite state type mismatch '{name}'"
      let new ← (mint_semantics_helper% checkedRecordBindings) ctx destinations leaves
        s!"nested composite state type mismatch '{name}'"
        s!"noncanonical nested composite value '{name}'"
      pure (env ++ new, state)) := by
    unfold act
    mint_unfold_semantics runGuardedActiveEffect
    simp only [here.source, here.stored, Bind.bind, Except.bind]
    rfl
  cases one : (mint_semantics_helper% treeLookup) root (keys ks) <;>
    cases two : getPath node ks <;> rw [one, two] at agrees <;> try contradiction
  · rw [one] at run
    rw [two] at items
    rcases tried with ⟨_, m, done⟩ | ⟨_, _, _, done, _⟩
    · rw [items] at done; cases done
    · rw [run] at done; cases done
  rename_i a b
  obtain ⟨ns, rfl, size, small, rfl⟩ := record_encoded agrees
  have size : ns.length = destinations.length := size.trans length.symm
  rw [one] at run
  rw [two] at items
  have run : act ctx env state (.readCompositePath name id path (shape kind) destinations) =
      .ok (env ++ recordEnv destinations ns, state) := by
    rw [run]
    simp only [record_bindings ready.modulus native size small, Bind.bind, Except.bind]
    simp [shape]
    rfl
  have same : ns.map scalar = recordWires w destinations := by
    rcases tried with ⟨_, m, done⟩ | ⟨_, _, _, done, wired⟩
    · rw [items] at done
      dsimp only at done
      split at done
      · rename_i eq
        injection eq
      · cases done
    · rw [run] at done
      cases done
      refine record_wired size ?_ fun d at_ v look => ?_
      · simpa [List.map_map, Function.comp_def] using ready.distinct
      · have bound := List.mem_map_of_mem (f := fun d : String × Ty =>
          (d.1, ((.native : Ty), Rep.field (.reference ("%input_" ++ d.1))))) at_
        refine wired _ bound v ?_
        rw [List.lookup_append, ready.fresh _ bound]
        exact look
  refine ⟨recordEnv destinations ns, state, xs, .inr run, ready.encoded, record_new small same,
    by simp, by simp, ?_⟩
  change runItems ctx host (unguarded _) _ = _
  rw [items]
  simp only [same, ite_true, cells, kind_of_shape, List.map_map, record_cells size]

end OpenZeppelinPort.ConfidentialTokenNative
