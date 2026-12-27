import proofs.EffectCallEntry

/-! The wires of a source call. Inputs and ledger reads fill the transcript wires. Every
other wire is computed by the decoded rows in order. -/
namespace Noctium.EffectCall

open Verification NativeRelation
open OpenZeppelinPort.ConfidentialTokenNative
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)

/-- The declared input wires with their transcript values. -/
def inputTable (inputs : List Input) (env : EvalEnv) : List (String × Scalar) :=
  inputs.flatMap fun input => match (env.lookup input.name).bind (·.as input.ty) with
    | some v => (inputWires input.name input.visibility input.ty).zip
        (encode input.visibility input.ty v)
    | none => []

/-- The ledger read wires with the values that the source bound. -/
def readTable (log : List Seen) : List (String × Scalar) :=
  log.flatMap fun e => (readWires e.name e.ty).zip (encode .«public» e.ty e.value)

/-- The transcript wires, before any row is computed. -/
def supply (table : List (String × Scalar)) : Witness where
  native n := (table.lookup n).getD zero
  point _ := (0, 1)
  exponent _ := ⟨0, by decide⟩
  digest _ := []

/-- The witness of a source call. -/
def assign (ctx : EvalContext) (steps : List Step) (inputs : List Input) (env : EvalEnv)
    (log : List Seen) : Witness :=
  exec ctx steps (supply (inputTable inputs env ++ readTable log))

/-- A typed input that the native transcript admits. -/
def Offered (ctx : EvalContext) (env : EvalEnv) (input : Input) : Prop :=
  ∃ v, env.lookup input.name = some (Value.pack input.ty v) ∧ Admitted ctx input.ty v

variable {ctx : EvalContext} {steps : List Step} {Γ : Symbols} {env last : EvalEnv}
  {state next : LedgerState} {log : List Seen} {inputs : List Input} {decls : List StateDecl}

theorem encode_length {ty : Ty} {v : ty.Denote} (name : String)
    (visibility : Visibility) (kind : hosted ty = Bool.true) (good : Admitted ctx ty v) :
    (inputWires name visibility ty).length = (encode visibility ty v).length := by
  unfold hosted at kind
  split at kind <;> try contradiction
  case h_4 =>
    simp only [Admitted, canonical_eq, Bool.and_eq_true, beq_iff_eq] at good
    cases visibility
    · rfl
    · simp [inputWires, encode, good.1]
  all_goals rfl

private theorem read_length {ty : Ty} {v : ty.Denote} (name : String)
    (kind : hosted ty = Bool.true) :
    (readWires name ty).length = (encode .«public» ty v).length := by
  unfold hosted at kind
  split at kind <;> first | contradiction | rfl

private theorem map_of_zip {names : List String} {values : List Scalar} {f : String → Scalar}
    (length : names.length = values.length) (each : ∀ pair ∈ names.zip values, f pair.1 = pair.2) :
    names.map f = values := by
  induction names generalizing values with
  | nil => cases values <;> first | rfl | cases length
  | cons n names ih =>
    cases values with
    | nil => cases length
    | cons v values =>
      rw [List.zip_cons_cons, List.forall_mem_cons] at each
      rw [List.map_cons, each.1, ih (by simpa using length) each.2]

private theorem zip_sublist (names : List String) (values : List Scalar) :
    ((names.zip values).map Prod.fst).Sublist names := by
  induction names generalizing values with
  | nil => exact List.Sublist.refl _
  | cons n names ih =>
    cases values with
    | nil => exact List.nil_sublist _
    | cons v values => exact (ih values).cons_cons n

private theorem inputTable_names :
    ((inputTable inputs env).map Prod.fst).Sublist
      (inputs.flatMap fun i => inputWires i.name i.visibility i.ty) := by
  induction inputs with
  | nil => exact List.Sublist.refl _
  | cons input inputs ih =>
    unfold inputTable at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append]
    refine List.Sublist.append ?_ ih
    split
    · exact zip_sublist _ _
    · exact List.nil_sublist _

/-! ### Reads -/

private theorem slice_reads {item : Conditional} {s : Slice}
    (compiled : compileItem steps decls Γ item = some s) : supported item.1 = Bool.true ∧
      s.hidden = Bool.false ∧ match s.gets with
      | none => readType item.1 = none ∧ s.many = []
      | some r => readType item.1 = some (r.name, r.ty) ∧
          (readOf steps r.name r.ty).isSome = Bool.true := by
  obtain ⟨effect, condition⟩ := item
  cases condition with
  | none =>
    obtain ⟨p, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    refine ⟨compiled_supported piece, rfl, ?_⟩
    have want := compiled_read piece
    revert want
    dsimp only
    cases p.gets with
    | none => exact fun want => ⟨want, rfl⟩
    | some r => exact fun want => ⟨want.1, Option.isSome_of_eq_some want.2⟩
  | some c =>
    obtain ⟨⟨rep, rows, bits⟩, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    dsimp only at compiled
    split at compiled <;> try contradiction
    obtain ⟨p, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨⟨got, z⟩, zeroed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    refine ⟨gateAll_supported (compiled_supported piece), rfl, ?_⟩
    have want := compiled_read piece
    rw [gateAll_reads] at want
    revert want zeroed
    dsimp only
    cases p.gets with
    | none => intro zeroed; cases zeroed; exact fun want => ⟨want, rfl⟩
    | some r =>
      intro zeroed want
      obtain ⟨_, rfl⟩ := quiet_same zeroed
      exact ⟨want.1, Option.isSome_of_eq_some want.2⟩

private theorem default_canonical (modulus : ctx.modulus = Field.modulus) {name : String}
    {ty : Ty} {r : Read} (found : readOf steps name ty = some r)
    (kind : hosted ty = Bool.true) :
    (evaluator% canonical) ctx ty (defaultDenote ty) = Bool.true := by
  have fits : (0 : Nat) < Field.modulus := by decide
  unfold hosted at kind
  split at kind <;> try contradiction
  · simp [canonical_eq, modulus, defaultDenote, fits]
  · simp [canonical_eq]
  · rename_i maximum
    have bounded : maximum ≤ ScalarPolicy.maxUint := by
      obtain ⟨_, located, _⟩ := Option.bind_eq_some_iff.mp found
      unfold locateRead locateInput at located
      obtain ⟨_, bounded, _⟩ := Option.bind_eq_some_iff.mp located
      unfold guard at bounded
      split at bounded
      · rename_i both; exact both.2
      · cases bounded
    simp [canonical_eq, modulus, defaultDenote, fits, bounded]
  · simp [canonical_eq, defaultDenote]

/-- An effect without a read leaves the environment alone. -/
private theorem act_plain {effect : Effect}
    (sup : supported effect = Bool.true) (none_ : readType effect = none)
    {out : EvalEnv × LedgerState} (ran : act ctx env state effect = .ok out) : out.1 = env := by
  revert ran
  cases effect <;> first | (cases sup; done) | (cases none_; done) | skip
  case writeRecordMap | writeRecordMapComposite | setInsertRecord | removeRecordMap |
      removeRecordSet =>
    rw [act_entry rfl]
    unfold runEffectWithEnv
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    repeat' split
    all_goals intro ran
    all_goals cases ran
    all_goals rfl
  all_goals
    unfold act
    unfold_evaluator runGuardedActiveEffect
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
    repeat' split
    all_goals intro ran
    all_goals cases ran
    all_goals rfl

/-- The read that shows an absent key binds no name. -/
private theorem act_absent {name : String} {keyTy : Ty} {key : Expr keyTy}
    {out : EvalEnv × LedgerState}
    (ran : act ctx env state (.requireAbsent name keyTy key) = .ok out) : out.1 = env := by
  revert ran
  unfold act
  unfold_evaluator runGuardedActiveEffect
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]
  repeat' split
  all_goals intro ran
  all_goals cases ran
  all_goals rfl

/-- A read binds one canonical value on the wires that its rows name. -/
private theorem item_seen (modulus : ctx.modulus = Field.modulus)
    {item : Conditional} {s : Slice} (compiled : compileItem steps decls Γ item = some s)
    {after : EvalEnv} (ran : advance ctx env state item = .ok (after, next))
    (known : Known Γ env) (active : _root_.Bool) :
    Known (s.binds ++ Γ) after ∧
    (∀ e ∈ seen item.1 active after,
      hosted e.ty = Bool.true ∧ (evaluator% canonical) ctx e.ty e.value = Bool.true) ∧
    ((seen item.1 active after).flatMap fun e => readWires e.name e.ty) =
      s.names.map Prod.snd := by
  obtain ⟨sup, shown, want⟩ := slice_reads compiled
  unfold Slice.names Slice.binds
  rw [shown]
  revert want
  cases s.gets with
  | none =>
    rintro ⟨want, many⟩
    rw [many]
    have same : after = env := by
      obtain ⟨effect, condition⟩ := item
      cases condition with
      | none =>
        rw [advance_none] at ran
        exact act_plain sup want ran
      | some c =>
        obtain ⟨b, value⟩ := advance_eval sup ran
        cases b with
        | «true» =>
          rw [advance_on sup value] at ran
          exact act_plain sup want ran
        | «false» =>
          have source := advance_off (env := env) (state := state) sup value (by
            intro name ty eq
            cases want.symm.trans eq)
          rw [ran, want] at source
          exact (Prod.mk.inj (Except.ok.inj source)).1
    subst same
    exact ⟨known, by simp [seen, want], by simp [seen, want, fieldNames]⟩
  | some r =>
    rintro ⟨want, got⟩
    obtain ⟨_, got⟩ := Option.isSome_iff_exists.mp got
    have kind := read_hosted got
    obtain ⟨v, canon, rfl⟩ : ∃ v, (evaluator% canonical) ctx r.ty v = Bool.true ∧
        after = (r.name, Value.pack r.ty v) :: env := by
      obtain ⟨effect, condition⟩ := item
      cases condition with
      | none =>
        rw [advance_none] at ran
        exact act_typed sup want modulus (result_some.mpr ran)
      | some c =>
        obtain ⟨b, value⟩ := advance_eval sup ran
        cases b with
        | «true» =>
          rw [advance_on sup value] at ran
          exact act_typed sup want modulus (result_some.mpr ran)
        | «false» =>
          have source := advance_off (env := env) (state := state) sup value (by
            intro name ty eq
            cases want.symm.trans eq
            exact kind)
          rw [ran, want] at source
          cases source
          exact ⟨_, default_canonical modulus got kind, rfl⟩
    rw [seen_new want (admitted_back kind canon)]
    exact ⟨known.cons, List.forall_mem_singleton.mpr ⟨kind, canon⟩, by simp [Function.comp_def]⟩

/-- A record read binds canonical fields on the wires that its rows name. -/
private theorem fields_seen (modulus : ctx.modulus = Field.modulus)
    {item : Conditional} {s : Slice} {fields : List (String × Ty)}
    (binds : bindsAll item.1 = some fields)
    (compiled : compileFields steps decls Γ item = some s) {after : EvalEnv}
    (ran : advance ctx env state item = .ok (after, next)) (known : Known Γ env)
    (active : _root_.Bool) : Known (s.binds ++ Γ) after ∧
    (∀ e ∈ seenAll fields active after,
      hosted e.ty = Bool.true ∧ (evaluator% canonical) ctx e.ty e.value = Bool.true) ∧
    ((seenAll fields active after).flatMap fun e => readWires e.name e.ty) =
      s.names.map Prod.snd := by
  obtain ⟨gets, rfl, located, new, got, same, symbols, wires⟩ := fields_slice binds compiled
  have kinds : ∀ field ∈ gets.map Read.field, hosted field.2 = Bool.true := by
    intro field inside
    obtain ⟨r, there, rfl⟩ := List.mem_map.mp inside
    exact read_hosted (located r there)
  obtain ⟨log, rfl, names, canon⟩ : ∃ log : List Seen, after = env ++ log.map Seen.entry ∧
      log.map Seen.field = gets.map Read.field ∧
        ∀ e ∈ log, (evaluator% canonical) ctx e.ty e.value = Bool.true := by
    have full (ran : act ctx env state item.1 = .ok (after, next)) :=
      let ⟨log, eq, names, all⟩ := act_fields binds ran
      (⟨log, eq, names, fun e inside => (all e inside).2⟩ : ∃ log : List Seen,
        after = env ++ log.map Seen.entry ∧ log.map Seen.field = gets.map Read.field ∧
          ∀ e ∈ log, (evaluator% canonical) ctx e.ty e.value = Bool.true)
    obtain ⟨effect, condition⟩ := item
    cases condition with
    | none => exact full ((advance_none effect).symm.trans ran)
    | some c =>
      obtain ⟨b, value⟩ := fields_eval binds ran
      cases b with
      | «true» => exact full ((fields_on binds value).symm.trans ran)
      | «false» =>
        cases Except.ok.inj (ran.symm.trans (fields_off binds value kinds))
        refine ⟨blanks (gets.map Read.field), rfl,
          by simp [blanks, List.map_map, Function.comp_def, Seen.field], fun e inside => ?_⟩
        obtain ⟨field, there, rfl⟩ := List.mem_map.mp inside
        obtain ⟨r, listed, rfl⟩ := List.mem_map.mp there
        exact default_canonical modulus (located r listed) (kinds _ there)
  have back := log_back located names canon
  have logged : seenAll (gets.map Read.field) active (env ++ log.map Seen.entry) =
      log.map fun e => { e with active } := by
    have marked := seenAll_new (active := active) known new
      (log := log.map fun e => { e with active })
      (by rw [List.map_map]; exact names)
      (List.forall_mem_map.mpr back) (List.forall_mem_map.mpr fun _ _ => rfl)
    rw [List.map_map] at marked
    exact marked
  refine ⟨symbols ▸ fields_known known (names.trans same.symm), ?_, ?_⟩
  · rw [logged]
    refine List.forall_mem_map.mpr fun e inside => ⟨?_, canon e inside⟩
    exact kinds e.field (names ▸ List.mem_map_of_mem inside)
  · rw [logged, wires, ← names]
    simp [fieldNames, List.flatMap_map, List.map_flatMap, Function.comp_def, Seen.field]

private theorem next_seen (modulus : ctx.modulus = Field.modulus)
    {count : Nat} {item : Conditional} {s : Slice}
    (compiled : compileNext steps decls Γ count item = some s) {after : EvalEnv}
    (ran : advance ctx env state item = .ok (after, next)) (known : Known Γ env)
    (active : _root_.Bool) : Known (s.binds ++ Γ) after ∧
    (∀ e ∈ noted count item.1 active after,
      hosted e.ty = Bool.true ∧ (evaluator% canonical) ctx e.ty e.value = Bool.true) ∧
    ((noted count item.1 active after).flatMap fun e => readWires e.name e.ty) =
      s.names.map Prod.snd := by
  rcases compileNext_some compiled with
    ⟨name, keyTy, key, rfl, compiled⟩ | ⟨_, binds, compiled⟩ | ⟨sup, compiled⟩
  · refine ⟨?_, List.forall_mem_singleton.mpr ⟨rfl, by simp [missing, canonical_eq]⟩, ?_⟩
    · rw [(absent_slice compiled).1]
      cases show after = env from act_absent ((advance_none _).symm.trans ran)
      exact known
    · rw [(absent_slice compiled).2]
      rfl
  · rw [noted_fields binds]
    exact fields_seen modulus binds compiled ran known active
  · rw [noted_seen sup]
    exact item_seen modulus compiled ran known active

private theorem log_seen (modulus : ctx.modulus = Field.modulus)
    {items : List Conditional} {final : Symbols} {slices : List Slice}
    {count : Nat} (compiled : compileItems steps decls count Γ items = some (final, slices))
    (known : Known Γ env)
    (ran : observeFrom ctx count items env state = .ok (last, next, log)) :
    (∀ e ∈ log,
      hosted e.ty = Bool.true ∧ (evaluator% canonical) ctx e.ty e.value = Bool.true) ∧
    (log.flatMap fun e => readWires e.name e.ty) =
      (slices.flatMap Slice.names).map Prod.snd := by
  induction items generalizing count Γ env state log slices with
  | nil => cases ran; cases compiled; exact ⟨nofun, rfl⟩
  | cons item items ih =>
    obtain ⟨s, one_, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨⟨_, ss⟩, rest, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    obtain ⟨after, middle, later, first, more, rfl⟩ := observe_cons.mp ran
    obtain ⟨onward, here, names⟩ := next_seen modulus one_ first known
      (activeIn ctx env item.2)
    obtain ⟨others, tail⟩ := ih rest onward more
    exact ⟨List.forall_mem_append.mpr ⟨here, others⟩, by
      rw [List.flatMap_append, names, tail, List.flatMap_cons, List.map_append]⟩

private theorem readTable_names : ((readTable log).map Prod.fst).Sublist
    (log.flatMap fun e => readWires e.name e.ty) := by
  induction log with
  | nil => exact List.Sublist.refl _
  | cons e log ih =>
    unfold readTable at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append]
    exact List.Sublist.append (zip_sublist _ _) ih

private theorem lookup_of_mem {entries : List (String × Scalar)} {n : String} {v : Scalar}
    (distinct : (entries.map Prod.fst).Nodup) (inside : (n, v) ∈ entries) :
    entries.lookup n = some v := by
  induction entries with
  | nil => cases inside
  | cons e entries ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.lookup_cons]
    rcases List.mem_cons.mp inside with rfl | inside
    · simp
    · have : (n == e.1) = Bool.false :=
        beq_eq_false_iff_ne.mpr fun eq =>
          distinct.1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) inside)
      rw [this]
      exact ih distinct.2 inside

/-- The assigned wires carry every admitted input and every read of the source run. -/
theorem assign_supplies {call : Entrypoint} {p : Parts} {start : EvalEnv}
    (compiled : compileParts steps decls call = some p)
    (accounted : accounts steps call p = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (offered : ∀ input ∈ call.circuit.inputs, Offered ctx env input)
    (known : Known (p.outputs.binds ++ p.inputs.binds) start)
    (ran : observeFrom ctx (opening call) (conditional call) start state = .ok (last, next, log)) :
    let w := assign ctx steps call.circuit.inputs env log
    (∀ step ∈ steps, Defines ctx w step) ∧ Supplied ctx w call.circuit.inputs env ∧
      ∀ e ∈ log, Carried ctx w e.name e.ty e.value := by
  intro w
  obtain ⟨i, inputs, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨k, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨o, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨⟨final, slices⟩, items, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨r, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨arguments, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  simp only [accounts, Bool.and_eq_true, decide_eq_true_eq] at accounted
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, order⟩, _⟩, _⟩, _⟩, distinct⟩, apart⟩ := accounted
  obtain ⟨typed, logNames⟩ := log_seen modulus items known ran
  let table := inputTable call.circuit.inputs env ++ readTable log
  have names : (table.map Prod.fst).Sublist (suppliedNames call slices) := by
    rw [List.map_append]
    exact List.Sublist.append inputTable_names (logNames ▸ readTable_names)
  have unique : (table.map Prod.fst).Nodup := names.nodup distinct
  have carried : ∀ pair ∈ table, w.native pair.1 = pair.2 := by
    intro pair inside
    have untouched := exec_frame (ctx := ctx) (n := pair.1) (supply table) fun step at_ out => by
      have clear := List.all_eq_true.mp (List.all_eq_true.mp apart step at_) _ out
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at clear
      exact clear (names.subset (List.mem_map_of_mem inside))
    refine untouched.native.symm.trans ?_
    change (table.lookup pair.1).getD zero = pair.2
    rw [lookup_of_mem unique inside]
    rfl
  refine ⟨exec_defines order _, fun input inside => ?_, fun e inside => ?_⟩
  · obtain ⟨v, at_, good⟩ := offered input inside
    have kind := inputs_hosted inputs input inside
    refine ⟨v, at_, good, map_of_zip (encode_length _ _ kind good) fun pair found => ?_⟩
    refine carried pair (List.mem_append_left _ (List.mem_flatMap.mpr ⟨input, inside, ?_⟩))
    rw [at_, Option.bind_some, admitted_back kind ((admitted_iff kind).mp good)]
    exact found
  · obtain ⟨kind, canon⟩ := typed e inside
    have good := (admitted_iff kind).mpr canon
    exact ⟨good, map_of_zip (read_length _ kind) fun pair found => carried pair
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, inside, found⟩))⟩

end Noctium.EffectCall
