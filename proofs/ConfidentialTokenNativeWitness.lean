import proofs.ConfidentialTokenNativeCall

/-! The wires of a source call. Inputs and ledger reads fill the transcript wires. Every
other wire is computed by the decoded rows in order. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)

/-- The declared input wires with their transcript values. -/
def inputTable (inputs : List Input) (env : EvalEnv) : List (String × Scalar) :=
  inputs.flatMap fun input => match (env.lookup input.name).bind (·.as input.ty) with
    | some v => (inputWires input.name input.visibility input.ty).zip
        (encode input.visibility input.ty v)
    | none => []

/-- The ledger read wires with the values that the source observed. -/
def readTable (log : List Event) : List (String × Scalar) :=
  log.flatMap fun e => e.values.map fun v => ("%input_" ++ v.1, wireOf v.2)

/-- The transcript wires, before any row is computed. -/
def supply (table : List (String × Scalar)) : Witness where
  native n := (table.lookup n).getD zero
  point _ := (0, 1)
  exponent _ := ⟨0, by decide⟩
  digest _ := []

/-- The witness of a source call. -/
def assign (ctx : EvalContext) (steps : List Step) (inputs : List Input) (env : EvalEnv)
    (log : List Event) : Witness :=
  exec ctx steps (supply (inputTable inputs env ++ readTable log))

/-- A typed input that the native transcript admits. -/
def Offered (ctx : EvalContext) (env : EvalEnv) (input : Input) : Prop :=
  ∃ v, env.lookup input.name = some (Value.pack input.ty v) ∧ Admitted ctx input.ty v

variable {ctx : EvalContext} {steps : List Step} {Γ : Symbols} {env last : EvalEnv}
  {state next : LedgerState} {log : List Event} {inputs : List Input}

private theorem encode_length {ty : Ty} {v : ty.Denote} (name : String)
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

private theorem bound_names (effect : Effect) (after : EvalEnv) :
    ((bound_values effect after).map Prod.fst).Sublist (newNames effect) := by
  unfold bound_values
  induction newNames effect with
  | nil => exact List.Sublist.refl _
  | cons n names ih =>
    rw [List.filterMap_cons]
    cases after.lookup n with
    | none => exact ih.cons n
    | some v => exact ih.cons_cons n

/-- The observed names are declared by the effects, in order. -/
private theorem log_names {items : List (Effect × Option (Expr .bool))}
    (ran : observe ctx items env state = .ok (last, next, log)) :
    (log.flatMap fun e => e.values.map Prod.fst).Sublist
      (items.flatMap fun item => newNames item.1) := by
  induction items generalizing env state log with
  | nil => cases ran; exact List.Sublist.refl _
  | cons item items ih =>
    obtain ⟨after, middle, later, _, rest, rfl⟩ := observe_cons.mp ran
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.Sublist.append (bound_names _ _) (ih rest)

private theorem read_names {items : List (Effect × Option (Expr .bool))}
    {reads : List (Option String × String)} (found : readNames steps Γ items = some reads) :
    reads.map Prod.snd =
      (items.flatMap fun item => newNames item.1).map ("%input_" ++ ·) := by
  induction items generalizing Γ reads with
  | nil => cases found; rfl
  | cons item items ih =>
    obtain ⟨p, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨g, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨others, two, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    rw [List.map_append, ih two, List.flatMap_cons, List.map_append, ← compile_names one,
      List.map_map, List.map_map]
    rfl

private theorem readTable_names :
    (readTable log).map Prod.fst =
      (log.flatMap fun e => e.values.map Prod.fst).map ("%input_" ++ ·) := by
  unfold readTable
  rw [List.map_flatMap, List.map_flatMap]
  simp only [List.map_map, Function.comp_def]

/-- The assigned wires carry every admitted input and every observed read. -/
theorem assign_supplies {call : Entrypoint} {c : Compiled} {start : EvalEnv}
    (compiled : compileEntry steps call = some c)
    (offered : ∀ input ∈ call.circuit.inputs, Offered ctx env input)
    (ran : observe ctx (guarded call) start state = .ok (last, next, log)) :
    let w := assign ctx steps call.circuit.inputs env log
    (∀ step ∈ steps, Defines ctx w step) ∧ Supplied ctx w call.circuit.inputs env ∧
      ∀ e ∈ log, ∀ v ∈ e.values, Wired w v.1 v.2 := by
  intro w
  obtain ⟨i, k, o, e, r, reads, parts⟩ := compile_parts compiled
  let table := inputTable call.circuit.inputs env ++ readTable log
  have names : (table.map Prod.fst).Sublist (call.circuit.inputs.flatMap
      (fun i => inputWires i.name i.visibility i.ty) ++ reads.map Prod.snd) := by
    rw [List.map_append, readTable_names, read_names parts.names]
    exact List.Sublist.append inputTable_names ((log_names ran).map _)
  have distinct : (table.map Prod.fst).Nodup := names.nodup parts.supplied.1
  have carried : ∀ pair ∈ table, w.native pair.1 = pair.2 := by
    intro pair inside
    have untouched := exec_frame (ctx := ctx) (n := pair.1) (supply table) fun step at_ out =>
      parts.supplied.2 step at_ _ out (names.subset (List.mem_map_of_mem inside))
    refine untouched.native.symm.trans ?_
    change (table.lookup pair.1).getD zero = pair.2
    rw [lookup_of_mem distinct inside]
    rfl
  refine ⟨exec_defines parts.order _, fun input inside => ?_, fun e inside v value => ?_⟩
  · obtain ⟨v, at_, good⟩ := offered input inside
    have kind := (inputs_known parts.inputs input inside).1
    refine ⟨v, at_, good, map_of_zip (encode_length _ _ kind good) fun pair found => ?_⟩
    refine carried pair (List.mem_append_left _ (List.mem_flatMap.mpr ⟨input, inside, ?_⟩))
    rw [at_, Option.bind_some, admitted_back kind good]
    exact found
  · exact carried ("%input_" ++ v.1, wireOf v.2) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨e, inside, List.mem_map_of_mem value⟩))

end OpenZeppelinPort.ConfidentialTokenNative
