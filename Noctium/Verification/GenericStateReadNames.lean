import Noctium.Verification.GenericStateReadTypes

namespace Noctium.Verification.GenericStateReadNames
open Backend GenericStateEffectValidation

private theorem bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem lookup_none_fresh (env : TypeEnv) (name : String)
    (absent : env.lookup name = none) : name ∉ env.map Prod.fst := by
  intro member
  obtain ⟨pair, present, same⟩ := List.mem_map.mp member
  have different := List.lookup_eq_none_iff.mp absent pair present
  simp [same] at different

private def readBinding : Effect → Option (String × Ty)
  | .readCell _ destination ty => some (destination, ty)
  | .readMap _ destination _ ty _ => some (destination, ty)
  | _ => none

private theorem forIn_append_shape
    (body : α → TypeEnv → Except ε (ForInStep TypeEnv))
    (binding : α → String × Ty) (values : List α)
    (before after : TypeEnv)
    (actions : ∀ value env step, body value env = .ok step →
      step = .yield (env ++ [binding value]))
    (success : forIn values before body = .ok after) :
    after = before ++ values.map binding := by
  induction values generalizing before with
  | nil =>
    change Except.ok before = .ok after at success
    cases success
    simp
  | cons value rest ih =>
    rw [List.forIn_cons] at success
    cases checked : body value before with
    | error message => simp [checked, bind, Except.bind] at success
    | ok step =>
      have equal := actions value before step checked
      subst step
      simp only [checked, bind, Except.bind] at success
      simpa [List.append_assoc] using ih _ success

/-- Ordered destinations introduced by source state-read effects. -/
def sourceReadNames (effects : List Effect) : List String :=
  (effects.filterMap readBinding).map Prod.fst

private theorem readBinding_head (state : List StateDecl) (effect : Effect)
    (env bindings : TypeEnv) (pair : String × Ty)
    (accepted : Entrypoint.validateEffectBindings stateEffectCaps state effect env = .ok bindings)
    (read : readBinding effect = some pair) :
    bindings.head? = some pair := by
  cases effect <;> simp only [readBinding, Option.some.injEq, reduceCtorEq] at read
  case readCell stateName destination ty =>
    change (Entrypoint.requireState state stateName (.cell ty) >>= fun _ =>
      .ok [(destination, ty)]) = .ok bindings at accepted
    obtain ⟨_, _, result⟩ := bind_ok.mp accepted
    rw [← Except.ok.inj result, ← read]
    rfl
  case readMap stateName destination keyTy valueTy key =>
    change (Entrypoint.requireState state stateName (.map keyTy valueTy) >>= fun _ =>
      key.validate stateEffectCaps env >>= fun _ => .ok [(destination, valueTy)]) =
        .ok bindings at accepted
    obtain ⟨_, _, rest⟩ := bind_ok.mp accepted
    obtain ⟨_, _, result⟩ := bind_ok.mp rest
    rw [← Except.ok.inj result, ← read]
    rfl

/-- Validation appends all effect bindings to the environment. Even when
an effect contributes no selected name, its bindings stay in scope. -/
private theorem loop_fresh (state : List StateDecl) (ep : Entrypoint)
    (items : List (Effect × Nat)) (before after : TypeEnv)
    (accepted : forIn items before (fun item env =>
      Entrypoint.validateEffectStep stateEffectCaps state ep item.1 item.2 env) = .ok after) :
    (sourceReadNames (items.map Prod.fst)).Nodup ∧
      ∀ name ∈ sourceReadNames (items.map Prod.fst), name ∉ before.map Prod.fst := by
  induction items generalizing before with
  | nil => simp [sourceReadNames]
  | cons item rest ih =>
    rw [List.forIn_cons] at accepted
    cases checked : Entrypoint.validateEffectStep stateEffectCaps state ep item.1 item.2 before with
    | error diagnostic => simp [checked, bind, Except.bind] at accepted
    | ok step =>
      obtain ⟨bindings, valid, firstFresh, shape⟩ :=
        Entrypoint.validateEffectStep_succeeded stateEffectCaps state ep item.1 item.2
          before step checked
      subst step
      simp only [checked, bind, Except.bind] at accepted
      obtain ⟨distinct, fresh⟩ := ih _ accepted
      have tailFresh : ∀ name ∈ sourceReadNames (rest.map Prod.fst),
          name ∉ before.map Prod.fst := by
        intro name present previous
        apply fresh name present
        rw [List.map_append]
        exact List.mem_append_left _ previous
      cases read : readBinding item.1 with
      | none =>
        simpa only [sourceReadNames, List.map_cons, List.filterMap_cons, read]
          using And.intro distinct tailFresh
      | some pair =>
        have head := readBinding_head state item.1 before bindings pair valid read
        have unused := lookup_none_fresh before pair.1 (firstFresh pair head)
        have absent : pair.1 ∉ sourceReadNames (rest.map Prod.fst) := by
          intro member
          apply fresh pair.1 member
          rw [List.map_append]
          exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_head? head))
        simp only [List.map_cons, sourceReadNames, List.filterMap_cons, read, List.nodup_cons,
          List.mem_cons]
        refine ⟨⟨absent, distinct⟩, ?_⟩
        intro name member
        rcases member with rfl | later
        · exact unused
        · exact tailFresh name later

/-- The actual source validator rejects duplicate read destinations and reads
which shadow any original circuit input or computed output binding. -/
theorem lower_source_read_names (state : List StateDecl) (ep : Entrypoint)
    (plan : Impact.Plan) (accepted : Impact.lower state ep = .ok plan) :
    (sourceReadNames ep.effects).Nodup ∧
      ∀ name ∈ sourceReadNames ep.effects,
        name ∉ ep.circuit.inputs.map (·.name) ++ ep.circuit.outputs.map (·.name) := by
  have source := GenericStateAdmission.lower_source_validated state ep plan accepted
  unfold Entrypoint.validate at source
  obtain ⟨env, prefixAccepted, rest⟩ := bind_ok.mp source
  obtain ⟨final, loop, _⟩ := bind_ok.mp rest
  have fresh := loop_fresh state ep ep.effects.zipIdx env final loop
  rw [List.zipIdx_map_fst] at fresh
  unfold Entrypoint.validateEffectPrefix at prefixAccepted
  obtain ⟨_, _, outputsChecked⟩ := bind_ok.mp prefixAccepted
  have outputEnv := forIn_append_shape (Entrypoint.validateOutputStep ep)
    (fun output : Output => (output.name, output.ty)) ep.circuit.outputs
    (ep.circuit.inputs.map (fun input : Input => (input.name, input.ty))) env
    (Entrypoint.validateOutputStep_succeeded ep) outputsChecked
  refine ⟨fresh.1, ?_⟩
  intro name member
  simpa only [outputEnv, List.map_append, List.map_map, Function.comp_def]
    using fresh.2 name member

end Noctium.Verification.GenericStateReadNames
