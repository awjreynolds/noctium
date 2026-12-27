import proofs.ConfidentialTokenNativeWrites

/-! Source effects with activity guards run exactly when their circuit rows accept and
their plan items run. The proof follows the compiled effects in order. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution (evaluate)
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenBurnFrom.NativeEscrow (start)

/-- The names that an effect binds, in declaration order. -/
def newNames : Effect → List String
  | .readCell _ d _ | .memberPath _ d _ | .counterRead _ d _ => [d]
  | .readCompositePath _ _ _ _ destinations => destinations.map Prod.fst
  | _ => []

/-- One effect of a source run, with the values that it bound. -/
structure Event where
  active : _root_.Bool
  effect : Effect
  values : EvalEnv

/-- The ledger cells that the machine observes for an event. -/
def Event.cells (e : Event) : List Cell :=
  if e.active then ConfidentialTokenNative.cells e.effect (e.values.map Prod.snd) else []

/-- The public transcript values of an event. An inactive read supplies none. -/
def Event.tape (e : Event) : List Scalar :=
  if e.active then e.values.map (wireOf ∘ Prod.snd) else []

/-- One step of the source interpreter. -/
abbrev advance (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (effect : Effect)
    (guard : Option (Expr .bool)) : Except String (EvalEnv × LedgerState) :=
  (mint_semantics_helper% runGuardedEffectStep) ctx env state effect guard

def activity (ctx : EvalContext) (env : EvalEnv) : Option (Expr .bool) → Except String _root_.Bool
  | none => .ok Bool.true
  | some condition => condition.eval ctx env

/-- Whether an effect runs. A guard that fails to evaluate stops the interpreter. -/
def isActive (ctx : EvalContext) (env : EvalEnv) (guard : Option (Expr .bool)) : _root_.Bool :=
  (activity ctx env guard).toOption.getD Bool.false

/-- Run the source interpreter step by step and record each event. -/
def observe (ctx : EvalContext) : List (Effect × Option (Expr .bool)) → EvalEnv → LedgerState →
    Except String (EvalEnv × LedgerState × List Event)
  | [], env, state => .ok (env, state, [])
  | (effect, guard) :: rest, env, state => do
    let (after, next) ← advance ctx env state effect guard
    let values := (newNames effect).filterMap fun n => (after.lookup n).map (n, ·)
    let (last, final, log) ← observe ctx rest after next
    return (last, final, ⟨isActive ctx env guard, effect, values⟩ :: log)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step} {Γ : Symbols}
  {env host : EvalEnv} {state : LedgerState} {xs : Ledger} {reads : List Cell}

theorem advance_active {effect : Effect} :
    advance ctx env state effect none = act ctx env state effect :=
  (mint_semantics_helper% runGuardedEffectStep_unguarded) ctx env state effect

/-- The compiled step ran on both sides. -/
def StepRan (ctx : EvalContext) (hash : Hash) (w : Witness) (host : EvalEnv) (p : Piece)
    (effect : Effect) (guard : Option (Expr .bool)) (env : EvalEnv) (state : LedgerState)
    (xs : Ledger) (reads : List Cell) : Prop :=
  ∃ active new state' xs', activity ctx env guard = .ok active ∧
    (advance ctx env state effect guard = .ok (new ++ env, state') ∨
      advance ctx env state effect guard = .ok (env ++ new, state')) ∧
    encodeState state' = some xs' ∧ New ctx w p.binds new ∧
    (∀ step ∈ p.rows, Holds ctx hash w step) ∧
    (∀ a ∈ p.bits, a.read w.native = zero ∨ a.read w.native = one) ∧
    (∀ t ∈ p.tests, t.passes ctx host = Bool.true) ∧
    runItems ctx host p.items (start xs reads) =
      some (start xs' (reads ++ Event.cells ⟨active, effect, new⟩))

/-- The compiled step ran on at least one side. -/
def StepTried (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Step)
    (host : EvalEnv) (p : Piece) (effect : Effect) (guard : Option (Expr .bool)) (env : EvalEnv)
    (state : LedgerState) (xs : Ledger) (reads : List Cell) : Prop :=
  ((∀ step ∈ steps, Holds ctx hash w step) ∧
    ∃ m, runItems ctx host p.items (start xs reads) = some m) ∨
  (Coordinates ctx ∧ ∃ env' state', advance ctx env state effect guard = .ok (env', state') ∧
    ∀ b ∈ p.binds, ∀ v, env'.lookup b.1 = some v → Wired w b.1 v)

private theorem require_ran {condition : Expr .bool} {p : Piece}
    (compiled : compile steps Γ (.require condition, none) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : StepTried ctx hash w steps host p (.require condition) none env state xs reads) :
    StepRan ctx hash w host p (.require condition) none env state xs reads := by
  obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨rep, rows, bits⟩ := f
  cases rep <;> try contradiction
  rename_i a
  obtain ⟨_, asserted, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨names, inScope, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨t, tested, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  have asserted : instr (.assert a) ∈ steps := by simpa [guard] using asserted
  have run : advance ctx env state (.require condition) none = (do
      if !(← condition.eval ctx env) then throw "state transition guard failed"
      pure (env, state)) := by
    rw [advance_active]
    unfold act
    mint_unfold_semantics runGuardedActiveEffect
    rfl
  have good : Good ctx hash w steps (condition.eval ctx env) := by
    refine tried.imp And.left fun ⟨law, _, _, ran, _⟩ => ⟨law, ?_⟩
    rw [run] at ran
    cases value : condition.eval ctx env with
    | error _ => rw [value] at ran; cases ran
    | ok v => exact ⟨v, rfl⟩
  obtain ⟨v, value, is, fine⟩ := locate_sound ready.modulus ready.defined located ready.bound good
  have yes : v = Bool.true := by
    rcases tried with ⟨all, _⟩ | ⟨_, _, _, ran, _⟩
    · have := all _ asserted
      change a.read w.native ≠ zero at this
      cases v with
      | «true» => rfl
      | «false» => exact absurd is this
    · rw [run, value] at ran
      cases v with
      | «true» => rfl
      | «false» => cases ran
  subst yes
  refine ⟨Bool.true, [], state, xs, rfl, .inl ?_, ready.encoded, trivial,
    List.forall_mem_cons.mpr ⟨?_, fine.rows⟩, List.forall_mem_cons.mpr ⟨.inr is, fine.bits⟩,
    ?_, ?_⟩
  · rw [run, value]; rfl
  · change a.read w.native ≠ zero
    rw [show a.read w.native = one from is]
    exact zero_ne_one.symm
  · simp only [List.mem_singleton, forall_eq]
    exact test_sound ready.modulus _ _ tested (scope_same inScope ready.bound ready.hosts) value
  · simp [runItems, Event.cells, cells]

/-! ### Activity guards -/

private theorem default_bindings {destinations : List (String × Ty)}
    (native : ∀ d ∈ destinations, d.2 = .native) :
    (mint_semantics_helper% defaultBindings) destinations =
      .ok (destinations.map fun d => (d.1, .native 0)) := by
  mint_unfold_semantics defaultBindings
  induction destinations with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨here, others⟩ := List.forall_mem_cons.mp native
    obtain ⟨name, ty⟩ := d
    cases here
    rw [List.mapM_cons, ih others]
    rfl

theorem guard_true {p : Prop} [Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by simpa [guard] using h

/-- The names, types and rows of each compiled effect. -/
private theorem piece_binds {effect : Effect} {p : Piece}
    (compiled : effectPiece steps Γ effect = some p) :
    p.binds.map Prod.fst = newNames effect ∧ match effect with
      | .readCell _ d ty =>
        (ty = .bool ∧ ∃ f, locateInput steps d .«public» .bool = some f ∧
          p.binds = [(d, (.bool, f.rep))] ∧ p.rows = f.rows ∧ p.bits = f.bits) ∨
        ∃ maximum rep, ty = .uint maximum ∧ p.binds = [(d, (.uint maximum, rep))]
      | .memberPath _ d _ => ∃ f, locateInput steps d .«public» .bool = some f ∧
        p.binds = [(d, (.bool, f.rep))] ∧ p.rows = f.rows ∧ p.bits = f.bits
      | .counterRead _ d _ => ∃ rep, p.binds = [(d, (.uint (2 ^ 64 - 1), rep))]
      | .readCompositePath _ _ _ _ destinations =>
        p.binds = recordBinds destinations ∧ (∀ d ∈ destinations, d.2 = .native) ∧
          p.rows = [] ∧ p.bits = []
      | .writeCell .. => p.binds = []
      | _ => p.binds = [] ∧ p.rows = [] ∧ p.bits = [] := by
  unfold effectPiece at compiled
  split at compiled <;> try contradiction
  case h_1 =>
    obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    exact ⟨rfl, .inl ⟨rfl, f, located, rfl, rfl, rfl⟩⟩
  case h_12 =>
    obtain ⟨_, same, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨f, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    exact ⟨rfl, .inr ⟨_, f.rep, rfl, by rw [guard_true same]⟩⟩
  case h_13 =>
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    exact ⟨rfl, rfl⟩
  all_goals obtain ⟨⟨_, _, content⟩, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  case h_3 =>
    cases content <;> try contradiction
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    exact ⟨List.map_map, rfl, (guard_true checked).2.2.2, rfl, rfl⟩
  case h_8 | h_9 | h_10 =>
    (try cases content) <;> try contradiction
    all_goals
      obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      cases compiled
      exact ⟨rfl, rfl, rfl, rfl⟩
  case h_2 | h_7 =>
    (try cases content) <;> try contradiction
    all_goals
      obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      obtain ⟨_, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      cases compiled
      first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact ⟨rfl, _, located, rfl, rfl, rfl⟩
  all_goals
    (try cases content) <;> try contradiction
    all_goals
      obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      cases compiled
      first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact ⟨rfl, _, rfl⟩

/-- The value that an inactive read leaves. -/
def idle : Ty → Value
  | .bool => .bool Bool.false
  | _ => .native 0

abbrev idles (binds : Symbols) : EvalEnv := binds.map fun b => (b.1, idle b.2.1)

/-- The source reads an activity guard before the effect. -/
private theorem advance_guard {effect : Effect} {condition : Expr .bool} {p : Piece}
    (compiled : effectPiece steps Γ effect = some p)
    (kinds : ∀ b ∈ p.binds, b.2.1 = .native ∨ b.2.1 = .bool) :
    ∃ after, (after = idles p.binds ++ env ∨ after = env ++ idles p.binds) ∧
      advance ctx env state effect (some condition) =
        (condition.eval ctx env >>= fun active => if active then act ctx env state effect
          else .ok (after, state)) := by
  have active {effect : Effect} :
      (Except.bind (act ctx env state effect) fun (after, next) => .ok (after, next)) =
        act ctx env state effect := by
    cases act ctx env state effect <;> rfl
  have shape := (piece_binds compiled).2
  unfold effectPiece at compiled
  split at compiled <;> try contradiction
  all_goals
    dsimp only at shape
    first
    | (refine ⟨env, .inr (by rw [shape.1]; exact (List.append_nil _).symm), ?_⟩)
    | (refine ⟨env, .inr (by rw [shape]; exact (List.append_nil _).symm), ?_⟩)
    | (rcases shape with ⟨type_, _⟩ | ⟨_, _, _, shape⟩
       · cases type_
       · rw [shape] at kinds; simp at kinds)
    | (rcases shape with ⟨_, f, _, shape, _⟩ | ⟨_, _, type_, _⟩
       rotate_left
       · cases type_
       refine ⟨_, .inl rfl, ?_⟩
       rw [shape])
    | (obtain ⟨f, _, shape, _⟩ := shape
       refine ⟨_, .inl rfl, ?_⟩
       rw [shape])
    | (obtain ⟨_, shape⟩ := shape; rw [shape] at kinds; simp at kinds)
    | (refine ⟨_, .inr rfl, ?_⟩)
  all_goals
    unfold advance
    mint_unfold_semantics runGuardedEffectStep
    dsimp only [Option.isSome_some] at shape ⊢
    cases condition.eval ctx env with
    | error _ => rfl
    | ok on => cases on with
      | «true» => exact active
      | «false» =>
        clear active compiled
        first
        | rfl
        | (rw [shape.1]
           unfold idles
           rw [List.map_map]
           simp only [default_bindings shape.2.1, Bind.bind, Except.bind]
           rfl)

/-- An inactive guarded read is forced to zero, and its rows accept. -/
private theorem zero_rows (defined : ∀ step ∈ steps, Defines ctx w step) {g : Operand}
    {x : String} {rows : List Step} (found : zeroRows steps g x = some rows)
    {active : _root_.Bool} (is : g.read w.native = bit active)
    (tried : (∀ step ∈ steps, Holds ctx hash w step) ∨
      (active = Bool.false → w.native x = zero)) :
    (active = Bool.false → w.native x = zero) ∧ ∀ step ∈ rows, Holds ctx hash w step := by
  obtain ⟨s, one_, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨t, two_, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, checked, found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  have asserted := guard_true checked
  have picked : w.native s = if g.read w.native = one then w.native x else zero :=
    defined _ (wire_mem one_) (s, .native _) (List.mem_singleton.mpr rfl)
  have equal : w.native t = bit (decide (w.native x = w.native s)) :=
    defined _ (wire_mem two_) (t, .native _) (List.mem_singleton.mpr rfl)
  have forced : active = Bool.false → w.native x = zero := by
    intro off
    rcases tried with all | given
    · have := all _ asserted
      change w.native t ≠ zero at this
      by_cases same : w.native x = w.native s
      · rw [same, picked, is, off]
        rfl
      · rw [equal, decide_eq_false same] at this
        exact absurd rfl this
    · exact given off
  refine ⟨forced, List.forall_mem_singleton.mpr ?_⟩
  change w.native t ≠ zero
  have same : w.native x = w.native s := by
    rw [picked, is]
    cases active with
    | «true» => rfl
    | «false» => exact forced rfl
  rw [equal, decide_eq_true same]
  exact zero_ne_one.symm

private theorem guarded_items {items : List Item} {t : ConfidentialTokenMintImpactPlan.Term}
    {active : _root_.Bool} (plain : ∀ item ∈ items, item.guard = none)
    (value : evaluate ctx host t = some (.bool active)) (m : Machine) :
    runItems ctx host (items.map fun item => { item with guard := some t }) m =
      if active then runItems ctx host items m else some m := by
  induction items generalizing m with
  | nil => cases active <;> rfl
  | cons item items ih =>
    obtain ⟨here, others⟩ := List.forall_mem_cons.mp plain
    obtain ⟨_, o⟩ := item
    cases here
    unfold runItems at ih ⊢
    rw [List.map_cons, List.foldlM_cons, List.foldlM_cons]
    have first : runItem ctx host m ⟨some t, o⟩ =
        if active then runItem ctx host m ⟨none, o⟩ else some m := by
      simp only [runItem, value]
    rw [first]
    cases active
    · exact ih others m
    · simp only [ite_true]
      cases runItem ctx host m ⟨none, o⟩ with
      | none => rfl
      | some m => exact ih others m

private theorem idle_new {binds : Symbols}
    (kinds : ∀ b ∈ binds, b.2.1 = .native ∨ b.2.1 = .bool)
    (shape : ∀ b ∈ binds, b.2.2 = .field (.reference ("%input_" ++ b.1)))
    (forced : ∀ b ∈ binds, w.native ("%input_" ++ b.1) = zero) :
    New ctx w binds (idles binds) := by
  induction binds with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨kind, others⟩ := List.forall_mem_cons.mp kinds
    obtain ⟨shape, shapes⟩ := List.forall_mem_cons.mp shape
    obtain ⟨zero_, zeros⟩ := List.forall_mem_cons.mp forced
    obtain ⟨name, ty, rep⟩ := b
    change rep = .field (.reference ("%input_" ++ name)) at shape
    subst shape
    rcases kind with kind | kind <;> cases kind
    · refine ⟨⟨rfl, zero_, 0, rfl, ?_⟩, ih others shapes zeros⟩
      change (w.native ("%input_" ++ name)).val = 0
      rw [show w.native ("%input_" ++ name) = zero from zero_]
      rfl
    · exact ⟨⟨rfl, zero_, Bool.false, rfl, zero_⟩, ih others shapes zeros⟩

private theorem idles_lookup {binds : Symbols} {b : String × (Ty × Rep)}
    (distinct : (binds.map Prod.fst).Nodup) (inside : b ∈ binds) :
    (idles binds).lookup b.1 = some (idle b.2.1) := by
  induction binds with
  | nil => cases inside
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    unfold idles at ih ⊢
    rw [List.map_cons, List.lookup_cons]
    rcases List.mem_cons.mp inside with rfl | inside
    · simp
    · rw [beq_eq_false_iff_ne.mpr]
      · exact ih distinct.2 inside
      · exact fun eq => distinct.1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) inside)

/-- A read that can be inactive has one wire, and its rows accept a zero there. -/
private theorem idle_shape {effect : Effect} {p : Piece}
    (compiled : effectPiece steps Γ effect = some p)
    (kinds : ∀ b ∈ p.binds, b.2.1 = .native ∨ b.2.1 = .bool)
    (bare_ : p.binds = [] → p.rows = [] ∧ p.bits = []) :
    (∀ b ∈ p.binds, b.2.2 = .field (.reference ("%input_" ++ b.1))) ∧
      ((∀ b ∈ p.binds, w.native ("%input_" ++ b.1) = zero) →
        (∀ step ∈ p.rows, Holds ctx hash w step) ∧
          ∀ a ∈ p.bits, a.read w.native = zero ∨ a.read w.native = one) := by
  have flag {d : String} {f : Found} (located : locateInput steps d .«public» .bool = some f)
      (binds : p.binds = [(d, (.bool, f.rep))]) (rows : p.rows = f.rows)
      (bits : p.bits = f.bits) :
      (∀ b ∈ p.binds, b.2.2 = .field (.reference ("%input_" ++ b.1))) ∧
        ((∀ b ∈ p.binds, w.native ("%input_" ++ b.1) = zero) →
          (∀ step ∈ p.rows, Holds ctx hash w step) ∧
            ∀ a ∈ p.bits, a.read w.native = zero ∨ a.read w.native = one) := by
    obtain ⟨_, _, located⟩ := Option.bind_eq_some_iff.mp located
    cases located
    rw [binds, rows, bits]
    refine ⟨List.forall_mem_singleton.mpr rfl, fun off => ?_⟩
    have off := List.forall_mem_singleton.mp off
    exact ⟨List.forall_mem_singleton.mpr (.inl off), List.forall_mem_singleton.mpr (.inl off)⟩
  have shape := (piece_binds compiled).2
  split at shape
  · rcases shape with ⟨_, _, located, binds, rows, bits⟩ | ⟨_, _, _, shape⟩
    · exact flag located binds rows bits
    · rw [shape] at kinds
      simp at kinds
  · obtain ⟨_, located, binds, rows, bits⟩ := shape
    exact flag located binds rows bits
  · obtain ⟨_, shape⟩ := shape
    rw [shape] at kinds
    simp at kinds
  · rw [shape.1, shape.2.2.1, shape.2.2.2]
    refine ⟨fun b inside => ?_, by simp⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside
    rfl
  · rw [shape, (bare_ shape).1, (bare_ shape).2]
    simp
  · rw [shape.1, shape.2.1, shape.2.2]
    simp

private theorem mapM_source {α β : Type} {f : α → Option β} {sources : List α} {targets : List β}
    (found : sources.mapM f = some targets) : ∀ b ∈ targets, ∃ a ∈ sources, f a = some b := by
  induction sources generalizing targets with
  | nil => cases found; simp
  | cons a sources ih =>
    rw [List.mapM_cons] at found
    obtain ⟨b, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest, two, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    refine List.forall_mem_cons.mpr ⟨⟨a, List.mem_cons_self, one⟩, fun c inside => ?_⟩
    obtain ⟨x, kept, eq⟩ := ih two c inside
    exact ⟨x, List.mem_cons_of_mem _ kept, eq⟩

private theorem mapM_target {α β : Type} {f : α → Option β} {sources : List α} {targets : List β}
    (found : sources.mapM f = some targets) : ∀ a ∈ sources, ∃ b ∈ targets, f a = some b := by
  induction sources generalizing targets with
  | nil => simp
  | cons a sources ih =>
    rw [List.mapM_cons] at found
    obtain ⟨b, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest, two, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    refine List.forall_mem_cons.mpr ⟨⟨b, List.mem_cons_self, one⟩, fun c inside => ?_⟩
    obtain ⟨x, kept, eq⟩ := ih two c inside
    exact ⟨x, List.mem_cons_of_mem _ kept, eq⟩

private theorem guarded_ran {effect : Effect} {condition : Expr .bool} {p : Piece}
    (compiled : compile steps Γ (effect, some condition) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : StepTried ctx hash w steps host p effect (some condition) env state xs reads) :
    StepRan ctx hash w host p effect (some condition) env state xs reads := by
  replace compiled : (do
      let f ← locate steps fuel Γ condition
      let .field g := f.rep | none
      let t ← termOf (← scope Γ) condition
      let p ← effectPiece steps Γ effect
      guard (p.tests = [] ∧ (∀ b ∈ p.binds, b.2.1 = .native ∨ b.2.1 = .bool) ∧
        (∀ item ∈ p.items, item.guard = none) ∧ (p.binds = [] → p.rows = [] ∧ p.bits = []))
      let zeros ← p.binds.mapM fun b => zeroRows steps g ("%input_" ++ b.1)
      return { p with
        items := p.items.map fun item => { item with guard := some t }
        rows := f.rows ++ (p.rows ++ zeros.flatten)
        bits := g :: (f.bits ++ p.bits) }) = some p := by
    cases effect <;> exact compiled
  obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨rep, rows, bits⟩ := f
  cases rep <;> try contradiction
  rename_i g
  obtain ⟨names, inScope, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨t, term, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨q, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨zeros, zeroed, compiled⟩ := Option.bind_eq_some_iff.mp compiled
  cases compiled
  obtain ⟨noTests, kinds, plain, bare_⟩ := guard_true checked
  obtain ⟨after, idled, run⟩ := advance_guard (condition := condition) (ctx := ctx) (env := env)
    (state := state) piece kinds
  obtain ⟨shaped, quiet⟩ := idle_shape (ctx := ctx) (hash := hash) (w := w) piece kinds bare_
  have good : Good ctx hash w steps (condition.eval ctx env) := by
    refine tried.imp And.left fun ⟨law, _, _, ran, _⟩ => ⟨law, ?_⟩
    rw [run] at ran
    cases value : condition.eval ctx env with
    | error _ => rw [value] at ran; cases ran
    | ok v => exact ⟨v, rfl⟩
  obtain ⟨active, value, is, fine⟩ :=
    locate_sound ready.modulus ready.defined located ready.bound good
  have term_ := (term_sound ready.modulus _ _ term
    (scope_same inScope ready.bound ready.hosts) value).1
  have items := guarded_items plain term_ (start xs reads)
  rw [value] at run
  have forced : ∀ b ∈ q.binds, active = Bool.false → w.native ("%input_" ++ b.1) = zero := by
    intro b inside off
    obtain ⟨rows, _, found⟩ := mapM_target zeroed b inside
    refine (zero_rows (hash := hash) ready.defined found is (tried.imp And.left ?_)).1 off
    rintro ⟨_, env', state', ran, wired⟩ rfl
    rw [run] at ran
    cases ran
    have wire := wired b inside (idle b.2.1) (by
      rcases idled with rfl | rfl <;>
        simp [List.lookup_append, ready.fresh b inside, idles_lookup ready.distinct inside])
    rcases kinds b inside with kind | kind <;> rw [kind] at wire <;> exact wire
  have zerosHold : ∀ step ∈ zeros.flatten, Holds ctx hash w step := by
    intro step inside
    obtain ⟨zero_, one_, inside⟩ := List.mem_flatten.mp inside
    obtain ⟨b, bound, found⟩ := mapM_source zeroed _ one_
    exact (zero_rows ready.defined found is (.inr (forced b bound))).2 _ inside
  have gate : g.read w.native = zero ∨ g.read w.native = one := by
    rw [show g.read w.native = bit active from is]
    cases active
    · exact .inl rfl
    · exact .inr rfl
  have testsHold : ∀ t ∈ q.tests, t.passes ctx host = Bool.true := by simp [noTests]
  cases active with
  | «false» =>
    obtain ⟨own, flags⟩ := quiet fun b inside => forced b inside rfl
    refine ⟨Bool.false, idles q.binds, state, xs, value, ?_, ready.encoded,
      idle_new kinds shaped (fun b inside => forced b inside rfl),
      List.forall_mem_append.mpr ⟨fine.rows, List.forall_mem_append.mpr ⟨own, zerosHold⟩⟩,
      List.forall_mem_cons.mpr ⟨gate, List.forall_mem_append.mpr ⟨fine.bits, flags⟩⟩, testsHold,
      by rw [items]; simp [Event.cells]⟩
    rcases idled with rfl | rfl
    · exact .inl run
    · exact .inr run
  | «true» =>
    have run : advance ctx env state effect (some condition) = act ctx env state effect := run
    obtain ⟨new, state', xs', ran, encoded, fresh, own, flags, moved⟩ :=
      effect_ran (hash := hash) (reads := reads) piece ready (tried.imp
        (fun ⟨all, m, ran⟩ => ⟨all, m, items.symm.trans ran⟩)
        fun ⟨law, env', state', ran, wired⟩ =>
          ⟨law, env', state', run.symm.trans ran, wired⟩)
    rw [← run] at ran
    exact ⟨Bool.true, new, state', xs', value, ran, encoded, fresh,
      List.forall_mem_append.mpr ⟨fine.rows, List.forall_mem_append.mpr ⟨own, zerosHold⟩⟩,
      List.forall_mem_cons.mpr ⟨gate, List.forall_mem_append.mpr ⟨fine.bits, flags⟩⟩, testsHold,
      items.trans moved⟩

/-- Every compiled step runs on both sides once it runs on one. -/
private theorem step_ran {effect : Effect} {guard : Option (Expr .bool)} {p : Piece}
    (compiled : compile steps Γ (effect, guard) = some p)
    (ready : Ready ctx w steps host Γ p.binds env state xs)
    (tried : StepTried ctx hash w steps host p effect guard env state xs reads) :
    StepRan ctx hash w host p effect guard env state xs reads := by
  cases guard with
  | some condition => exact guarded_ran compiled ready tried
  | none =>
    by_cases required : ∃ condition, effect = .require condition
    · obtain ⟨condition, rfl⟩ := required
      exact require_ran compiled ready tried
    replace compiled : (do
        let p ← effectPiece steps Γ effect
        guard (p.tests = [])
        return p) = some p := by
      cases effect <;> first | exact compiled | exact absurd ⟨_, rfl⟩ required
    obtain ⟨q, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    have noTests := guard_true checked
    obtain ⟨new, state', xs', ran, encoded, fresh, rows, bits, moved⟩ :=
      effect_ran (hash := hash) (reads := reads) piece ready (tried.imp id
        fun ⟨law, env', state', ran, wired⟩ =>
          ⟨law, env', state', advance_active.symm.trans ran, wired⟩)
    rw [← advance_active] at ran
    exact ⟨Bool.true, new, state', xs', rfl, ran, encoded, fresh, rows, bits, by simp [noTests],
      moved⟩

/-! ### All effects in order -/

theorem compile_names {effect : Effect} {guard : Option (Expr .bool)} {p : Piece}
    (compiled : compile steps Γ (effect, guard) = some p) :
    p.binds.map Prod.fst = newNames effect := by
  unfold compile at compiled
  split at compiled
  · rename_i eq
    cases eq
    obtain ⟨f, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    split at compiled <;> try contradiction
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    rfl
  · rename_i eq
    cases eq
    obtain ⟨q, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    exact (piece_binds piece).1
  · rename_i eq
    cases eq
    obtain ⟨f, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    split at compiled <;> try contradiction
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨q, piece, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    exact (piece_binds piece).1

private theorem new_lookup {binds : Symbols} {new : EvalEnv} (fresh : New ctx w binds new)
    (n : String) : match binds.lookup n with
      | some (ty, rep) => ∃ v, new.lookup n = some (Value.pack ty v) ∧ rep.Is ctx w ty v
      | none => new.lookup n = none := by
  induction binds generalizing new with
  | nil => cases new <;> first | rfl | contradiction
  | cons b bs ih =>
    cases new with
    | nil => contradiction
    | cons item new =>
      obtain ⟨⟨same, _, v, value, is⟩, rest⟩ := fresh
      obtain ⟨m, x⟩ := item
      cases same
      cases value
      rw [List.lookup_cons, List.lookup_cons]
      cases n == b.1 with
      | «true» => exact ⟨v, rfl, is⟩
      | «false» => exact ih rest

private theorem new_values {binds : Symbols} {new : EvalEnv} (fresh : New ctx w binds new)
    (distinct : (binds.map Prod.fst).Nodup) {f : String → Option Value}
    (same : ∀ n ∈ binds.map Prod.fst, f n = new.lookup n) :
    (binds.map Prod.fst).filterMap (fun n => (f n).map (n, ·)) = new := by
  induction binds generalizing new with
  | nil => cases new <;> first | rfl | contradiction
  | cons b bs ih =>
    cases new with
    | nil => contradiction
    | cons item new =>
      obtain ⟨⟨eq, _⟩, rest⟩ := fresh
      obtain ⟨m, x⟩ := item
      cases eq
      rw [List.map_cons, List.nodup_cons] at distinct
      obtain ⟨here, others⟩ := List.forall_mem_cons.mp same
      rw [List.map_cons, List.filterMap_cons, here, List.lookup_cons_self]
      refine congrArg (_ :: ·) (ih rest distinct.2 fun n inside => ?_)
      rw [others n inside, List.lookup_cons, beq_eq_false_iff_ne.mpr]
      rintro rfl
      exact distinct.1 inside

private theorem new_wired {binds : Symbols} {new : EvalEnv} (fresh : New ctx w binds new) :
    (∀ v ∈ new, Wired w v.1 v.2) ∧
      binds.map (fun b => w.native ("%input_" ++ b.1)) = new.map (wireOf ∘ Prod.snd) := by
  induction binds generalizing new with
  | nil => cases new <;> first | exact ⟨by simp, rfl⟩ | contradiction
  | cons b bs ih =>
    cases new with
    | nil => contradiction
    | cons item new =>
      obtain ⟨⟨eq, wired, _⟩, rest⟩ := fresh
      obtain ⟨m, x⟩ := item
      cases eq
      obtain ⟨all, same⟩ := ih rest
      refine ⟨List.forall_mem_cons.mpr ⟨wired, all⟩, ?_⟩
      rw [List.map_cons, List.map_cons, same]
      exact congrArg (· :: _) wired

theorem lookup_of_mem {β : Type} {binds : List (String × β)}
    (distinct : (binds.map Prod.fst).Nodup) {b : String × β}
    (inside : b ∈ binds) : binds.lookup b.1 = some b.2 := by
  induction binds with
  | nil => cases inside
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.lookup_cons]
    rcases List.mem_cons.mp inside with rfl | inside
    · simp
    · rw [beq_eq_false_iff_ne.mpr]
      · exact ih distinct.2 inside
      · exact fun eq => distinct.1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) inside)

theorem mem_of_lookup {β : Type} {entries : List (String × β)} {n : String} {b : β}
    (found : entries.lookup n = some b) : (n, b) ∈ entries := by
  obtain ⟨_, _, split⟩ := List.lookup_eq_some_iff.mp found
  rw [split.1]
  simp

/-- Compiling adds names and never changes one. -/
theorem compileAll_extends {items : List (Effect × Option (Expr .bool))}
    {last : Symbols} {q : Piece} (compiled : compileAll steps Γ items = some (last, q))
    {n : String} {s : Ty × Rep} (found : Γ.lookup n = some s) : last.lookup n = some s := by
  induction items generalizing Γ q with
  | nil => cases compiled; exact found
  | cons item rest ih =>
    obtain ⟨p, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨⟨_, _⟩, tail, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    refine ih tail ?_
    rw [List.lookup_append]
    cases again : p.binds.lookup n with
    | none => exact found
    | some t =>
      exact absurd (List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup found))
        ((guard_true checked).2 n (List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup again)))

/-- The guard wire of a conditional read holds its activity. -/
private theorem guard_wire (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (bound : Bound ctx w Γ env)
    (either : (∀ step ∈ steps, Holds ctx hash w step) ∨ Coordinates ctx)
    {guard : Option (Expr .bool)} {active : _root_.Bool}
    (value : activity ctx env guard = .ok active) {g : Option String}
    (found : guardWire steps Γ guard = some g) :
    g.all (fun g => w.native g = one) = active := by
  cases guard with
  | none => cases found; cases value; rfl
  | some condition =>
    obtain ⟨f, located, found⟩ := Option.bind_eq_some_iff.mp found
    split at found <;> cases found
    rename_i wire shape
    obtain ⟨v, eval, is, _⟩ := locate_sound (hash := hash) modulus defined located bound
      (either.imp id fun law => ⟨law, active, value⟩)
    cases Except.ok.inj (eval.symm.trans value)
    rw [shape] at is
    have is : w.native wire = bit active := is
    rw [Option.all_some, is]
    cases active <;> decide

/-- What the source and the rows, wires and plan items agree on after all effects. -/
structure WalkRan (ctx : EvalContext) (hash : Hash) (w : Witness) (host : EvalEnv) (q : Piece)
    (last : Symbols) (xs xs' : Ledger) (reads : List Cell) (env : EvalEnv) (state : LedgerState)
    (log : List Event) : Prop where
  encoded : encodeState state = some xs'
  bound : Bound ctx w last env
  wired : ∀ e ∈ log, ∀ v ∈ e.values, Wired w v.1 v.2
  rows : ∀ step ∈ q.rows, Holds ctx hash w step
  bits : ∀ a ∈ q.bits, a.read w.native = zero ∨ a.read w.native = one
  tests : ∀ t ∈ q.tests, t.passes ctx host = Bool.true
  moved : runItems ctx host q.items (start xs reads) =
    some (start xs' (reads ++ log.flatMap Event.cells))

theorem consumed_append (w : Assignment) (a b : List (Option String × String)) :
    consumed w (a ++ b) = consumed w a ++ consumed w b := List.filterMap_append

private theorem consumed_step {binds : Symbols} {g : Option String} {active : _root_.Bool}
    (holds : binds = [] ∨ g.all (fun g => w.native g = one) = active) :
    consumed w.native (binds.map fun b => (g, "%input_" ++ b.1)) =
      if active then binds.map (fun b => w.native ("%input_" ++ b.1)) else [] := by
  rcases holds with rfl | holds
  · cases active <;> rfl
  unfold consumed
  rw [List.filterMap_map]
  simp only [Function.comp_def, holds]
  cases active
  · simp
  · simp only [ite_true]
    exact congrFun List.filterMap_eq_map _

/-- The values that an effect left in its final environment. -/
abbrev bound_values (effect : Effect) (after : EvalEnv) : EvalEnv :=
  (newNames effect).filterMap fun n => (after.lookup n).map (n, ·)

theorem observe_cons {effect : Effect} {guard : Option (Expr .bool)}
    {rest : List (Effect × Option (Expr .bool))} {last : EvalEnv} {final : LedgerState}
    {log : List Event} : observe ctx ((effect, guard) :: rest) env state = .ok (last, final, log) ↔
      ∃ after next log',
        advance ctx env state effect guard = .ok (after, next) ∧
        observe ctx rest after next = .ok (last, final, log') ∧
        log = ⟨isActive ctx env guard, effect, bound_values effect after⟩ :: log' := by
  simp only [observe, Bind.bind, Except.bind]
  constructor
  · intro ran
    split at ran <;> try contradiction
    rename_i after moved
    split at ran <;> try contradiction
    rename_i final others
    cases ran
    exact ⟨_, _, _, moved, others, rfl⟩
  · rintro ⟨after, next, log', moved, others, rfl⟩
    simp only [moved, others]
    rfl

theorem walk_ran {items : List (Effect × Option (Expr .bool))} {last : Symbols} {q : Piece}
    (compiled : compileAll steps Γ items = some (last, q))
    (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step)
    (bound : Bound ctx w Γ env) (outside : ∀ n, n ∉ Γ.map Prod.fst → env.lookup n = none)
    (hosts : Hosts host w last) (encoded : encodeState state = some xs)
    (tried : ((∀ step ∈ steps, Holds ctx hash w step) ∧
        ∃ m, runItems ctx host q.items (start xs reads) = some m) ∨
      (Coordinates ctx ∧ ∃ env' state' log, observe ctx items env state = .ok (env', state', log) ∧
        ∀ e ∈ log, ∀ v ∈ e.values, Wired w v.1 v.2)) :
    ∃ env' state' log xs', observe ctx items env state = .ok (env', state', log) ∧
      WalkRan ctx hash w host q last xs xs' reads env' state' log ∧
      ∀ names, readNames steps Γ items = some names →
        consumed w.native names = log.flatMap Event.tape := by
  induction items generalizing Γ q env state xs reads with
  | nil =>
    cases compiled
    exact ⟨env, state, [], xs, rfl, ⟨encoded, bound, by simp, by simp, by simp, by simp,
      by simp [runItems]⟩, fun _ found => by cases found; rfl⟩
  | cons item rest ih =>
    obtain ⟨effect, guard⟩ := item
    have whole := compiled
    obtain ⟨p, first, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨_, checked, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨⟨_, tail⟩, later, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    obtain ⟨distinct, unused⟩ := guard_true checked
    have names := compile_names first
    have fresh : ∀ b ∈ p.binds, env.lookup b.1 = none := fun b inside =>
      outside _ (unused _ (List.mem_map_of_mem inside))
    have hosted : ∀ n s, (p.binds ++ Γ).lookup n = some s →
        host.lookup n = some (s.2.value w s.1) := fun n s found =>
      hosts n s.1 s.2 (compileAll_extends later found)
    have ready : Ready ctx w steps host Γ p.binds env state xs := {
      modulus, defined, bound, fresh, distinct, encoded
      hosts := fun n ty rep found => hosts n ty rep (compileAll_extends whole found)
      hosted := fun b inside => hosted b.1 b.2 (by
        rw [List.lookup_append, lookup_of_mem distinct inside]; rfl) }
    have step : StepTried ctx hash w steps host p effect guard env state xs reads := by
      refine tried.imp ?_ ?_
      · rintro ⟨all, m, ran⟩
        rw [runItems_append] at ran
        obtain ⟨m, ran, _⟩ := Option.bind_eq_some_iff.mp ran
        exact ⟨all, m, ran⟩
      · rintro ⟨law, _, _, _, ran, wired⟩
        obtain ⟨after, next, log', moved, _, rfl⟩ := observe_cons.mp ran
        refine ⟨law, after, next, moved, fun b inside v found => ?_⟩
        refine wired _ List.mem_cons_self (b.1, v) (List.mem_filterMap.mpr ⟨b.1, ?_, ?_⟩)
        · exact names ▸ List.mem_map_of_mem inside
        · rw [found]; rfl
    obtain ⟨active, new, state', xs', value, ran, encoded', made, rows, bits, tests, moved⟩ :=
      step_ran first ready step
    obtain ⟨after, ran, looks⟩ : ∃ after, advance ctx env state effect guard =
        .ok (after, state') ∧ ∀ n, after.lookup n = (new.lookup n).or (env.lookup n) := by
      rcases ran with ran | ran
      · exact ⟨_, ran, fun n => List.lookup_append⟩
      · refine ⟨_, ran, fun n => ?_⟩
        rw [List.lookup_append]
        have := new_lookup made n
        cases found : p.binds.lookup n with
        | none => rw [found] at this; rw [this]; simp
        | some s => rw [fresh _ (mem_of_lookup found)]; simp
    have bound' : Bound ctx w (p.binds ++ Γ) after := by
      intro n ty rep found
      rw [looks]
      rw [List.lookup_append] at found
      have here := new_lookup made n
      cases again : p.binds.lookup n with
      | none =>
        rw [again] at found here
        rw [here]
        exact bound n ty rep found
      | some s =>
        rw [again] at found here
        cases found
        obtain ⟨v, at_, is⟩ := here
        exact ⟨v, by rw [at_]; rfl, is⟩
    have outside' : ∀ n, n ∉ (p.binds ++ Γ).map Prod.fst → after.lookup n = none := by
      intro n missing
      rw [List.map_append, List.mem_append, not_or] at missing
      have here := new_lookup made n
      cases again : p.binds.lookup n with
      | none =>
        rw [again] at here
        rw [looks, here, outside n missing.2]
        rfl
      | some s =>
        exact absurd (List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup again)) missing.1
    have values : bound_values effect after = new := by
      unfold bound_values
      rw [← names]
      refine new_values made distinct fun n inside => ?_
      obtain ⟨b, bound, rfl⟩ := List.mem_map.mp inside
      rw [looks, fresh b bound]
      simp
    have remaining : ((∀ step ∈ steps, Holds ctx hash w step) ∧ ∃ m,
        runItems ctx host tail.items (start xs' (reads ++ Event.cells ⟨active, effect, new⟩)) =
          some m) ∨ (Coordinates ctx ∧ ∃ env' final log,
        observe ctx rest after state' = .ok (env', final, log) ∧
          ∀ e ∈ log, ∀ v ∈ e.values, Wired w v.1 v.2) := by
      refine tried.imp ?_ ?_
      · rintro ⟨all, m, done⟩
        rw [runItems_append, moved] at done
        exact ⟨all, m, done⟩
      · rintro ⟨law, env', final, log, done, wired⟩
        obtain ⟨_, _, log', moved, others, rfl⟩ := observe_cons.mp done
        cases Except.ok.inj (ran.symm.trans moved)
        exact ⟨law, env', final, log', others, (List.forall_mem_cons.mp wired).2⟩
    obtain ⟨env', final, log, xs'', done, agreed, tape⟩ :=
      ih later bound' outside' encoded' remaining
    obtain ⟨wired, wires⟩ := new_wired made
    refine ⟨env', final, ⟨active, effect, new⟩ :: log, xs'',
      observe_cons.mpr ⟨after, state', log, ran, done, by rw [values, isActive, value]; rfl⟩,
      { encoded := agreed.encoded, bound := agreed.bound
        wired := List.forall_mem_cons.mpr ⟨wired, agreed.wired⟩
        rows := List.forall_mem_append.mpr ⟨rows, agreed.rows⟩
        bits := List.forall_mem_append.mpr ⟨bits, agreed.bits⟩
        tests := List.forall_mem_append.mpr ⟨tests, agreed.tests⟩
        moved := ?_ }, fun all found => ?_⟩
    · rw [runItems_append, moved, Option.bind_some, agreed.moved, List.flatMap_cons,
        List.append_assoc]
    · unfold readNames at found
      obtain ⟨_, again, found⟩ := Option.bind_eq_some_iff.mp found
      cases Option.some.inj (first.symm.trans again)
      obtain ⟨g, wire, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨others, named, found⟩ := Option.bind_eq_some_iff.mp found
      cases found
      rw [consumed_append, tape _ named, List.flatMap_cons, consumed_step (active := active), wires]
      · rfl
      · unfold tapeGuard at wire
        split at wire
        · exact .inl ‹_›
        · exact .inr (guard_wire modulus defined bound (tried.imp And.left And.left) value wire)

end OpenZeppelinPort.ConfidentialTokenNative
