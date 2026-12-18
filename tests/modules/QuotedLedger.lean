import tests.modules.Native
import Noctium.Verification

/- Test-only prototype. Rebuild the registered request through the same source
checks as the production compiler, then quote a closed term for a small fragment.
The resulting definition never calls the partial specializer in the kernel.
This does not prove the specializer correct or change ModuleLedger itself. -/
namespace ModuleLedgerQuote
open Noctium Noctium.Authoring.QuoteCircuit

-- Reuse the typed circuit quoter, including expression indices and source spans.
attribute [local instance] instToExprTy instToExprExpr instToExprCircuit instToExprSourceSpan

structure Cell where
  name : String
  ty : Ty
  span : SourceSpan
  deriving Lean.ToExpr

inductive Step where
  | fetch (name destination : String) (ty : Ty)
  | store (name : String) (ty : Ty) (value : Expr ty)
  | check (condition : Expr .bool)
  deriving Lean.ToExpr

structure Entry where
  name : String
  circuit : Circuit
  effects : List Step
  span : SourceSpan
  spans : List SourceSpan
  deriving Lean.ToExpr

structure Body where
  name : String
  cells : List Cell
  entries : List Entry
  span : SourceSpan
  deriving Lean.ToExpr

-- Reject unsupported fields. Positional patterns force review when the IR gains fields.
def cell? : StateDecl → Option Cell
  | ⟨name, .cell ty, .false, span, none⟩ => some ⟨name, ty, span⟩
  | _ => none

def step? : Effect → Option Step
  | .readCell name dest ty => some (.fetch name dest ty)
  | .writeCell name ty value => some (.store name ty value)
  | .require condition => some (.check condition)
  | _ => none

def entry? : Entrypoint → Option Entry
  | ⟨name, circuit, [], [], effects, [], [], span, spans, [], [], []⟩ => do
    return ⟨name, circuit, ← effects.mapM step?, span, spans⟩
  | _ => none

def body? : Contract → Option Body
  | ⟨name, cells, none, entries, span⟩ => do
    return ⟨name, ← cells.mapM cell?, ← entries.mapM entry?, span⟩
  | _ => none

def Cell.restore (c : Cell) : StateDecl :=
  {name := c.name, kind := .cell c.ty, span := c.span}

def Step.restore : Step → Effect
  | .fetch name dest ty => .readCell name dest ty
  | .store name ty value => .writeCell name ty value
  | .check condition => .require condition

def Entry.restore (e : Entry) : Entrypoint :=
  {name := e.name, circuit := e.circuit, effects := e.effects.map Step.restore,
   span := e.span, effectSpans := e.spans}

def Body.restore (b : Body) : Contract :=
  {name := b.name, state := b.cells.map Cell.restore,
   entrypoints := b.entries.map Entry.restore, span := b.span}

private theorem restored_map {α β : Type} (encode : α → Option β) (restore : β → α)
    (ok : ∀ x y, encode x = some y → restore y = x)
    (xs : List α) (ys : List β) (h : xs.mapM encode = some ys) : ys.map restore = xs := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases first : encode x <;> cases rest : xs.mapM encode <;> rw [first, rest] at h <;> cases h
    simp [ok x _ first, ih _ rest]

private theorem restored_cell (x : StateDecl) (y : Cell) (h : cell? x = some y) : y.restore = x := by
  unfold cell? at h
  split at h <;> cases h
  rfl

private theorem restored_step (x : Effect) (y : Step) (h : step? x = some y) : y.restore = x := by
  unfold step? at h
  split at h <;> cases h <;> rfl

private theorem restored_entry (x : Entrypoint) (y : Entry) (h : entry? x = some y) : y.restore = x := by
  unfold entry? at h
  split at h
  next name circuit effects span spans =>
    cases steps : effects.mapM step? <;> rw [steps] at h <;> cases h
    simp [Entry.restore, restored_map step? Step.restore restored_step _ _ steps]
  · cases h

theorem restored (c : Contract) (b : Body) (h : body? c = some b) : b.restore = c := by
  unfold body? at h
  split at h
  next name cells entries span =>
    cases states : cells.mapM cell? <;> cases eps : entries.mapM entry? <;>
      rw [states, eps] at h <;> cases h
    simp [Body.restore, restored_map cell? Cell.restore restored_cell _ _ states,
      restored_map entry? Entry.restore restored_entry _ _ eps]
  · cases h

-- The source of this definition is the registered request. No reference to the
-- separately authored concrete model or any proof registration occurs here.
run_cmd do
  if (← Lean.getEnv).contains `ModuleLedgerFixture.concrete then
    throwError "the quote must be built independently of the companion model"
  let some info := (moduleBuildRegistry.getState (← Lean.getEnv)).find? (·.contractName == ``ModuleLedger)
    | throwError "missing registered module request"
  unless info.requestName == ``moduleContractRequest do
    throwError "unexpected module request"
  let built ← unsafe rebuildModuleBuild info
  let some body := body? built.contract | throwError "unsupported module fragment"
  let value := Lean.mkApp (Lean.mkConst ``Body.restore) (Lean.toExpr body)
  let env ← Lean.getEnv
  Lean.Elab.Command.liftCoreM <| Lean.addAndCompile <| Lean.Declaration.defnDecl {
    name := `ModuleLedgerQuote.quoted
    levelParams := []
    type := Lean.mkConst ``Contract
    value
    hints := .regular (Lean.getMaxHeight env value + 1)
    safety := .safe }

#guard reprStr quoted == reprStr ModuleLedger
example : quoted.entrypoints.length = 4 := by rfl
example : (step? (.claimContractCall (.ref "a") (.ref "e") (.ref "h"))).isNone = .true := by rfl
example : (body? {quoted with «constructor» := some {}}).isNone = .true := by rfl
example : (entry? {quoted.entrypoints[0] with callInputs := ["value"]}).isNone = .true := by rfl
example : (cell? {quoted.state[0] with «sealed» := .true}).isNone = .true := by rfl

end ModuleLedgerQuote
