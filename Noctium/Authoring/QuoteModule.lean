import Noctium.Authoring.QuoteCircuit

/-! Quote the checked module value so source proofs reduce its entrypoints
without executing the partial specializer. The compiler still reconstructs
the module from its registered sources before emitting artifacts. -/
namespace Noctium.Authoring.QuoteModule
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
  | ⟨name, .cell ty, .false, span⟩ => some ⟨name, ty, span⟩
  | _ => none

def step? : Effect → Option Step
  | .readCell name dest ty => some (.fetch name dest ty)
  | .writeCell name ty value => some (.store name ty value)
  | .require condition => some (.check condition)
  | _ => none

def entry? : Entrypoint → Option Entry
  | ⟨name, circuit, [], [], effects, [], [], span, spans, [], []⟩ => do
    return ⟨name, circuit, ← effects.mapM step?, span, spans⟩
  | _ => none

def body? : Contract → Option Body
  | ⟨name, cells, some ⟨[], [], [], [], [], [], [], none⟩, entries, span⟩ => do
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
  {name := b.name, «constructor» := some {}, state := b.cells.map Cell.restore,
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

/-- The projection preserves every field of each accepted contract. -/
theorem restored (c : Contract) (b : Body) (h : body? c = some b) : b.restore = c := by
  unfold body? at h
  split at h
  next name cells entries span =>
    cases states : cells.mapM cell? <;> cases eps : entries.mapM entry? <;>
      rw [states, eps] at h <;> cases h
    simp [Body.restore, restored_map cell? Cell.restore restored_cell _ _ states,
      restored_map entry? Entry.restore restored_entry _ _ eps]
  · cases h

/-- Limit quotation to modules with ordinary Native or bounded UInt cells. -/
def contractValue? (contract : Contract) : Option Lean.Expr := do
  let body ← body? contract
  guard (!body.cells.isEmpty && body.cells.all fun cell =>
    match cell.ty with
    | .native | .uint _ => true
    | _ => false)
  return Lean.mkApp (Lean.mkConst ``Body.restore) (Lean.toExpr body)

end Noctium.Authoring.QuoteModule
