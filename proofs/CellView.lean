import proofs.CheckCall
import proofs.CellExact
import proofs.CellTrace
import proofs.EitherKeyRules

namespace CellTrace

open Noctium (Effect Entrypoint StateDecl Ty)
open Noctium.Verification.NativeRelation (Scalar Operand one scalar)
open Noctium.EffectCall
open EitherKeyRules (View viewOf)
open OpenZeppelinPort.ConfidentialTokenNative (inputNames)
open Noctium.Zkir (Constraint)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)

structure Slot where
  writing : Bool
  index : Nat
  tag : Nat
  operands : List Operand

def widthOf : Ty → Option Nat
  | .bool => some 1
  | .bytes 32 => some 32
  | .uint m => some (wordTag m).val
  | .native => some fieldTag.val
  | _ => none

def written (rows : List Constraint) (position : Nat) (ty : Ty) : List Operand :=
  let fields := ((rows.filterMap impactRow)[3 * position + 1]?.map Prod.snd).getD []
  let operand := fun (i : Nat) => fields[i]?.getD (.reference "")
  match ty with
  | .bytes 32 => [operand 4, operand 5]
  | _ => [operand 4]

def plan (state : List StateDecl) (call : Entrypoint) (rows : List Constraint) :
    Except String (List Slot) := do
  let mut slots : List Slot := []
  let mut number := 0
  for effect in call.effects do
    number := number + 1
    let here := stepName number effect
    if (call.effectGuards[number - 1]?.bind id).isSome then
      throw s!"{here}: it stands under a `when`"
    match effect with
    | .require _ => pure ()
    | .readCell name dst ty =>
      let some i := state.findIdx? (·.name == name) | throw s!"{here}: no such cell"
      let some tag := widthOf ty | throw s!"{here}: unsupported cell type"
      if slots.any (·.writing) then throw s!"{here}: it comes after a write"
      slots := slots ++ [Slot.mk false i tag ((readWires dst ty).map .reference)]
    | .writeCell name ty _ =>
      let some i := state.findIdx? (·.name == name) | throw s!"{here}: no such cell"
      let some tag := widthOf ty | throw s!"{here}: unsupported cell type"
      if slots.any (fun s => s.writing && s.index == i) then
        throw s!"{here}: a second write to this cell"
      slots := slots ++ [Slot.mk true i tag (written rows slots.length ty)]
    | _ => throw s!"{here}: only cells and asserts are covered"
  return slots

def impact (codes : List Nat) (operands : List Operand := []) : Operand × List Operand :=
  (.immediate one, codes.map (fun n => .immediate (scalar n)) ++ operands)

def impacts (slots : List Slot) : List (Operand × List Operand) :=
  slots.flatMap fun s =>
    if s.writing then
      [impact [0x10, 1, 1, 1, s.index], impact [0x11, 1, 1, s.tag] s.operands, impact [0x91]]
    else
      [impact [0x30], impact [0x50, 1, 1, s.index], impact [0x0c, 1, s.tag] s.operands]

def names (slots : List Slot) : List (Option String × String) :=
  (slots.flatMap fun s => if s.writing then [] else s.operands).filterMap fun
    | .reference name => some (none, name)
    | .immediate _ => none

def shape (state : List StateDecl) (call : Entrypoint) (rows : List Constraint) : Prop :=
  let slots := (plan state call rows).toOption.getD []
  rows.filterMap impactRow = impacts slots ∧ inputNames .public rows = names slots

def shown (state : List StateDecl) (call : Entrypoint) (rows : List Constraint) : Bool :=
  match plan state call rows with
  | .error _ => false
  | .ok slots => decide (rows.filterMap impactRow = impacts slots ∧
      inputNames .public rows = names slots)

theorem shaped {state : List StateDecl} {call : Entrypoint} {rows : List Constraint}
    (checked : shown state call rows = true) : shape state call rows := by
  unfold shown at checked
  unfold shape
  cases h : plan state call rows <;> rw [h] at checked
  · contradiction
  · exact of_decide_eq_true checked

def prepend (writing : Bool) (index : Nat) (cell : Cell) (rest : View) : View :=
  ⟨if writing then rest.reads else cell.limbs ++ rest.reads,
    (if writing then write index cell else read index cell).flatten ++ rest.fields⟩

def getCell (items : List Node) (i : Nat) : Cell :=
  match items[i]? with
  | some (.cell c) => c
  | _ => ⟨[], []⟩

def visible (slots : List Slot) (before after : List Node) : View :=
  slots.foldr (fun s rest => prepend s.writing s.index
    (getCell (if s.writing then after else before) s.index) rest) ⟨[], []⟩

inductive Action where
  | readAt (index : Nat) (cell : Cell)
  | writeAt (index : Nat) (cell : Cell)

def actions (slots : List Slot) (w : Witness) : List Action :=
  slots.map fun s =>
    let cell : Cell := ⟨[scalar s.tag], s.operands.map (·.read w.native)⟩
    if s.writing then .writeAt s.index cell else .readAt s.index cell

def groups : List Action → List (List Scalar)
  | [] => []
  | .readAt i c :: rest => read i c ++ groups rest
  | .writeAt i c :: rest => write i c ++ groups rest

def observed : List Action → View
  | [] => ⟨[], []⟩
  | .readAt i c :: rest => prepend false i c (observed rest)
  | .writeAt i c :: rest => prepend true i c (observed rest)

def Shows (items : List Node) (ops : List Action) (post : List Node → View → Prop) : Prop :=
  ∀ m, execute (groups ops) (holds items) = some m →
    ∃ ys, m = holds ys ∧ post ys (observed ops)

variable {items : List Node} {ops : List Action} {post : List Node → View → Prop}
  {i : Nat} {c : Cell}

theorem done (ok : post items ⟨[], []⟩) : Shows items [] post := by
  intro m ran
  exact ⟨items, (Option.some.inj ran).symm, ok⟩

theorem reading (small : i < 256) (fits : c.Fits)
    (at_ : items[i]? = some (.cell (getCell items i)))
    (next : Shows items ops fun ys v => post ys (prepend false i (getCell items i) v)) :
    Shows items (.readAt i c :: ops) post := by
  intro m ran
  rw [groups, read_runs small fits at_] at ran
  split at ran
  · rename_i same
    subst c
    exact next m ran
  · contradiction

theorem writing (small : i < 256) (fits : c.Fits) (inside : i < items.length)
    (next : Shows (items.set i (.cell c)) ops fun ys v => post ys (prepend true i c v)) :
    Shows items (.writeAt i c :: ops) post := by
  intro m ran
  rw [groups, write_runs small fits inside] at ran
  exact next m ran

macro "show_cells" : tactic => `(tactic| (
  repeat
    first
    | apply reading
    | apply writing
    all_goals first | exact of_decide_eq_true rfl | rfl | skip
    all_goals try
      simp only [Cell.Fits, written, readWires, List.length_map, List.length_cons,
        List.length_nil]
      first | done | decide
  apply done
  rfl))

end CellTrace

open Lean in
macro "derive_cell_view " contract:ident entry:ident " against " bytes:ident
    " on " state:term " using " nodes:ident : command => do
  let checked := mkIdent `rows_checked
  let layout := mkIdent `layout
  let publicView := mkIdent `publicView
  let proof ← `(command|
    theorem $checked : (match Noctium.EffectCall.unsharedRows $bytes with
      | .ok rows => CellTrace.shown ($contract).state $entry rows
      | .error _ => false) = true := by decide +kernel)
  let view ← `(command|
    def $publicView := CellTrace.visible
      ((CellTrace.plan ($contract).state $entry []).toOption.getD []))
  let result ← `(command|
    theorem $layout (s : $state) : CellTrace.Layout $bytes ($nodes s) ($publicView ($nodes s)) := by
      intro rows w m found ran
      have ok := $checked
      rw [found] at ok
      have sh := CellTrace.shaped (state := ($contract).state) (call := $entry) (rows := rows) ok
      let slots := (CellTrace.plan ($contract).state $entry rows).toOption.getD []
      have moved : Noctium.EffectCall.published w rows =
          CellTrace.groups (CellTrace.actions slots w) := by
        rw [Noctium.EffectCall.published, sh.1]
        rfl
      have seen : EitherKeyRules.viewOf rows w =
          CellTrace.observed (CellTrace.actions slots w) := by
        rw [EitherKeyRules.viewOf, sh.1, sh.2]
        rfl
      rw [moved] at ran
      rw [seen]
      have result : CellTrace.Shows ($nodes s) (CellTrace.actions slots w)
          (fun ys v => v = $publicView ($nodes s) ys) := by show_cells
      exact result m ran)
  return ⟨Lean.mkNullNode #[proof.raw, view.raw, result.raw]⟩
