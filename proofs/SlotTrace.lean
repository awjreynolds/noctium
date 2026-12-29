import proofs.EffectCallExact

namespace SlotTrace

open Noctium (StateDecl Entrypoint)
open Noctium.Verification.NativeRelation (Operand Scalar scalar one)
open Noctium.EffectCall (Cell Machine Op readWires run run_append)

structure Read where
  index : Nat
  width : Nat
  wires : List String

def planRead (state : List StateDecl) (name dst : String) (ty : Noctium.Ty) : Option Read := do
  let index ← state.findIdx? (·.name == name)
  let width ← match ty with
    | .bytes 32 => some 32
    | .bool => some 1
    | _ => none
  return ⟨index, width, readWires dst ty⟩

def cellReads (state : List StateDecl) (entry : Entrypoint) : Except String (List Read) :=
  entry.effects.filterMapM fun
    | .readCell name dst ty => match planRead state name dst ty with
      | some read => .ok (some read)
      | none => .error name
    | _ => .ok none

open Lean Elab Tactic in
elab "require_cell_reads" : tactic => do
  let some (_, lhs, _) := (← getMainTarget).eq? | throwError "expected a read plan equality"
  let result ← Meta.whnf lhs
  if result.isAppOf ``Except.error then
    throwError "cannot plan read of cell {result.appArg!}"
  evalTactic (← `(tactic| rfl))

def publicReadNames (plan : List Read) : List (Option String × String) :=
  (plan.flatMap (·.wires)).map (none, ·)

def wire (plan : List Read) (slot limb : Nat) : String :=
  (((plan.find? (·.index == slot)).map (·.wires)).getD [])[limb]?.getD ""

def unguardedRow (codes : List Nat) (wires : List String := []) : Operand × List Operand :=
  (.immediate one, codes.map (fun n => .immediate (scalar n)) ++ wires.map .reference)

def readImpacts (plan : List Read) : List (Operand × List Operand) :=
  plan.flatMap fun r =>
    [unguardedRow [0x30], unguardedRow [0x50, 1, 1, r.index],
      unguardedRow [0x0c, 1, r.width] r.wires]

def writeImpacts (index width : Nat) (wires : List String) : List (Operand × List Operand) :=
  [unguardedRow [0x10, 1, 1, 1, index], unguardedRow [0x11, 1, 1, width] wires, unguardedRow [0x91]]

def values (plan : List Read) (cells : Nat → Cell) : List Scalar :=
  plan.flatMap fun r => (cells r.index).limbs

def readFields (plan : List Read) (cells : Nat → Cell) : List (List Scalar) :=
  plan.flatMap fun r => [[scalar 0x30], [scalar 0x50, scalar 1, scalar 1, scalar r.index],
    [scalar 0x0c, scalar 1, scalar r.width] ++ (cells r.index).limbs]

def writeFields (index : Nat) (cell : Cell) : List (List Scalar) :=
  [[scalar 0x10, scalar 1, scalar 1, scalar 1, scalar index],
    [scalar 0x11, scalar 1, scalar 1] ++ cell.tags ++ cell.limbs, [scalar 0x91]]

def readSlot (i : Nat) (c : Cell) : List Op :=
  [.dup, .index false [⟨[scalar 1], [scalar i]⟩], .popeq c]

def readThen (plan : List Read) (cells : Nat → Cell) (tail : List Op) : List Op :=
  plan.foldr (fun r rest => readSlot r.index (cells r.index) ++ rest) tail

theorem reads_agree_and_tail_runs {plan : List Read} {cells actual : Nat → Cell} {tail : List Op}
    {start finish : Machine}
    (lookup : ∀ r ∈ plan, run (readSlot r.index (cells r.index)) start =
      if actual r.index = cells r.index then some start else none)
    (ran : run (readThen plan cells tail) start = some finish) :
    (∀ i ∈ plan.map Read.index, actual i = cells i) ∧ run tail start = some finish := by
  induction plan with
  | nil => exact ⟨by simp, ran⟩
  | cons r rest ih =>
    change run (readSlot r.index (cells r.index) ++ readThen rest cells tail) start = _ at ran
    rw [run_append, lookup r (by simp)] at ran
    split at ran
    · rename_i same
      obtain ⟨others, last⟩ := ih (fun s h => lookup s (List.mem_cons_of_mem _ h)) ran
      exact ⟨List.forall_mem_cons.mpr ⟨same, others⟩, last⟩
    · contradiction

end SlotTrace

macro "check_emitted " name:ident " for " contract:ident entry:ident " against " bytes:ident :
    command =>
  `(theorem $name : Noctium.EffectCall.check (Noctium.Contract.state $contract) $entry $bytes =
    true := by decide +kernel)

macro "extract_row_facts " decoded:ident " using " found:ident : tactic =>
  `(tactic| (
    have result := $decoded
    rw [($found)] at result
    exact of_decide_eq_true result))

def SlotTrace.checkAxioms (roots : List Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  for root in roots do
    let used ← Lean.collectAxioms root
    Lean.logInfo m!"{root}: {used}"
    for assumed in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
        throwError "unapproved axiom {assumed} in {root}"
