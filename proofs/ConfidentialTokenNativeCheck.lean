import proofs.ConfidentialTokenNativeEffects

/-! One check of an entrypoint against its circuit and plan bytes. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactPlan (Term Operation RecordKind)
open ConfidentialTokenMintNativeMeaning (Witness)

/-- The value that a located wire representation carries. -/
def Rep.value (w : Witness) : Ty → Rep → Value
  | .native, .field a => .native (a.read w.native).val
  | .bool, .field a => .bool (decide (a.read w.native = one))
  | .uint maximum, .field a => .uint maximum (a.read w.native).val
  | .bytes _, .bytes hi lo => .bytes 32
    (ConfidentialTokenMintNativeMeaning.littleEndian (lo.read w.native).val 31 ++
      [(hi.read w.native).val])
  | .jubjubPoint, .point p => .jubjubPoint (w.point p).1 (w.point p).2
  | _, _ => .bool Bool.false

/-- The host environment of a plan. Each value is read from the circuit's wires. -/
def host (w : Witness) (Γ : Symbols) : EvalEnv := Γ.map fun s => (s.1, s.2.2.value w s.2.1)

def compileInputs (steps : List Step) : List Input → Option Piece
  | [] => some {}
  | input :: rest => do
    guard (hosted input.ty)
    let f ← locateInput steps input.name input.visibility input.ty
    let p ← compileInputs steps rest
    return { binds := (input.name, (input.ty, f.rep)) :: p.binds
             rows := f.rows ++ p.rows, bits := f.bits ++ p.bits }

def compileOutputs (steps : List Step) (Γ : Symbols) : List Output → Option Piece
  | [] => some {}
  | out :: rest => do
    let f ← locate steps fuel Γ out.value
    let p ← compileOutputs steps Γ rest
    return { binds := (out.name, (out.ty, f.rep)) :: p.binds
             rows := f.rows ++ p.rows, bits := f.bits ++ p.bits }

def compileConstraints (steps : List Step) (Γ : Symbols) : List (Expr .bool) → Option Piece
  | [] => some {}
  | condition :: rest => do
    let f ← locate steps fuel Γ condition
    let .field a := f.rep | none
    guard (instr (.assert a) ∈ steps)
    let p ← compileConstraints steps Γ rest
    return { rows := instr (.assert a) :: f.rows ++ p.rows, bits := a :: f.bits ++ p.bits }

/-- Each public argument is pushed and compared with itself, so the transcript binds it. -/
def argumentItems (inputs : List Input) : List Item :=
  let bind (alignment : ConfidentialTokenMintImpactPlan.Alignment) (t : Term) : List Item :=
    [⟨none, .base (.push Bool.false alignment t)⟩, ⟨none, .base (.popeq alignment t)⟩]
  inputs.flatMap fun input => match input.visibility, input.ty with
    | .«public», .bytes 32 => bind .bytes32 (.ref input.name)
    | .«public», .native => bind .field (.ref input.name)
    | .«public», .uint _ => bind .field (.cast .native (.ref input.name))
    | .«public», .jubjubPoint => bind .field (.coordinate 0 (.ref input.name)) ++
        bind .field (.coordinate 1 (.ref input.name))
    | _, _ => []

/-- The transcript names that a source call supplies, in order. -/
def tapeNames (visibility : Visibility) (inputs : List Input) : List (Option String × String) :=
  inputs.flatMap fun input => if input.visibility = visibility then
    (inputWires input.name visibility input.ty).map (none, ·) else []

def guardWire (steps : List Step) (Γ : Symbols) : Option (Expr .bool) → Option (Option String)
  | none => some none
  | some condition => do
    let .field (.reference g) := (← locate steps fuel Γ condition).rep | none
    return some g

/-- Only an effect that binds names needs a guard wire. -/
def tapeGuard (steps : List Step) (Γ : Symbols) (binds : Symbols)
    (condition : Option (Expr .bool)) : Option (Option String) :=
  if binds = [] then some none else guardWire steps Γ condition

def readNames (steps : List Step) : Symbols → List (Effect × Option (Expr .bool)) →
    Option (List (Option String × String))
  | _, [] => some []
  | Γ, item :: rest => do
    let p ← compile steps Γ item
    let g ← tapeGuard steps Γ p.binds item.2
    let names ← readNames steps (p.binds ++ Γ) rest
    return p.binds.map (fun b => (g, "%input_" ++ b.1)) ++ names

/-- The operands that publish a located value, and the row that splits a point. -/
def returnWires (steps : List Step) : Rep → Option (List Operand × List Step)
  | .field a => some ([a], [])
  | .bytes hi lo => some ([hi, lo], [])
  | .point p => do
    let (x, y) ← wires steps fun x y => row (.intoCoordinates p x y)
    return ([.reference x, .reference y], [row (.intoCoordinates p x y)])
  | .exponent _ => none

/-- Locate the declared returns in order. -/
def compileReturns (steps : List Step) (Γ : Symbols) :
    List Output → Option (List Operand × Piece)
  | [] => some ([], {})
  | out :: rest => do
    guard (hosted out.ty)
    let f ← locate steps fuel Γ out.value
    let (here, halves) ← returnWires steps f.rep
    let (others, p) ← compileReturns steps Γ rest
    return (here ++ others, { rows := halves ++ f.rows ++ p.rows, bits := f.bits ++ p.bits })

structure Compiled where
  /-- All names of the call with their wires. -/
  symbols : Symbols
  items : List Item
  tests : List Test
  deriving Repr

def guarded (call : Entrypoint) : List (Effect × Option (Expr .bool)) :=
  call.effects.zip call.effectGuards

/-- Compile a whole entrypoint against decoded rows. Success means that the rows
compute the source call and that the source call accounts for every row. -/
def compileEntry (steps : List Step) (call : Entrypoint) : Option Compiled := do
  let i ← compileInputs steps call.circuit.inputs
  let c ← compileConstraints steps i.binds call.circuit.constraints
  let o ← compileOutputs steps i.binds call.circuit.outputs
  let Γ := o.binds ++ i.binds
  guard (Γ.map Prod.fst).Nodup
  let (symbols, e) ← compileAll steps Γ (guarded call)
  let (returned, r) ← compileReturns steps symbols call.returns
  guard (returnRow steps = returned)
  guard (ordered [] steps)
  let rows := i.rows ++ c.rows ++ o.rows ++ e.rows ++ r.rows
  let bits := i.bits ++ c.bits ++ o.bits ++ e.bits ++ r.bits
  guard (steps.all (covered steps rows bits))
  let reads ← readNames steps Γ (guarded call)
  guard (inputNames .«public» steps = tapeNames .«public» call.circuit.inputs ++ reads)
  guard (inputNames .«private» steps = tapeNames .«private» call.circuit.inputs)
  let supplied := call.circuit.inputs.flatMap (fun i => inputWires i.name i.visibility i.ty) ++
    reads.map Prod.snd
  guard (supplied.Nodup ∧ ∀ step ∈ steps, ∀ n ∈ outNames step, n ∉ supplied)
  return ⟨symbols, argumentItems call.circuit.inputs ++ e.items, e.tests⟩

end OpenZeppelinPort.ConfidentialTokenNative
