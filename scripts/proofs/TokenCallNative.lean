import scripts.proofs.TokenCallOracle
import proofs.ConfidentialTokenApproveNative
import proofs.ConfidentialTokenTransferNative
import proofs.ConfidentialTokenRegisterNative
import proofs.ConfidentialTokenSweepNative
import proofs.ConfidentialTokenTransferFromNative
import proofs.ConfidentialTokenMoveNative
import proofs.ConfidentialTokenClearMemosNative
import proofs.ConfidentialTokenBurnNative
import proofs.ConfidentialTokenBurnFromNative
import proofs.ConfidentialTokenReadsNative

/- Runtime controls for the token calls that have an equivalence of source and native
execution. Each native case must satisfy every premise of the theorem and reach the native
ledger and the returned values. Each changed plan leaf, dropped row and changed wire must
be refused. -/
namespace TokenCallNative

open Lean (Json fromJson? toJson)
open Noctium Noctium.Verification OpenZeppelinPort ConfidentialTokenNative
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution (evaluate)
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenBurnFrom.NativeEscrow (start)

abbrev Check := Except String

def demand (ok : _root_.Bool) (message : String) : Check Unit := do
  unless ok do throw message

def field (j : Json) : Check Nat := do
  let text ← j.getStr?
  let some n := text.toNat? | throw "expected decimal field"
  demand (toString n == text && n < Field.modulus) "noncanonical field"
  return n

def fields (j : Json) : Check (List Nat) := do (← j.getArr?).toList.mapM field

def octets (j : Json) : Check (List Nat) := do
  let bytes ← fromJson? (α := List Nat) j
  demand (byteKey bytes) "expected 32 bytes"
  return bytes

/-! ### The native ledger as a source state -/

def cellFields (j : Json) : Check (List Nat) := do fields (← j.getObjVal? "cell")

partial def memoRecords (j : Json) : Check (List (List Value)) := do
  let [head, tail, _] := (← (← j.getObjVal? "array").getArr?).toList | throw "invalid memo list"
  if head == .null then return []
  return (← cellFields head).map Value.native :: (← memoRecords tail)

def leaf : Content → Json → Check LedgerValue
  | .record kind, j => do
    return .composite (.structure (layout kind)) ((← cellFields j).map Value.native)
  | .number, j => do
    let [n] ← cellFields j | throw "invalid counter"
    return .scalar (.uint (2 ^ 64 - 1) n)
  | .memos, j => do return .list (← memoRecords j)

def treeValue (content : Content) : Nat → Json → Check LedgerValue
  | 0, j => leaf content j
  | depth + 1, j => do
    let pairs ← (← (← j.getObjVal? "map").getArr?).toList.mapM fun pair => do
      let [k, child] := (← pair.getArr?).toList | throw "invalid map entry"
      return (Value.bytes 32 (← octets k), ← treeValue content depth child)
    return .map pairs

/-- The slot names and their order come from the emitted plan. -/
def sourceState (raw : Json) : Check LedgerState := do
  let native ← (← raw.getArr?).toList.mapM fun slot => do
    let [name, value] := (← slot.getArr?).toList | throw "invalid slot"
    return (← name.getStr?, value)
  demand (native.map Prod.fst == slots.map Prod.fst) "the plan declares other state slots"
  let mut trees := []
  let mut cells := []
  for ((name, slot), (_, value)) in slots.zip native do
    match slot with
    | .tree depth content => trees := trees ++ [(name, ← treeValue content depth value)]
    | .flag => cells := cells ++ [(name, .bool ((← cellFields value) == [1]))]
    | .amount =>
      let [n] ← cellFields value | throw "invalid amount"
      cells := cells ++ [(name, .uint ConfidentialTokenMintSupply.uint128Max n)]
    | .metadata => cells := cells ++ [(name, .opaqueString name)]
  return { trees, cells }

partial def render : Node → Json
  | .null | .frozenTree _ | .frozenCell _ => .null
  | .cell value =>
    let values := match value with
      | .scalar c => [c.value.val]
      | .bytes32 bytes => bytes
      | .u64 n | .u8 n => [n]
      | .record _ values => values.map Fin.val
    .mkObj [("cell", toJson (values.map toString))]
  | .array parts => .mkObj [("array", .arr (parts.map render).toArray)]
  | .map entries =>
    .mkObj [("map", .arr (entries.map fun (k, v) => .arr #[toJson k, render v]).toArray)]

/-- Native maps have their own iteration order, so both sides are sorted by key. -/
partial def sorted : Json → Json
  | .arr parts => .arr (parts.map sorted)
  | .obj members =>
    let value := Json.obj (members.map fun _ v => sorted v)
    match value.getObjVal? "map" with
    | .ok (.arr entries) =>
      .mkObj [("map", .arr (entries.qsort fun a b => a.compress < b.compress))]
    | _ => value
  | j => j

def sameLedger (ledger : Ledger) (native : Json) : _root_.Bool :=
  let mine := (slots.map Prod.fst).zip ledger |>.map fun (n, v) => Json.arr #[.str n, render v]
  sorted (.arr mine.toArray) == sorted native

/-! ### One native call -/

structure Subject where
  call : Entrypoint
  steps : List Step
  plan : Plan
  compiled : Compiled

/-- The native values by name, read at the declared type. -/
def typed (values : Json) (name : String) (ty : Ty) : Check (String × Value) := do
  let raw ← values.getObjVal? name
  let value ← match ty with
    | .bytes 32 => .bytes 32 <$> (octets =<< raw.getObjVal? "values")
    | .native => .native <$> field raw
    | .bool => .bool <$> raw.getBool?
    | .uint maximum => .uint maximum <$> field raw
    | .jubjubPoint => Value.jubjubPoint <$> (field =<< raw.getObjVal? "x") <*>
        (field =<< raw.getObjVal? "y")
    | _ => throw s!"unexpected type for {name}"
  return (name, value)

/-- The values of the active groups, and the width of each inactive one. -/
def observed (groups : List Group) : List (List Nat) × List (Option Nat) :=
  ((groups.filter (·.skip.isNone)).map (·.fields.map Fin.val), groups.map (·.skip))

/-- The wires behind these host values. -/
def wiresOf (s : Subject) (used : List String) : List (String × _root_.Bool) :=
  let wires := s.compiled.symbols.flatMap fun (name, _, rep) => if !used.contains name then []
    else match rep with
      | .field (.reference n) => [(n, Bool.false)]
      | .bytes hi lo => [hi, lo].filterMap fun
        | .reference n => some (n, Bool.false)
        | _ => none
      | .point n => [(n, Bool.true)]
      | _ => []
  wires.eraseDups

def planWires (s : Subject) : List (String × _root_.Bool) :=
  wiresOf s (s.plan.tests.flatMap (·.refs) ++ s.plan.items.flatMap (·.refs))

def changed (w : Witness) (name : String) (isPoint : _root_.Bool) : Witness :=
  if isPoint then
    let q := ((w.point name).1 + 1, (w.point name).2)
    { w with point := fun n => if n == name then q else w.point n }
  else
    let v := NativeRelation.scalar ((w.native name).val + 1)
    { w with native := fun n => if n == name then v else w.native n }

/-- Each host condition holds, and it alone fails when one of its values changes. Two addresses
that must differ are made equal. -/
def refutable (s : Subject) (ctx : EvalContext) (w : Witness) (t : Test) : _root_.Bool :=
  let view := hostView w s.call s.compiled
  t.passes ctx view && match t with
    | .distinct (.ref a) b => !t.passes ctx
      (view.map fun (n, v) => (n, if n == a then (evaluate ctx view b).getD v else v))
    | _ => (wiresOf s t.refs).any fun (n, isPoint) =>
      !t.passes ctx (hostView (changed w n isPoint) s.call s.compiled)

/-- The private inputs that the plan may read. Only the burns disclose one. -/
def disclosedInputs (call : Entrypoint) : List String :=
  if ["burn", "burnFrom"].contains call.name then ["value"] else []

def privateNames (call : Entrypoint) : List String :=
  (call.circuit.inputs.filter fun i => i.visibility = .«private»).map (·.name)

def sameMachine (a b : Machine) : _root_.Bool :=
  a.reads == b.reads && a.stack.map (·.strong) == b.stack.map (·.strong) &&
    a.stack.map (·.node) == b.stack.map (·.node)

/-- Run one native case and return the wires whose change the plan does not notice. -/
def runCase (s : Subject) (generator : Nat × Nat) (raw : Json) : Check (List String) := do
  let ctx := TokenCallOracle.context generator
  let inputs := s.call.circuit.inputs
  let arguments ← raw.getObjVal? "arguments"
  let env ← inputs.mapM fun input => typed arguments input.name input.ty
  let state ← sourceState (← raw.getObjVal? "before")
  let some ledger := encodeState state | throw "the entering ledger does not encode"
  demand (sameLedger ledger (← raw.getObjVal? "before")) "entering ledger mismatch"
  demand (inputs.all fun i => match env.lookup i.name with
    | some (.jubjubPoint x y) => (ctx.jubjub.fromCoordinates x y).toOption == some (x, y)
    | _ => Bool.true) "a point argument does not decode"
  let made ← s.call.circuit.run ctx env
  let (outputs, next) ← s.call.run ctx env state
  let (_, _, log) ← observe ctx (guarded s.call) (made ++ env) (entering state)
  let some successor := encodeState next | throw "the successor does not encode"
  demand (sameLedger successor (← raw.getObjVal? "after")) "successor ledger mismatch"
  let returns ← raw.getObjVal? "returns"
  let native ← s.call.returns.mapM fun out => typed returns out.name out.ty
  demand (outputs == made ++ native && (← returns.getObj?).size == native.length)
    "returned value mismatch"
  let publicTape := argumentTape .«public» inputs env ++ log.flatMap Event.tape
  let privateTape := argumentTape .«private» inputs env
  demand (publicTape.map Fin.val == (← fields (← raw.getObjVal? "publicTape")))
    "public tape mismatch"
  demand (privateTape.map Fin.val == (← fields (← raw.getObjVal? "privateTape")))
    "private tape mismatch"
  let w := assign ctx s.steps inputs env log
  demand (consumed w.native (inputNames .«public» s.steps) == publicTape &&
    consumed w.native (inputNames .«private» s.steps) == privateTape) "witness tape mismatch"
  demand ((returnRow s.steps).map (·.read w.native) == returnTape native)
    "return wires mismatch"
  demand (((hostView w s.call s.compiled).map Prod.fst).filter (privateNames s.call).contains ==
    disclosedInputs s.call) "the plan reads another private input"
  let last := start successor (argumentCells inputs env ++ log.flatMap Event.cells)
  let reaches (w : Witness) := match s.plan.run ctx (hostView w s.call s.compiled)
      (start ledger []) with
    | some reached => sameMachine reached last
    | none => Bool.false
  demand (reaches w) "the plan reaches another state"
  demand (s.plan.tests.all (refutable s ctx w)) "a host condition cannot fail"
  let active ← (← (← raw.getObjVal? "activeGroups").getArr?).toList.mapM fields
  let skips ← raw.getObjValAs? (List (Option Nat)) "skips"
  let groups := circuitGroups w s.steps
  demand (observed groups == (active, skips)) "circuit transcript groups mismatch"
  demand (itemsGroups ctx (hostView w s.call s.compiled) s.plan.items == some groups)
    "plan transcript groups mismatch"
  return (planWires s).filterMap fun (n, isPoint) =>
    if reaches (changed w n isPoint) then some n else none

/-! ### Changed artifacts -/

/-- Every document that differs from this one in one leaf or one missing element. -/
partial def variants (path : String) : Json → List (String × Json)
  | .str text => [(path, .str (text ++ "1"))]
  | .num n => [(path, .num ⟨n.mantissa + 1, n.exponent⟩)]
  | .bool b => [(path, .bool !b)]
  | .null => [(path, .bool Bool.true)]
  | .arr parts => parts.toList.zipIdx.flatMap fun (part, i) =>
      (s!"{path}[{i}] removed", .arr (parts.toList.eraseIdx i).toArray) ::
        (variants s!"{path}[{i}]" part).map fun (at_, v) => (at_, .arr (parts.setIfInBounds i v))
  | .obj members => members.toList.flatMap fun (name, part) =>
      (s!"{path}.{name} removed", .obj (members.erase name)) ::
        (variants s!"{path}.{name}" part).map fun (at_, v) => (at_, .obj (members.insert name v))

/-- The equivalence does not read the plan's copies of the state schema, the constructor
and the circuit. `sourceState` compares the slot names. -/
def unread : List String := ["state", "constructor", "circuit"]

def refusePlans (s : Subject) (raw : Json) : Check Nat := do
  demand (agrees s.call s.compiled (← decodePlan s.call raw))
    "refused the emitted plan"
  NativeRelationJson.refuseLayouts (fun changed => (decodePlan s.call changed).isOk) raw
  let mut count := 4
  for (name, part) in (← raw.getObj?).toList do
    if unread.contains name then continue
    for (path, value) in variants name part do
      count := count + 1
      match decodePlan s.call (raw.setObjVal! name value) with
      | .error _ => pure ()
      | .ok plan => demand (!agrees s.call s.compiled plan) s!"accepted a changed plan: {path}"
  return count

def admits (s : Subject) (steps : List Step) : _root_.Bool :=
  match compileEntry steps s.call with
  | some c => agrees s.call c s.plan && publishes steps s.call c
  | none => Bool.false

/-- When the circuit builds a point from two coordinates, it also compares them with the
coordinates of the result. Both rows that define the point already fix those coordinates. -/
def implied (steps : List Step) : Step → _root_.Bool
  | .base (.shared (.scalar (.equal a b))) => steps.any fun
    | .base (.shared (.fromCoordinates x y p)) => steps.any fun
      | .base (.shared (.intoCoordinates q x' y')) => p == q &&
        ((a, b) == (x, .reference x') || (a, b) == (y, .reference y'))
      | _ => Bool.false
    | _ => Bool.false
  | _ => Bool.false

/-- The circuits that lack one row. Every wire and constraint is accounted for, so only an
implied comparison can be left out. The decoder itself requires the return row. -/
def withoutRow (s : Subject) : List (String × List Step) :=
  s.steps.dropLast.zipIdx.filterMap fun (step, i) =>
    if implied s.steps step then none else some (s!"no row {i}", s.steps.eraseIdx i)

/-- Each returned operand, replaced by another returned or input wire or left out, and the
return row with one more operand. -/
def changedReturns (s : Subject) : List (String × List Step) :=
  let returned := returnRow s.steps
  let inputs := inputNames .«public» s.steps ++ inputNames .«private» s.steps
  let pool := (returned ++ inputs.map (NativeRelation.Operand.reference ·.2)).eraseDups
  let changed := returned.zipIdx.flatMap fun (a, k) =>
    returned.eraseIdx k :: (pool.filter (· != a)).map (returned.set k)
  (pool.head?.toList.map (returned ++ [·]) ++ changed).map fun args =>
    (s!"returns {repr args}", s.steps.dropLast ++ [instr (.output args)])

/-- Each activity wire and operand of an Impact row, replaced by another published one. -/
def changedImpacts (s : Subject) : List (String × List Step) :=
  let pool := ((s.steps.filterMap impactRow).flatMap fun r => r.1 :: r.2).eraseDups
  let other (a : NativeRelation.Operand) := (pool[(pool.idxOf a + 1) % pool.length]?).getD a
  s.steps.zipIdx.flatMap fun (step, i) => match impactRow step with
    | none => []
    | some (g, inputs) =>
      let changed := (other g, inputs) ::
        inputs.zipIdx.map fun (a, k) => (g, inputs.set k (other a))
      changed.map fun (g, inputs) =>
        (s!"another Impact row {i}", s.steps.set i (instr (.impact g inputs)))

/-- One more row before the return row, which the pinned VM can refuse although the row's own
constraint holds. The operand is a wire that the circuit holds to more than one bit. -/
def strayRows (s : Subject) : Check (List (String × List Step)) := do
  let widths := s.steps.filterMap fun
    | .base (.shared (.scalar (.bits (.reference n) width))) => some (n, width)
    | _ => none
  let some (wide, _) := widths.find? (1 < ·.2) | throw "no wide wire"
  let literal (n : Nat) := NativeRelation.Operand.immediate (NativeRelation.scalar n)
  let (one, two) := (literal 1, literal 2)
  let rows := [instr (.lessThan (.reference wide) one 1 "%stray"),
    instr (.lessThan one (.reference wide) 1 "%stray"), instr (.lessThan one two 1 "%stray"),
    instr (.assert (.reference wide)), instr (.assert two), .guardedInput wide "%stray"]
  return rows.map fun stray =>
    (s!"an added row {repr stray}", s.steps.dropLast ++ stray :: s.steps.getLast?.toList)

def refuseCircuits (s : Subject) (circuits : List (String × List Step)) : Check Nat := do
  demand (admits s s.steps) "refused the emitted circuit"
  let results := circuits.map fun (label, steps) =>
    (label, Task.spawn fun _ => admits s steps)
  for (label, accepted) in results do demand (!accepted.get) s!"accepted a circuit with {label}"
  return circuits.length

/-- The decoder requires a return row with the number of fields that the header declares. -/
def refuseHeader (raw : Json) : Check Unit := do
  let refused (changed : Json) (expected : String) : Check Unit :=
    match decode changed with
    | .error reason => demand (reason == expected) reason
    | .ok _ => throw s!"decoded a changed circuit, expected: {expected}"
  let rows ← (← raw.getObjVal? "instructions").getArr?
  refused (raw.setObjVal! "instructions" (.arr rows.pop)) "missing return row"
  let declared ← (← raw.getObjVal? "outputs").getArr?
  refused (raw.setObjVal! "outputs" (.arr (declared.push "Scalar<BLS12-381>")))
    "wrong token call header"

def subject (call : Entrypoint) (zkir impact : ArtifactBytes.Bytes) : Check Subject := do
  demand (check call zkir impact) s!"{call.name}: the artifacts do not check"
  let steps ← decodeBytes zkir
  let some compiled := compileEntry steps call | throw "the circuit does not compile"
  return ⟨call, steps, ← planBytes call impact, compiled⟩

def load (dir : String) (call : Entrypoint) : IO (Subject × Json × Json) := do
  let stem := s!"{dir}/OpenZeppelinPort.ConfidentialToken.{call.name}"
  let document (path : String) : IO (ArtifactBytes.Bytes × Json) := do
    let bytes ← IO.FS.readBinFile path
    let some text := String.fromUTF8? bytes | throw (IO.userError s!"{path} is not UTF-8")
    return (bytes.data.toList, ← IO.ofExcept (Json.parse text))
  let (zkir, circuit) ← document (stem ++ ".zkir")
  let (impact, plan) ← document (stem ++ ".impact.json")
  return (← IO.ofExcept (subject call zkir impact), circuit, plan)

/-- The published statement, with both sides written out. A theorem that gains a premise or
loses a conclusion no longer has this type. -/
def Statement (call : Entrypoint) : Prop :=
  ∀ {ctx : EvalContext} {state : LedgerState} {xs : Ledger}
    {circuit impact : ArtifactBytes.Bytes} {streams : NativeRelation.InputStreams}
    {prior : List Cell} {returned : List NativeRelation.Scalar} {last : Machine},
    check call circuit impact = Bool.true →
    ctx.modulus = Field.modulus →
    (∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x, y)) →
    ∀ hash : NativeRelation.Hash, encodeState state = some xs →
    ((∃ steps c plan w,
      decodeBytes circuit = .ok steps ∧
      compileEntry steps call = some c ∧
      planBytes call impact = .ok plan ∧
      Satisfies ctx hash steps w streams ∧
      plan.run ctx (hostView w call c) (start xs prior) = some last ∧
      itemsGroups ctx (hostView w call c) plan.items = some (circuitGroups w steps) ∧
      returned = (returnRow steps).map (·.read w.native)) ↔
    (∃ (env outputs made values final : EvalEnv) (next : LedgerState) (log : List Event)
      (successor : Ledger),
      Presented ctx env call.circuit.inputs ∧
      call.run ctx env state = .ok (outputs, next) ∧
      call.circuit.run ctx env = .ok made ∧
      observe ctx (guarded call) (made ++ env) (entering state) =
        .ok (final, next, log) ∧
      streams = ⟨argumentTape .«public» call.circuit.inputs env ++ log.flatMap Event.tape,
        argumentTape .«private» call.circuit.inputs env⟩ ∧
      encodeState next = some successor ∧
      last = start successor (prior ++ argumentCells call.circuit.inputs env ++
        log.flatMap Event.cells) ∧
      outputs = made ++ values ∧ returned = returnTape values))

example : Statement ConfidentialTokenApprove.approveEntry :=
  ConfidentialTokenApprove.Native.iff_source

example : Statement ConfidentialTokenTransferConservation.transferEntry :=
  ConfidentialTokenTransfer.Native.iff_source

example : Statement ConfidentialTokenRegister.Native.registerEntry :=
  ConfidentialTokenRegister.Native.iff_source

example : Statement ConfidentialTokenSweep.Native.sweepEntry :=
  ConfidentialTokenSweep.Native.iff_source

example : Statement ConfidentialTokenTransferFrom.Native.transferFromEntry :=
  ConfidentialTokenTransferFrom.Native.iff_source

example : Statement ConfidentialTokenMove.Native.moveEntry :=
  ConfidentialTokenMove.Native.iff_source

example : Statement ConfidentialTokenClearMemos.Native.clearMemosEntry :=
  ConfidentialTokenClearMemos.Native.iff_source

example : Statement ConfidentialTokenBurn.burnEntry :=
  ConfidentialTokenBurn.Native.iff_source

example : Statement ConfidentialTokenBurnFrom.burnFromEntry :=
  ConfidentialTokenBurnFrom.Native.iff_source

example : Statement ConfidentialTokenReads.Native.totalSupplyEntry :=
  ConfidentialTokenReads.Native.totalSupply

example : Statement ConfidentialTokenReads.Native.isRegisteredEntry :=
  ConfidentialTokenReads.Native.isRegistered

example : Statement ConfidentialTokenReads.Native.balanceOfEntry :=
  ConfidentialTokenReads.Native.balanceOf

example : Statement ConfidentialTokenReads.Native.pendingOfEntry :=
  ConfidentialTokenReads.Native.pendingOf

example : Statement ConfidentialTokenReads.Native.computeAccountIdEntry :=
  ConfidentialTokenReads.Native.computeAccountId

example : Statement ConfidentialTokenReads.Native.allowanceEntry :=
  ConfidentialTokenReads.Native.allowance

/-- The entrypoints whose equivalence is an instance of the general theorem. -/
def proved : List Entrypoint := [
  ConfidentialTokenApprove.approveEntry, ConfidentialTokenTransferConservation.transferEntry,
  ConfidentialTokenRegister.Native.registerEntry, ConfidentialTokenSweep.Native.sweepEntry,
  ConfidentialTokenTransferFrom.Native.transferFromEntry, ConfidentialTokenMove.Native.moveEntry,
  ConfidentialTokenClearMemos.Native.clearMemosEntry, ConfidentialTokenBurn.burnEntry,
  ConfidentialTokenBurnFrom.burnFromEntry, ConfidentialTokenReads.Native.totalSupplyEntry,
  ConfidentialTokenReads.Native.isRegisteredEntry, ConfidentialTokenReads.Native.balanceOfEntry,
  ConfidentialTokenReads.Native.pendingOfEntry,
  ConfidentialTokenReads.Native.computeAccountIdEntry,
  ConfidentialTokenReads.Native.allowanceEntry]

end TokenCallNative

open TokenCallNative OpenZeppelinPort

def main (args : List String) : IO Unit := do
  let [name, fixture, dir] := args
    | throw <| IO.userError "expected an entrypoint, a native fixture and an artifact directory"
  let some call := proved.find? (·.name == name)
    | throw <| IO.userError s!"no equivalence for {name}"
  let (s, circuit, plan) ← load dir call
  let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile fixture))
  let generator ← IO.ofExcept do
    let [x, y] ← fields (← raw.getObjVal? "generator") | throw "invalid generator"
    return (x, y)
  let cases ← IO.ofExcept do
    (← (← raw.getObjVal? "cases").getArr?).filterM fun case =>
      return (← case.getObjValAs? String "entry") == name
  if cases.isEmpty then throw <| IO.userError s!"no native case for {name}"
  let mut unnoticed := (planWires s).map Prod.fst
  for case in cases do
    let label ← IO.ofExcept (case.getObjValAs? String "label")
    let free ← match runCase s generator case with
      | .ok free => pure free
      | .error reason => throw <| IO.userError s!"{name}, {label}: {reason}"
    IO.println s!"{name}: {label} matches, {free.length} plan wires are inactive"
    unnoticed := unnoticed.filter free.contains
  unless unnoticed.isEmpty do
    throw <| IO.userError s!"{name}: no case notices a change to {unnoticed}"
  IO.println s!"{name}: every one of the {(planWires s).length} plan wires is observed"
  IO.println s!"{name}: {← IO.ofExcept (refusePlans s plan)} changed plans refused"
  IO.ofExcept (refuseHeader circuit)
  let dropped ← IO.ofExcept (refuseCircuits s (withoutRow s))
  IO.println s!"{name}: {dropped + 1} circuits without a row refused"
  let changed ← IO.ofExcept (refuseCircuits s (changedImpacts s))
  IO.println s!"{name}: {changed} changed Impact rows refused"
  let returned ← IO.ofExcept (refuseCircuits s (changedReturns s))
  IO.println s!"{name}: {returned} changed return rows refused"
  let added ← IO.ofExcept (strayRows s >>= refuseCircuits s)
  IO.println s!"{name}: {added} added rows refused"
