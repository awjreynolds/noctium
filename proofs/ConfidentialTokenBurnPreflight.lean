import proofs.ConfidentialTokenBurnSourceHistory

namespace OpenZeppelinPort.ConfidentialTokenBurn.Preflight

open Noctium Verification NativeRelation
open SourceHistory (step)
open ConfidentialTokenMintImpactMachine (Cell)
open ConfidentialTokenMintNativeMeaning (Witness)

def coordinate (env : EvalEnv) (key : String) (expected : Nat) : _root_.Bool :=
  match env.lookup key with
  | some (.native n) => n == expected
  | _ => Bool.false

-- A negative answer rules out source success. No hashes or curve operations
-- are needed. A positive answer still requires the full source checks.
def check (s : SourceState.Snapshot) (env : EvalEnv) : _root_.Bool := Id.run do
  let some i := SourceInputs.decode env | return Bool.false
  if i.amount.val > i.balance.val || i.amount.val > s.roots.supply.val then return Bool.false
  let some (.bytes 32 addr) := env.lookup "accountId" | return Bool.false
  let some v := LedgerWitness.readRecord s addr | return Bool.false
  return coordinate env "balanceC1X" v.a.val &&
    coordinate env "balanceC1Y" v.b.val &&
    coordinate env "balanceC2X" v.c.val &&
    coordinate env "balanceC2Y" v.d.val

variable {ctx : EvalContext} {state next : LedgerState} {env outputs : EvalEnv}
  {s : SourceState.Snapshot}

theorem necessary (modulus : ctx.modulus = Field.modulus)
    (coordinates : ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x,y))
    (snapshot : SourceState.prepare state = some s)
    (success : burnEntry.run ctx env state = .ok (outputs,next)) : check s env = Bool.true := by
  obtain ⟨values,_,run,_⟩ := run_steps ctx env outputs state next success
  obtain ⟨i, decoded, bound⟩ := SourceInputs.decoded run
  obtain ⟨p,rfl,loaded,account,x,y,z,t,funds,supply,_⟩ :=
    SourceExecution.prepared modulus coordinates bound snapshot success
  have record := LedgerWitness.read_iff.mpr (LedgerWitness.prepared loaded).2.1
  simp [check, coordinate, decoded, account, record, x, y, z, t, Nat.not_lt.mpr funds, Nat.not_lt.mpr supply]

/-- Preserve reference evaluation for unsupported snapshots. Only the success
result is observable here, not the diagnostic text of an exception. -/
def screened (ctx : EvalContext) (state : LedgerState) (env : EvalEnv) : Option LedgerState :=
  match SourceState.prepare state with
  | none => step ctx state env
  | some snap => if check snap env then step ctx state env else none

theorem equivalent (modulus : ctx.modulus = Field.modulus)
    (coordinates : ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x,y)) :
    screened ctx = step ctx := by
  funext st args
  unfold screened
  cases h : SourceState.prepare st with
  | none => rfl
  | some snap =>
    cases run : burnEntry.run ctx args st with
    | error e => simp [step, run, Except.toOption]
    | ok pair =>
      obtain ⟨out,next⟩ := pair
      simp [necessary modulus coordinates h run]

/-- Serial host policy: retain the prior state on error and log accepted calls
in submission order. The host does not commit any other state between calls. -/
def attempts (run : LedgerState → EvalEnv → Option LedgerState) :
    LedgerState → List EvalEnv → LedgerState × List EvalEnv
  | st, [] => (st, [])
  | st, a :: rest =>
    match run st a with
    | none => attempts run st rest
    | some next =>
      let (last, accepted) := attempts run next rest
      (last, a :: accepted)

theorem accepted (run : LedgerState → EvalEnv → Option LedgerState)
    (st : LedgerState) (calls : List EvalEnv) :
    (attempts run st calls).2.Sublist calls ∧
      (attempts run st calls).2.foldlM run st = some (attempts run st calls).1 := by
  induction calls generalizing st with
  | nil => exact ⟨List.Sublist.refl _, rfl⟩
  | cons a rest ih =>
    rw [attempts]
    cases first : run st a with
    | none => exact ⟨(ih st).1.cons a, (ih st).2⟩
    | some next =>
      refine ⟨(ih next).1.cons_cons a, ?_⟩
      change (a :: (attempts run next rest).2).foldlM run st = _
      rw [List.foldlM_cons, first]
      exact (ih next).2

theorem mixed {plan circuit : ArtifactBytes.Bytes}
    (planOk : ImpactBytes.check plan = Bool.true)
    (checked : CompleteWitness.check circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (coordinates : ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x,y))
    (base : Witness) (hash : Hash) (calls : List EvalEnv) (reads : List Cell)
    (snapshot : SourceState.prepare state = some s) :
    let result := attempts (screened ctx) state calls
    ∃ (t : SourceState.Snapshot) (ws : List Witness) (trace : List Cell),
      SourceState.prepare result.1 = some t ∧
      result.2.map SourceHistory.arguments = ws.map SourceHistory.inputs ∧
      (∀ w ∈ ws, History.valid ctx hash NativeProgram.expected w) ∧
      ws.foldlM (History.applyPlan plan ctx) (SourceState.machine s reads) =
        some (SourceState.machine t trace) ∧
      trace.length = reads.length + 10 * result.2.length ∧
      s.roots.supply.val = t.roots.supply.val + (ws.map History.cost).sum := by
  rw [equivalent modulus coordinates]
  have ran := (accepted (step ctx) state calls).2
  obtain ⟨t,ws,trace,ok,ordered,valid,planRun,len⟩ :=
    SourceHistory.replay planOk checked modulus coordinates base hash _ reads snapshot ran
  refine ⟨t,ws,trace,ok,ordered,valid,planRun,len,?_⟩
  exact SourceHistory.plan_supply planOk checked valid planRun

open SourceComplete.Example

#eval show IO Unit from do
  let addr := List.range 32
  let state := stateFor addr 17
  let first := arguments addr 2
  let some i := SourceInputs.decode first | throw <| IO.userError "fixture decode"
  let ctx := Prepare.exampleContext i addr
  let some snap := SourceState.prepare state | throw <| IO.userError "initial snapshot"
  let some after := step ctx state first | throw <| IO.userError "first debit"
  let some middle := SourceState.prepare after | throw <| IO.userError "middle snapshot"
  let last := [("balanceC1X", Value.native 2), ("balanceC2X", Value.native 14)] ++
    (arguments addr 10 10).filter (fun p => p.1 != "balanceC1X" && p.1 != "balanceC2X")
  let falseOpening := arguments addr 2 11
  unless check snap falseOpening && (step ctx state falseOpening).isNone do
    throw <| IO.userError "screen must defer opening checks to source"
  for bad in [[], arguments addr 13, arguments addr.reverse 2,
      ("balanceC1X", Value.native 1) :: first, ("balanceC2X", Value.native 1) :: first,
      ("balanceC1Y", Value.native 1) :: first, ("balanceC2Y", Value.native 1) :: first] do
    if check snap bad || (step ctx state bad).isSome then throw <| IO.userError "unexpected debit"
  let some low := SourceState.prepare (stateFor addr 1) | throw <| IO.userError "low supply"
  if check low first || check middle first || (step ctx after first).isSome then
    throw <| IO.userError "missed supply or stale ciphertext"
  let calls := [arguments addr 13, falseOpening, first, first, last, last]
  for run in [screened ctx, step ctx] do
    let (result, log) := attempts run state calls
    let some t := SourceState.prepare result | throw <| IO.userError "final snapshot"
    unless log == [first,last] && t.roots.supply.val == 5 do
      throw <| IO.userError "mixed burn history mismatch"
  IO.println "Direct burn mixed history accepted 2 of 6, supply 17 to 5"

end OpenZeppelinPort.ConfidentialTokenBurn.Preflight
