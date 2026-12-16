import proofs.GuardedWitnessOperation

/-! A closed interpreter for the two paths in GuardedWitness.claim.
It assumes well-typed provider replies and an initially empty staged journal. -/
namespace Noctium.GuardedWitnessControl

open Lean Verification NativeRelation

inductive Step where
  | flag | yesAmount | noAmount | unit | empty | checkAmount | stage | tail | checkTail | finish

def yes : List Step := [.yesAmount, .checkAmount, .unit, .stage]
def no : List Step := [.empty, .noAmount, .checkAmount, .stage]
def rest : List Step := [.tail, .checkTail, .finish]

private def span : Json := json% {"line":1,"file":"","column":1}
private def ref (name : String) : Json :=
  json% {"tag":"reference","name":$(toJson name),"span":$(span)}
private def call (site name : String) (args : List Json := []) : Json :=
  json% {"tag":"witnessCall","site":$(toJson site),"name":$(toJson name),
    "arguments":$(toJson args),"span":$(span)}
private def bindCall (name ty : String) (value : Json) : Json :=
  json% {"tag":"bind","name":$(toJson name),"type":$(toJson ty),"value":$(value),"span":$(span)}
private def assertion (name : String) : Json :=
  json% {"tag":"assert","span":$(span),"condition":{"tag":"eq","span":$(span),
    "left":$(ref name),"right":$(ref "expected")}}

private def encode : Step → Json
  | .flag => bindCall "choice" "Bool" (call "choice" "flag")
  | .yesAmount => bindCall "amount" "Native" (call "yes-amount" "yesAmount")
  | .noAmount => bindCall "amount" "Native" (call "no-amount" "noAmount")
  | .unit => json% {"tag":"evaluate","value":$(call "yes-unit" "unit"),"span":$(span)}
  | .empty => json% {"tag":"evaluate","value":$(call "no-empty" "empty"),"span":$(span)}
  | .checkAmount => assertion "amount"
  | .stage => json% {"tag":"stage","span":$(span),"key":"guarded/last","type":"Native",
      "capability":"private","value":$(ref "amount")}
  | .tail => bindCall "after" "Native" (call "after" "tail" [ref "expected"])
  | .checkTail => assertion "after"
  | .finish => json% {"tag":"return","value":$(ref "expected"),"span":$(span)}

def functions (left right suffix : List Step) : Json :=
  let branch := json% {"tag":"if","span":$(span),
    "condition":{"tag":"disclose","span":$(span),"value":$(ref "choice")},
    "yes":$(toJson (left.map encode)),"no":$(toJson (right.map encode))}
  let body := encode .flag :: branch :: suffix.map encode
  json% [{"id":"s0d0","name":"main","parameters":[{"name":"expected","type":"Native"}],
    "resultType":"Native","body":$(toJson body)}]

private def routes (binding : Json) : Option (List (String × String × List String)) := do
  let rows ← (binding.getObjValAs? (List Json) "calls").toOption
  rows.mapM fun row => do
    pure (← (row.getObjValAs? String "site").toOption,
      ← (row.getObjValAs? String "name").toOption,
      ← (row.getObjValAs? (List String) "inputs").toOption)

def checked (control : Json) : _root_.Bool :=
  ((do
    let text ← (control.getObjValAs? String "binding").toOption
    let route ← routes (← (Json.parse text).toOption)
    let startId ← (control.getObjValAs? String "entry").toOption
    let body ← (control.getObjVal? "functions").toOption
    pure (startId == "s0d0" && body == functions yes no rest &&
      route == [("choice","flag",["$helper1"]), ("yes-amount","yesAmount",["$helper4"]),
        ("yes-unit","unit",[]), ("after","tail",["$helper9"]), ("no-empty","empty",[]),
        ("no-amount","noAmount",["$helper12"]), ("after","tail",["$helper16"])])
    ) : Option _root_.Bool).getD Bool.false

abbrev Event := String × Option Scalar
abbrev Result := List Event × Option (Scalar × List Scalar)

private def visit (name : String) (staged : Option Scalar) (r : Result) : Result :=
  ((name, staged) :: r.1, r.2)

private def execute (x amount tail : Scalar) (choice : _root_.Bool) :
    List Step → Option Scalar → Result
  | [], _ => ([], none)
  | step :: more, staged =>
    let next := execute x amount tail choice more
    match step with
    | .flag => visit "flag" staged (next staged)
    | .yesAmount => visit "yesAmount" staged (next staged)
    | .noAmount => visit "noAmount" staged (next staged)
    | .unit => visit "unit" staged (next staged)
    | .empty => visit "empty" staged (next staged)
    | .tail => visit "tail" staged (next staged)
    | .checkAmount => if amount = x then next staged else ([], none)
    | .checkTail => if tail = x then next staged else ([], none)
    | .stage => next (some amount)
    | .finish => ([], staged.map fun v => (v, if choice then [one, amount, tail, zero, zero]
        else [zero, zero, zero, amount, tail]))

def run (control : Json) (choice : _root_.Bool) (x amount tail : Scalar) : Option Result :=
  if checked control then
    some (execute x amount tail choice (.flag :: ((if choice then yes else no) ++ rest)) none)
  else none

def early (choice : _root_.Bool) : List Event :=
  if choice then [("flag", none), ("yesAmount", none)]
  else [("flag", none), ("empty", none), ("noAmount", none)]

def full (choice : _root_.Bool) (x : Scalar) : List Event :=
  early choice ++ (if choice then [("unit", none)] else []) ++ [("tail", some x)]

theorem schedule (control : Json) (ok : checked control = Bool.true) (choice : _root_.Bool)
    (x amount tail : Scalar) :
    run control choice x amount tail = some (
      if amount = x then (full choice x, if tail = x then
        some (x, GuardedWitnessRelation.slots x choice) else none)
      else (early choice, none)) := by
  cases choice <;> by_cases a : amount = x <;> by_cases t : tail = x <;>
    simp [run, ok, yes, no, rest, execute, visit, full, early, GuardedWitnessRelation.slots, a, t]

theorem completion_iff (control : Json) (ok : checked control = Bool.true)
    (choice : _root_.Bool) (x amount tail staged : Scalar) (events : List Event)
    (fields : List Scalar) :
    run control choice x amount tail = some (events, some (staged, fields)) ↔
    amount = x ∧ tail = x ∧ events = full choice x ∧ staged = x ∧
      fields = GuardedWitnessRelation.slots x choice := by
  rw [schedule control ok]
  by_cases a : amount = x <;> by_cases t : tail = x <;>
    simp [a, t, eq_comm]

/-- Feed precisely the completed provider transcript into the checked native
relation and ledger schedule, without assuming a successful native run. -/
theorem completed_native (control raw call : Json) (ok : checked control = Bool.true)
    (matched : GuardedWitnessImpact.Matches raw)
    (relation : GuardedWitnessRelation.checked call = Bool.true)
    (choice : _root_.Bool) (x amount tail staged old : Scalar) (events : List Event)
    (fields : List Scalar)
    (done : run control choice x amount tail = some (events, some (staged, fields)))
    (hash : Hash) :
    GuardedWitnessImpact.Accepted raw call hash x old x staged fields
      (GuardedWitnessImpact.successor x) := by
  obtain ⟨_, _, _, rfl, rfl⟩ :=
    (completion_iff control ok choice x amount tail staged events fields).mp done
  exact GuardedWitnessOperation.both_branches raw call matched relation hash _ old choice

end Noctium.GuardedWitnessControl
