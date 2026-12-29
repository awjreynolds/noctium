import tests.RandomContracts.Meaning
import Lean.Data.Json

namespace RandomContracts

inductive Held where
  | leaves (values : List Meaning)
  | entries (rows : List (Meaning × Held))
  | rows (values : List (List Meaning))
  deriving Inhabited

inductive Outcome where
  | running
  | refused
  | lost
  deriving BEq

structure World where
  names : Environment
  state : List (String × Held)
  outcome : Outcome := .running

abbrev Act := World → World
abbrev Known := Environment → Meaning

namespace Act

def refuse : Act := fun world => {world with outcome := .refused}

def lose : Act := fun world => {world with outcome := .lost}

def after (first next : Act) : Act := fun world =>
  let world := first world
  if world.outcome == .running then next world else world

def given (value : Known) (next : Meaning → Act) : Act := fun world =>
  match value world.names with
  | .unknown => lose world
  | .fails => refuse world
  | held => next held world

def givenAll (values : List Known) (next : List Meaning → Act) : Act :=
  match values with
  | [] => next []
  | first :: rest => .given first fun held => givenAll rest fun others => next (held :: others)

def branch (condition : Known) (yes no : Act) : Act :=
  .given condition fun held => if held == .number 1 then yes else no

def bind (name : String) (value : Meaning) : Act := fun world =>
  {world with names := (name, value) :: world.names}

def bindAll (values : List (String × Meaning)) : Act := fun world =>
  {world with names := values ++ world.names}

def within (names : Environment → Environment) (act : Act) : Act := fun world =>
  {act {world with names := names world.names} with names := world.names}

def fetch (field : String) (next : Held → Act) : Act := fun world =>
  match world.state.lookup field with
  | some held => next held world
  | none => lose world

def store (field : String) (held : Held) : Act := fun world =>
  {world with state := world.state.map fun row => if row.1 == field then (field, held) else row}

def update (field : String) (change : Held → Option Held) : Act :=
  fetch field fun held => match change held with
    | some changed => store field changed
    | none => refuse

end Act

namespace Held

def find (key : Meaning) : Held → Option Held
  | .entries pairs => pairs.lookup key
  | _ => none

def put (held : Held) (key : Meaning) (value : Held) : Held :=
  match held with
  | .entries pairs => .entries ((key, value) :: pairs.filter (·.1 != key))
  | other => other

def drop (key : Meaning) : Held → Held
  | .entries pairs => .entries (pairs.filter (·.1 != key))
  | other => other

def size : Held → Nat
  | .entries pairs => pairs.length
  | .rows items => items.length
  | .leaves _ => 0

def number : Held → Nat
  | .leaves [.number held] => held
  | _ => 0

partial def same : Held → Held → Bool
  | .leaves left, .leaves right => left == right
  | .rows left, .rows right => left == right
  | .entries left, .entries right =>
    left.length == right.length && left.all fun (key, item) =>
      (right.lookup key).any (same item)
  | _, _ => false

open Lean (Json toJson) in
partial def json : Held → Json
  | .leaves values => Json.mkObj [("leaves", toJson (values.map Meaning.json))]
  | .rows values => Json.mkObj [("rows", toJson (values.map (·.map Meaning.json)))]
  | .entries pairs =>
    let rows := pairs.map fun (key, value) => Json.arr #[key.json, value.json]
    Json.mkObj [("entries", toJson (rows.toArray.qsort fun a b => a.compress < b.compress))]

end Held

end RandomContracts
