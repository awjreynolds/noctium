import Noctium.Field
import Noctium.IR.Expression
import Noctium.EntryPointHash
import Lean.Data.Json

namespace RandomContracts
open Noctium (Ty)

inductive Meaning where
  | unknown
  | fails
  | number (value : Nat)
  | bytes (values : List Nat)
  deriving BEq, Inhabited

abbrev Environment := List (String × Meaning)

namespace Meaning

def bind (value : Meaning) (next : Meaning → Meaning) : Meaning :=
  match value with
  | .unknown => .unknown
  | .fails => .fails
  | known => next known

def onNumber (value : Meaning) (next : Nat → Meaning) : Meaning :=
  value.bind fun
    | .number held => next held
    | _ => .unknown

def onBytes (value : Meaning) (next : List Nat → Meaning) : Meaning :=
  value.bind fun
    | .bytes values => next values
    | _ => .unknown

def onNumbers (left right : Meaning) (next : Nat → Nat → Meaning) : Meaning :=
  match left, right with
  | .unknown, _ | _, .unknown => .unknown
  | _, _ => left.onNumber fun left => right.onNumber (next left)

def flag (value : Bool) : Meaning := .number (if value then 1 else 0)

def all (values : List Meaning) (next : List Meaning → Meaning) : Meaning :=
  if values.contains .unknown then .unknown
  else if values.contains .fails then .fails
  else next values

def allBytes (values : List Meaning) : Meaning :=
  all values fun known => .bytes (known.flatMap fun
    | .bytes values => values
    | .number value => [value]
    | _ => [])

def inField (value : Nat) : Meaning := .number (value % Noctium.Field.modulus)

def cast (target : Ty) (value : Meaning) : Meaning :=
  value.onNumber fun number => match target with
    | .bool => flag (number != 0)
    | .uint maximum => if number ≤ maximum then .number number else .fails
    | _ => .number number

def equal (left right : Meaning) : Meaning :=
  all [left, right] fun _ => flag (left == right)

def inverse (value : Meaning) : Meaning :=
  value.onNumber fun number =>
    if number == 0 then .fails
    else .number (Nat.powMod number (Noctium.Field.modulus - 2) Noctium.Field.modulus)

def either (condition yes no : Meaning) : Meaning :=
  condition.onNumber fun number => if number == 1 then yes else no

def select (condition yes no : Meaning) : Meaning :=
  all [condition, yes, no] fun _ => either condition yes no

def littleEndian (width value : Nat) : List Nat :=
  (List.range width).map fun index => value / 256 ^ index % 256

def fromLittleEndian (values : List Nat) : Nat :=
  values.foldr (fun byte total => byte + 256 * total) 0

def encode (length : Nat) (value : Meaning) : Meaning :=
  value.onNumber fun number =>
    if number < 256 ^ length then .bytes (littleEndian length number) else .fails

def byteWidth : Ty → Nat
  | .native => 32
  | .bool => 1
  | .uint maximum => if maximum == 0 then 0 else maximum.log2 / 8 + 1
  | .bytes length => length
  | _ => 0

private def padded (length : Nat) (values : List Nat) : List Nat :=
  (values ++ List.replicate length 0).take length

def serialize (type : Ty) (length : Nat) (value : Meaning) : Meaning :=
  value.bind fun
    | .number held => .bytes (padded length ([0, 0] ++ littleEndian (byteWidth type) held))
    | .bytes values => .bytes (padded length ([0, 0] ++ values))
    | other => other

private def within (type : Ty) (number : Nat) : Meaning :=
  match type with
  | .bool => if number ≤ 1 then .number number else .fails
  | .uint maximum => if number ≤ maximum then .number number else .fails
  | _ => if number < Noctium.Field.modulus then .number number else .fails

def canonical (type : Ty) (value : Meaning) : Meaning :=
  value.onBytes fun values => within type (fromLittleEndian values)

def reducing (value : Meaning) : Meaning :=
  value.onBytes fun values => inField (fromLittleEndian values)

def deserialize (type : Ty) (value : Meaning) : Meaning :=
  value.onBytes fun values =>
    let stop := 2 + byteWidth type
    let payload := (values.drop 2).take (byteWidth type)
    if (values.take 2).any (· != 0) || (values.drop stop).any (· != 0) then .fails
    else match type with
      | .bytes _ => .bytes payload
      | _ => within type (fromLittleEndian payload)

def slice (start length : Nat) (value : Meaning) : Meaning :=
  value.onBytes fun values => .bytes ((values.drop start).take length)

def digest (value : Meaning) : Meaning :=
  value.onBytes fun values =>
    let input : ByteArray := ⟨(values.map UInt8.ofNat).toArray⟩
    .bytes ((Noctium.EntryPointHash.sha256Bytes input).map UInt8.toNat)

def element (values : List Meaning) (index : Meaning) : Meaning :=
  all values fun _ => index.onNumber fun index => values.getD index .fails

open Lean (Json toJson) in
def json : Meaning → Json
  | .unknown => .null
  | .fails => .str "a refusal"
  | .number held => .str (toString held)
  | .bytes held => toJson held

end Meaning

end RandomContracts
