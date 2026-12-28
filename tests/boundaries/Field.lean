import Noctium.Field
import Noctium.Backend.Zkir

open Lean Noctium

structure FieldCase where
  text : String
  decimal : Bool
  field : Bool
  deriving FromJson

def main : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile "tests/boundaries/field.json"))
  let cases ← IO.ofExcept (fromJson? (α := Array FieldCase) json)
  unless cases.size == 5 && Field.modulus == Backend.Zkir.nativeModulus do
    throw (IO.userError "field boundary or modulus mismatch")
  for row in cases do
    let number := row.text.toNat?.filter fun n => toString n == row.text
    let decoded := number.bind fun n => (Field.encode n >>= Field.decode).toOption
    unless number.isSome == row.decimal && decoded.isSome == row.field &&
        (decoded.map toString).getD row.text == row.text do
      throw (IO.userError s!"field boundary mismatch for {row.text}")
  IO.println s!"passed {cases.size} field boundaries"
