import Noctium.Compiler
import Noctium.Frontend

open Noctium

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
}

private def letters (count : Nat) : String := String.ofList (List.replicate count 'a')
private def accents (count : Nat) : String := String.ofList (List.replicate count 'é')
private def text (value : String) := canonical context .opaqueString value
private def bytes (count : Nat) := canonical context .opaqueBytes (List.replicate count 0)

#guard maxCellBytes == 32768
#guard maxOpaqueStringBytes == 32764
#guard text (letters 32763) && text (letters 32764) && !text (letters 32765)
#guard text (accents 16382) && !text (accents 16383)
#guard bytes 32762 && bytes 32763 && !bytes 32764

#guard (Value.opaqueString (letters 32764)).as .opaqueString |>.isSome
#guard (Value.opaqueString (letters 32765)).as .opaqueString |>.isNone

private def titled (title : String) : Contract := {
  name := "Titled"
  state := [{name := "title", kind := .cell .opaqueString}]
  «constructor» := some {
    initializers := [{state := "title", type := .opaqueString, value := .opaqueStringLiteral title}]}
}

private def refusal (title : String) : Option String :=
  match (titled title).validate Capabilities.source with
  | .ok _ => none
  | .error diagnostic => some diagnostic.message

#guard refusal (letters 32764) == none
#guard refusal (letters 32765) ==
  some "title takes 32769 bytes in a ledger cell, the limit is 32768 bytes"
