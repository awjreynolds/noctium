import Noctium.Frontend.Syntax
import Noctium.IR

namespace RandomContracts
open Lean

def numeral (value : Nat) : TSyntax `num := Syntax.mkNumLit (toString value)

def quoted (value : String) : TSyntax `str := Syntax.mkStrLit value

def identifier (name : String) : Ident := mkIdent (Name.mkSimple name)

section
open scoped Noctium

structure Comparison where
  sign : TSyntax `nlorder
  holds : Nat → Nat → _root_.Bool

instance : Inhabited Comparison := ⟨⟨⟨.missing⟩, fun _ _ => _root_.Bool.false⟩⟩

def orders : List Comparison := Unhygienic.run do
  return [⟨← `(nlorder| <), (· < ·)⟩, ⟨← `(nlorder| <=), (· ≤ ·)⟩, ⟨← `(nlorder| >), (· > ·)⟩,
    ⟨← `(nlorder| >=), (· ≥ ·)⟩]

private def unsigned (maximum : Nat) : TSyntax `nltype := Unhygienic.run do
  let bits := maximum.log2 + 1
  if maximum + 1 == 2 ^ bits then `(nltype| UInt $(numeral bits))
  else `(nltype| UIntRange $(numeral (maximum + 1)))

def namedSyntax (name : String) : TSyntax `nltype :=
  Unhygienic.run `(nltype| $(identifier name):ident)

def typeSyntax : Noctium.Ty → TSyntax `nltype
  | .native => Unhygienic.run `(nltype| Native)
  | .bool => Unhygienic.run `(nltype| Bool)
  | .uint maximum => unsigned maximum
  | .bytes 32 => Unhygienic.run `(nltype| Bytes32)
  | .bytes length => Unhygienic.run `(nltype| Bytes $(numeral length))
  | _ => Unhygienic.run `(nltype| OpaqueBytes)

end

def typeText (type : Noctium.Ty) : String := Id.run do
  let source := typeSyntax type
  return match source.raw.getArgs.toList with
    | [head, value] => s!"{head.getAtomVal} {(value.isNatLit?.map toString).getD ""}"
    | [head] => head.getAtomVal
    | _ => ""

end RandomContracts
