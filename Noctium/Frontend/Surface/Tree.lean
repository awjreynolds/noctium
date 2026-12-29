import Noctium.Frontend.Surface.Aggregates
import Noctium.Frontend.Surface.Bytes
import Noctium.Frontend.Surface.Control
import Noctium.Frontend.Surface.Curves
import Noctium.Frontend.Surface.Hashes
import Noctium.Frontend.Surface.Number

namespace Noctium.Surface
open Lean

inductive Form (α : Type)
  | number (form : Number α)
  | bytes (form : ByteForm α)
  | curve (form : Curve α)
  | hash (form : Hash α)
  | aggregate (form : Aggregate α)
  | control (form : Control α)
  | unknown

inductive Tree
  | node (source : TSyntax `nlexpr) (form : Form Tree)

def Tree.source : Tree → TSyntax `nlexpr
  | .node source _ => source

def Tree.form : Tree → Form Tree
  | .node _ form => form

instance : Inhabited Tree := ⟨.node default .unknown⟩

instance : Coe Tree Syntax := ⟨fun tree => tree.source.raw⟩

private def readForm (read : TSyntax `nlexpr → α) (source : TSyntax `nlexpr) : Form α :=
  let form := Form.number <$> readNumber read source <|> Form.bytes <$> readBytes read source <|>
    Form.curve <$> readCurves read source <|> Form.hash <$> readHashes read source <|>
    Form.aggregate <$> readAggregates read source <|> Form.control <$> readControl read source
  form.getD .unknown

partial def readTree (source : TSyntax `nlexpr) : Tree :=
  .node source (readForm readTree source)

def expressionRoots (source : Syntax) : List Tree :=
  match source with
  | .node info kind children =>
    match readTree ⟨.node info kind children⟩ with
    | .node _ .unknown =>
      (children.attach.map fun ⟨child, _⟩ => expressionRoots child).toList.flatten
    | tree => [tree]
  | _ => []
termination_by sizeOf source
decreasing_by
  rename_i inside
  have := Array.sizeOf_lt_of_mem inside
  simp +arith
  omega

def Tree.children (tree : Tree) : List Tree :=
  match tree.form with
  | .number form => form.children
  | .bytes form => form.children
  | .curve form => form.children
  | .hash form => form.children
  | .aggregate form => form.children
  | .control form => form.children
  | .unknown => []

def Tree.numeral? (tree : Tree) : Option (TSyntax `num) :=
  match tree.form with
  | .number (.literal number) => some number
  | _ => none

end Noctium.Surface
