import Noctium.Frontend.Syntax
import Noctium.ScalarPolicy

namespace Noctium.Surface
open Lean

inductive Gate
  | conjunction
  | disjunction
  | difference

inductive ShortCircuit
  | andThen
  | orElse

inductive ConditionalSpelling
  | call
  | words

inductive ForeignOperator
  | minus
  | doubleEquals

inductive Number (α : Type)
  | literal (value : TSyntax `num)
  | boolean (value : _root_.Bool)
  | uint (value : TSyntax `num)
  | arithmetic (operation : ScalarPolicy.Binary) (left right : α)
  | inverse (value : α)
  | cast (target : TSyntax `nltype) (value : α)
  | order (comparison : TSyntax `nlorder) (left right : α)
  | equal (left right : α)
  | gate (gate : Gate) (left right : α)
  | negation (value : α)
  | shortCircuit (operation : ShortCircuit) (left right : α)
  | select (condition yes no : α)
  | foreignOperator (operator : ForeignOperator) (left right : α)
  | conditional (spelling : ConditionalSpelling) (condition yes no : α)

def Number.children : Number α → List α
  | .literal _ | .boolean _ | .uint _ => []
  | .inverse value | .cast _ value | .negation value => [value]
  | .arithmetic _ left right | .order _ left right | .equal left right | .gate _ left right
  | .shortCircuit _ left right | .foreignOperator _ left right => [left, right]
  | .select condition yes no | .conditional _ condition yes no => [condition, yes, no]

def readNumber (read : TSyntax `nlexpr → α) (source : TSyntax `nlexpr) : Option (Number α) :=
  match source with
  | `(nlexpr| $value:num) => some (.literal value)
  | `(nlexpr| true) => some (.boolean Bool.true)
  | `(nlexpr| false) => some (.boolean Bool.false)
  | `(nlexpr| uint($value:num)) => some (.uint value)
  | `(nlexpr| add($left, $right)) => some (.arithmetic .add (read left) (read right))
  | `(nlexpr| sub($left, $right)) => some (.arithmetic .sub (read left) (read right))
  | `(nlexpr| mul($left, $right)) => some (.arithmetic .mul (read left) (read right))
  | `(nlexpr| inv($value)) => some (.inverse (read value))
  | `(nlexpr| cast($target:nltype, $value:nlexpr)) => some (.cast target (read value))
  | `(nlexpr| $left:nlexpr $comparison:nlorder $right:nlexpr) =>
    some (.order comparison (read left) (read right))
  | `(nlexpr| eq($left, $right)) => some (.equal (read left) (read right))
  | `(nlexpr| boolAnd($left, $right)) => some (.gate .conjunction (read left) (read right))
  | `(nlexpr| boolOr($left, $right)) => some (.gate .disjunction (read left) (read right))
  | `(nlexpr| boolXor($left, $right)) => some (.gate .difference (read left) (read right))
  | `(nlexpr| boolNot($value)) => some (.negation (read value))
  | `(nlexpr| andThen($left, $right)) => some (.shortCircuit .andThen (read left) (read right))
  | `(nlexpr| orElse($left, $right)) => some (.shortCircuit .orElse (read left) (read right))
  | `(nlexpr| select($condition, $yes, $no)) => some (.select (read condition) (read yes) (read no))
  | `(nlexpr| ite($condition, $yes, $no)) =>
    some (.conditional .call (read condition) (read yes) (read no))
  | `(nlexpr| if $condition then $yes else $no) =>
    some (.conditional .words (read condition) (read yes) (read no))
  | `(nlexpr| $left:nlexpr - $right:nlexpr) =>
    some (.foreignOperator .minus (read left) (read right))
  | `(nlexpr| $left:nlexpr == $right:nlexpr) =>
    some (.foreignOperator .doubleEquals (read left) (read right))
  | _ => none

end Noctium.Surface
