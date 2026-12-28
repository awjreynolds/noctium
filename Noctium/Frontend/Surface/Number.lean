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
  | conditional (spelling : ConditionalSpelling) (condition yes no : α)

def readNumber (source : TSyntax `nlexpr) : Option (Number (TSyntax `nlexpr)) :=
  match source with
  | `(nlexpr| $value:num) => some (.literal value)
  | `(nlexpr| true) => some (.boolean Bool.true)
  | `(nlexpr| false) => some (.boolean Bool.false)
  | `(nlexpr| uint($value:num)) => some (.uint value)
  | `(nlexpr| add($left, $right)) => some (.arithmetic .add left right)
  | `(nlexpr| sub($left, $right)) => some (.arithmetic .sub left right)
  | `(nlexpr| mul($left, $right)) => some (.arithmetic .mul left right)
  | `(nlexpr| inv($value)) => some (.inverse value)
  | `(nlexpr| cast($target:nltype, $value:nlexpr)) => some (.cast target value)
  | `(nlexpr| $left:nlexpr $comparison:nlorder $right:nlexpr) => some (.order comparison left right)
  | `(nlexpr| eq($left, $right)) => some (.equal left right)
  | `(nlexpr| boolAnd($left, $right)) => some (.gate .conjunction left right)
  | `(nlexpr| boolOr($left, $right)) => some (.gate .disjunction left right)
  | `(nlexpr| boolXor($left, $right)) => some (.gate .difference left right)
  | `(nlexpr| boolNot($value)) => some (.negation value)
  | `(nlexpr| andThen($left, $right)) => some (.shortCircuit .andThen left right)
  | `(nlexpr| orElse($left, $right)) => some (.shortCircuit .orElse left right)
  | `(nlexpr| select($condition, $yes, $no)) => some (.select condition yes no)
  | `(nlexpr| ite($condition, $yes, $no)) => some (.conditional .call condition yes no)
  | `(nlexpr| if $condition then $yes else $no) => some (.conditional .words condition yes no)
  | _ => none

end Noctium.Surface
