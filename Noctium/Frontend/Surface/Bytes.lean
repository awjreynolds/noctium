import Noctium.Frontend.Syntax

namespace Noctium.Surface
open Lean

inductive Reversal
  | digest
  | string

inductive ByteConversion
  | fromScalar
  | fromNative
  | toNative

inductive Decoder
  | wire
  | canonical
  | reducing

inductive ByteForm (α : Type)
  | digestLiteral (text : TSyntax `str)
  | literal (length : TSyntax `num) (text : TSyntax `str)
  | byte (value : α) (index : TSyntax `num)
  | reverse (width : Reversal) (value : α)
  | slice (value : α) (start stop : TSyntax `num)
  | concat (left right : α)
  | convert (conversion : ByteConversion) (value : α)
  | encode (value : α) (length : TSyntax `num)
  | serialize (value : α) (length : TSyntax `num)
  | decode (decoder : Decoder) (target : TSyntax `nltype) (value : α)

def ByteForm.children : ByteForm α → List α
  | .digestLiteral _ | .literal .. => []
  | .byte value _ | .reverse _ value | .slice value .. | .convert _ value | .encode value _
  | .serialize value _ | .decode _ _ value => [value]
  | .concat left right => [left, right]

def readBytes (read : TSyntax `nlexpr → α) (source : TSyntax `nlexpr) : Option (ByteForm α) :=
  match source with
  | `(nlexpr| bytes32($text:str)) => some (.digestLiteral text)
  | `(nlexpr| bytes($length:num, $text:str)) => some (.literal length text)
  | `(nlexpr| byteAt($value, $index:num)) => some (.byte (read value) index)
  | `(nlexpr| reverseBytes32($value)) => some (.reverse .digest (read value))
  | `(nlexpr| reverseBytes($value)) => some (.reverse .string (read value))
  | `(nlexpr| sliceBytes($value, $start:num, $stop:num)) => some (.slice (read value) start stop)
  | `(nlexpr| concatBytes($left, $right)) => some (.concat (read left) (read right))
  | `(nlexpr| toBytes32($value)) => some (.convert .fromScalar (read value))
  | `(nlexpr| upgradeFromNative($value)) => some (.convert .fromNative (read value))
  | `(nlexpr| degradeToNative($value)) => some (.convert .toNative (read value))
  | `(nlexpr| toBytes($value, $length:num)) => some (.encode (read value) length)
  | `(nlexpr| serialize($value, $length:num)) => some (.serialize (read value) length)
  | `(nlexpr| deserialize($target:nltype, $value)) => some (.decode .wire target (read value))
  | `(nlexpr| fromBytes($target:nltype, $value)) => some (.decode .canonical target (read value))
  | `(nlexpr| reduceBytes($target:nltype, $value)) => some (.decode .reducing target (read value))
  | _ => none

end Noctium.Surface
