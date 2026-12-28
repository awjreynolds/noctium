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

def readBytes (source : TSyntax `nlexpr) : Option (ByteForm (TSyntax `nlexpr)) :=
  match source with
  | `(nlexpr| bytes32($text:str)) => some (.digestLiteral text)
  | `(nlexpr| bytes($length:num, $text:str)) => some (.literal length text)
  | `(nlexpr| byteAt($value, $index:num)) => some (.byte value index)
  | `(nlexpr| reverseBytes32($value)) => some (.reverse .digest value)
  | `(nlexpr| reverseBytes($value)) => some (.reverse .string value)
  | `(nlexpr| sliceBytes($value, $start:num, $stop:num)) => some (.slice value start stop)
  | `(nlexpr| concatBytes($left, $right)) => some (.concat left right)
  | `(nlexpr| toBytes32($value)) => some (.convert .fromScalar value)
  | `(nlexpr| upgradeFromNative($value)) => some (.convert .fromNative value)
  | `(nlexpr| degradeToNative($value)) => some (.convert .toNative value)
  | `(nlexpr| toBytes($value, $length:num)) => some (.encode value length)
  | `(nlexpr| serialize($value, $length:num)) => some (.serialize value length)
  | `(nlexpr| deserialize($target:nltype, $value)) => some (.decode .wire target value)
  | `(nlexpr| fromBytes($target:nltype, $value)) => some (.decode .canonical target value)
  | `(nlexpr| reduceBytes($target:nltype, $value)) => some (.decode .reducing target value)
  | _ => none

end Noctium.Surface
