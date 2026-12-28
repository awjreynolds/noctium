import Noctium.Frontend.Syntax

namespace Noctium.Surface
open Lean

inductive Side
  | left
  | right

inductive SequenceKind
  | tuple
  | vector
  | packed

inductive CodecDirection
  | encode
  | decode

structure RecordField (α : Type) where
  site : TSyntax `noctium_record_field
  name : Option Ident
  value : α

structure SequenceItem (α : Type) where
  spread : _root_.Bool
  value : α

inductive Aggregate (α : Type)
  | branch (side : Side) (codec : Ident) (value : α)
  | either (tag left right : α)
  | present (value : α)
  | absentScalar (type : TSyntax `nltype)
  | absentNamed (type : Ident)
  | absentPayload (codec : Ident)
  | defaultScalar (type : TSyntax `nltype)
  | defaultPayload (codec : Ident)
  | record (codec : Ident) (fields : List (RecordField α))
  | sequence (kind : SequenceKind) (items : List (SequenceItem α))
  | payloadVector (codec : Ident) (items : List (SequenceItem α))
  | slice (value : α) (start stop : TSyntax `num)
  | field (value : α) (name : Ident)
  | element (value index : α)
  | enumTag (value : α)
  | enumMember (codec variant : Ident)
  | enumCast (codec : Ident) (value : α)
  | enumDecode (codec : Ident) (value : α)
  | codec (direction : CodecDirection) (codec : Ident) (value : α)

private def sequenceItems (items : Array (TSyntax `noctium_tuple_item)) :
    Option (List (SequenceItem (TSyntax `nlexpr))) :=
  items.toList.mapM fun item => (tupleItem item).map fun (spread, value) => {spread, value}

private def recordFields (fields : Array (TSyntax `noctium_record_field)) :
    Option (List (RecordField (TSyntax `nlexpr))) :=
  fields.toList.mapM fun site => (recordField site).map fun (name, value) => {site, name, value}

def readAggregates (source : TSyntax `nlexpr) : Option (Aggregate (TSyntax `nlexpr)) :=
  match source with
  | `(nlexpr| left(Payload $codec:ident, $value)) => some (.branch .left codec value)
  | `(nlexpr| right(Payload $codec:ident, $value)) => some (.branch .right codec value)
  | `(nlexpr| either($tag, $left, $right)) => some (.either tag left right)
  | `(nlexpr| some($value)) => some (.present value)
  | `(nlexpr| none($type:nltype)) => some (.absentScalar type)
  | `(nlexpr| none($type:ident)) => some (.absentNamed type)
  | `(nlexpr| none(Payload $codec:ident)) => some (.absentPayload codec)
  | `(nlexpr| default(Payload $codec:ident)) => some (.defaultPayload codec)
  | `(nlexpr| default($type:nltype)) => some (.defaultScalar type)
  | `(nlexpr| record(Payload $codec:ident, { $fields,* })) =>
    .record codec <$> recordFields fields.getElems
  | `(nlexpr| tuple($items,*)) => .sequence .tuple <$> sequenceItems items.getElems
  | `(nlexpr| vector($items,*)) => .sequence .vector <$> sequenceItems items.getElems
  | `(nlexpr| packBytes($items,*)) => .sequence .packed <$> sequenceItems items.getElems
  | `(nlexpr| vector(Payload $codec:ident, [$items,*])) =>
    .payloadVector codec <$> sequenceItems items.getElems
  | `(nlexpr| slice($value, $start:num, $stop:num)) => some (.slice value start stop)
  | `(nlexpr| field($value, $name:ident)) => some (.field value name)
  | `(nlexpr| elementAt($value, $index)) => some (.element value index)
  | `(nlexpr| enumTag($value)) => some (.enumTag value)
  | `(nlexpr| enumMember($codec:ident, $variantName:ident)) => some (.enumMember codec variantName)
  | `(nlexpr| cast(Payload $codec:ident, $value:nlexpr)) => some (.enumCast codec value)
  | `(nlexpr| deserialize(Payload $codec:ident, $value)) => some (.enumDecode codec value)
  | `(nlexpr| encode($codec:ident, $value)) => some (.codec .encode codec value)
  | `(nlexpr| decode($codec:ident, $value)) => some (.codec .decode codec value)
  | _ => none

end Noctium.Surface
