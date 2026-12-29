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

private def sequenceItems (read : TSyntax `nlexpr → α) (items : Array (TSyntax `noctium_tuple_item)) :
    Option (List (SequenceItem α)) :=
  items.toList.mapM fun (item : TSyntax `noctium_tuple_item) =>
    match item with
    | `(noctium_tuple_item| ..$value:nlexpr) => some {spread := Bool.true, value := read value}
    | `(noctium_tuple_item| $value:nlexpr) => some {spread := Bool.false, value := read value}
    | _ => none

private def recordFields (read : TSyntax `nlexpr → α) (fields : Array (TSyntax `noctium_record_field)) :
    Option (List (RecordField α)) :=
  fields.toList.mapM fun (site : TSyntax `noctium_record_field) =>
    match site with
    | `(noctium_record_field| $name:ident := $value:nlexpr) =>
      some {site, name := some name, value := read value}
    | `(noctium_record_field| ..$value:nlexpr) => some {site, name := none, value := read value}
    | _ => none

def Aggregate.children : Aggregate α → List α
  | .absentScalar _ | .absentNamed _ | .absentPayload _ | .defaultScalar _ | .defaultPayload _
  | .enumMember .. => []
  | .branch _ _ value | .present value | .slice value .. | .field value _ | .enumTag value
  | .enumCast _ value | .enumDecode _ value | .codec _ _ value => [value]
  | .element value index => [value, index]
  | .either tag left right => [tag, left, right]
  | .record _ fields => fields.map (·.value)
  | .sequence _ items | .payloadVector _ items => items.map (·.value)

def readAggregates (read : TSyntax `nlexpr → α) (source : TSyntax `nlexpr) : Option (Aggregate α) :=
  match source with
  | `(nlexpr| left(Payload $codec:ident, $value)) => some (.branch .left codec (read value))
  | `(nlexpr| right(Payload $codec:ident, $value)) => some (.branch .right codec (read value))
  | `(nlexpr| either($tag, $left, $right)) => some (.either (read tag) (read left) (read right))
  | `(nlexpr| some($value)) => some (.present (read value))
  | `(nlexpr| none($type:nltype)) => some (.absentScalar type)
  | `(nlexpr| none($type:ident)) => some (.absentNamed type)
  | `(nlexpr| none(Payload $codec:ident)) => some (.absentPayload codec)
  | `(nlexpr| default(Payload $codec:ident)) => some (.defaultPayload codec)
  | `(nlexpr| default($type:nltype)) => some (.defaultScalar type)
  | `(nlexpr| record(Payload $codec:ident, { $fields,* })) =>
    .record codec <$> recordFields read fields.getElems
  | `(nlexpr| tuple($items,*)) => .sequence .tuple <$> sequenceItems read items.getElems
  | `(nlexpr| vector($items,*)) => .sequence .vector <$> sequenceItems read items.getElems
  | `(nlexpr| packBytes($items,*)) => .sequence .packed <$> sequenceItems read items.getElems
  | `(nlexpr| vector(Payload $codec:ident, [$items,*])) =>
    .payloadVector codec <$> sequenceItems read items.getElems
  | `(nlexpr| slice($value, $start:num, $stop:num)) => some (.slice (read value) start stop)
  | `(nlexpr| field($value, $name:ident)) => some (.field (read value) name)
  | `(nlexpr| elementAt($value, $index)) => some (.element (read value) (read index))
  | `(nlexpr| enumTag($value)) => some (.enumTag (read value))
  | `(nlexpr| enumMember($codec:ident, $variantName:ident)) => some (.enumMember codec variantName)
  | `(nlexpr| cast(Payload $codec:ident, $value:nlexpr)) => some (.enumCast codec (read value))
  | `(nlexpr| deserialize(Payload $codec:ident, $value)) => some (.enumDecode codec (read value))
  | `(nlexpr| encode($codec:ident, $value)) => some (.codec .encode codec (read value))
  | `(nlexpr| decode($codec:ident, $value)) => some (.codec .decode codec (read value))
  | _ => none

end Noctium.Surface
