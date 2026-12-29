import Noctium.Frontend.Core.Entry

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

private def hasNominalFieldRootRecordMapKey (schema : List (String × StateKind))
    (state : EntryEffects) (storage : TSyntax `ident) (keyFields : TSyntax `nlleaves) : _root_.Bool := Id.run do
  let storageName := storage.getId.toString
  let rootRecordMap := match schema.lookup storageName with
    | some (.tree (.recordMapKey ..)) | some (.tree (.recordMapComposite ..)) => _root_.Bool.true
    | _ => _root_.Bool.false
  let keyHasNominalField :=
    ((state.recordKeyFieldTypes.lookup storageName).getD []).any fun (_, sourceType) =>
      sourceType.nominalField.isSome
  return rootRecordMap && keyHasNominalField &&
    mentionsNominal state.nominalFieldBindings none keyFields.raw

private def hasNominalFieldRecordSetKey (schema : List (String × StateKind))
    (state : EntryEffects) (storage : TSyntax `ident) (parent : Option (TSyntax `nlexpr))
    (keyFields : TSyntax `nlleaves) : _root_.Bool := Id.run do
  let storageName := storage.getId.toString
  let recordSet := match schema.lookup storageName, parent with
    | some (.tree (.recordSet ..)), none => _root_.Bool.true
    | some (.tree (.map _ (.recordSet ..))), some owner =>
        !mentionsNominal state.nominalFieldBindings none owner.raw
    | _, _ => _root_.Bool.false
  let keyHasNominalField :=
    ((state.recordKeyFieldTypes.lookup storageName).getD []).any fun (_, sourceType) =>
      sourceType.nominalField.isSome
  return recordSet && keyHasNominalField &&
    mentionsNominal state.nominalFieldBindings none keyFields.raw

private def hasNominalFieldRootScalarSetKey (schema : List (String × StateKind))
    (state : EntryEffects) (storage : TSyntax `ident) (key : TSyntax `nlexpr) : _root_.Bool := Id.run do
  let storageName := storage.getId.toString
  let scalarSet := match schema.lookup storageName with
    | some (.tree (.set .native)) => _root_.Bool.true
    | _ => _root_.Bool.false
  let keyHasNominalField :=
    ((state.collectionNominals storage).pathFieldKeys.head?).join.isSome
  return scalarSet && keyHasNominalField &&
    mentionsNominal state.nominalFieldBindings none key.raw

private def hasNominalFieldRootScalarSetPath (schema : List (String × StateKind))
    (state : EntryEffects) (path : TSyntax `nlpath) : _root_.Bool :=
  match path with
  | `(nlpath| $storage:ident [ $key:nlexpr ]) =>
    hasNominalFieldRootScalarSetKey schema state storage key
  | _ => _root_.Bool.false

namespace Frontend.Core.Internal

def isRootScalarMap (schema : List (String × StateKind))
    (storage : TSyntax `ident) : _root_.Bool :=
  match schema.lookup storage.getId.toString with
  | some (.map ..) => _root_.Bool.true
  | _ => _root_.Bool.false

end Frontend.Core.Internal

private def isTwoKeyScalarMap (schema : List (String × StateKind))
    (storage : TSyntax `ident) : _root_.Bool :=
  match schema.lookup storage.getId.toString with
  | some (.tree (.map _ (.map _ (.scalar _)))) => _root_.Bool.true
  | _ => _root_.Bool.false

private def hasNominalFieldRootScalarMapPath (schema : List (String × StateKind))
    (state : EntryEffects) (path : TSyntax `nlpath) : _root_.Bool :=
  match path with
  | `(nlpath| $storage:ident [ $key:nlexpr ]) =>
    isRootScalarMap schema storage &&
      mentionsNominal state.nominalFieldBindings none key.raw
  | _ => _root_.Bool.false

private def hasNominalFieldTwoKeyScalarMapPath (schema : List (String × StateKind))
    (state : EntryEffects) (path : TSyntax `nlpath) : _root_.Bool :=
  match path with
  | `(nlpath| $storage:ident [ $first:nlexpr ] [ $second:nlexpr ]) =>
    isTwoKeyScalarMap schema storage &&
      (state.collectionNominals storage).pathFieldKeys.length == 2 &&
      (mentionsNominal state.nominalFieldBindings none first.raw ||
        mentionsNominal state.nominalFieldBindings none second.raw)
  | _ => _root_.Bool.false

private def hasNominalFieldTwoKeyScalarMapParentPath (schema : List (String × StateKind))
    (state : EntryEffects) (path : TSyntax `nlpath) : _root_.Bool :=
  match path with
  | `(nlpath| $storage:ident [ $key:nlexpr ]) =>
    isTwoKeyScalarMap schema storage &&
      mentionsNominal state.nominalFieldBindings none key.raw
  | _ => _root_.Bool.false

namespace Frontend.Core.Internal

def hasOnlyCheckedNominalFieldPosition (schema : List (String × StateKind))
    (state : EntryEffects) (effect : TSyntax `nleffect) : _root_.Bool := Id.run do
  let fieldBindings := state.nominalFieldBindings
  let typedKey storage keyFields :=
    hasNominalFieldRootRecordMapKey schema state storage keyFields
  let typedRecordSetKey storage keyFields :=
    hasNominalFieldRecordSetKey schema state storage none keyFields
  let typedNestedRecordSetKey storage owner keyFields :=
    hasNominalFieldRecordSetKey schema state storage (some owner) keyFields
  let typedScalarSetPath := hasNominalFieldRootScalarSetPath schema state
  let typedScalarMapPath := hasNominalFieldRootScalarMapPath schema state
  let typedTwoKeyScalarMapPath := hasNominalFieldTwoKeyScalarMapPath schema state
  let typedTwoKeyScalarMapParentPath :=
    hasNominalFieldTwoKeyScalarMapParentPath schema state
  match effect with
  | `(nleffect| write $_:ident := $_:nlexpr) => _root_.Bool.true
  | `(nleffect| when $condition:nlexpr write $_:ident := $value:nlexpr) =>
      !mentionsNominal fieldBindings none condition.raw &&
        mentionsNominal fieldBindings none value.raw
  | `(nleffect| write $_:ident := $payload:nlleaves) =>
      mentionsNominal fieldBindings none payload.raw
  | `(nleffect| write $_:ident [ $key:nlexpr ] := $payload:nlleaves)
  | `(nleffect| insert $_:ident [ $key:nlexpr ] := $payload:nlleaves) =>
      !mentionsNominal fieldBindings none key.raw &&
        mentionsNominal fieldBindings none payload.raw
  | `(nleffect| write $_:ident [ $first:nlexpr ] [ $second:nlexpr ] := $payload:nlleaves)
  | `(nleffect| insert $_:ident [ $first:nlexpr ] [ $second:nlexpr ] := $payload:nlleaves) =>
      !mentionsNominal fieldBindings none first.raw &&
        !mentionsNominal fieldBindings none second.raw &&
        mentionsNominal fieldBindings none payload.raw
  | `(nleffect| write $storage:ident [ $_first:nlexpr ] [ $_second:nlexpr ] := $_value:nlexpr)
  | `(nleffect| insert $storage:ident [ $_first:nlexpr ] [ $_second:nlexpr ] := $_value:nlexpr) =>
      isTwoKeyScalarMap schema storage
  | `(nleffect| insert $storage:ident [ $keyFields:nlleaves ] := $payload:nlleaves) =>
      (typedKey storage keyFields ||
        !mentionsNominal fieldBindings none keyFields.raw) &&
        (mentionsNominal fieldBindings none payload.raw ||
          mentionsNominal fieldBindings none keyFields.raw)
  | `(nleffect| when $condition:nlexpr insert $storage:ident [ $keyFields:nlleaves ] := $payload:nlleaves) =>
      !mentionsNominal fieldBindings none condition.raw &&
        (typedKey storage keyFields ||
          !mentionsNominal fieldBindings none keyFields.raw) &&
        (mentionsNominal fieldBindings none payload.raw ||
          mentionsNominal fieldBindings none keyFields.raw)
  | `(nleffect| insert $storage:ident [ $_key:nlexpr ] := $_value:nlexpr) =>
      isRootScalarMap schema storage
  | `(nleffect| when $condition:nlexpr insert $storage:ident [ $_key:nlexpr ] := $_value:nlexpr) =>
      !mentionsNominal fieldBindings none condition.raw &&
        isRootScalarMap schema storage
  | `(nleffect| insert $storage:ident [ $keyFields:nlleaves ] := $_:nlexpr) =>
      typedKey storage keyFields
  | `(nleffect| when $condition:nlexpr insert $storage:ident [ $keyFields:nlleaves ] := $_:nlexpr) =>
      !mentionsNominal fieldBindings none condition.raw &&
        typedKey storage keyFields
  | `(nleffect| insert $storage:ident [ $owner:nlexpr ] [ $keyFields:nlleaves ])
  | `(nleffect| remove $storage:ident [ $owner:nlexpr ] [ $keyFields:nlleaves ])
  | `(nleffect| member $storage:ident [ $owner:nlexpr ] [ $keyFields:nlleaves ] as $_:ident) =>
      typedNestedRecordSetKey storage owner keyFields
  | `(nleffect| when $condition:nlexpr insert $storage:ident [ $owner:nlexpr ]
      [ $keyFields:nlleaves ])
  | `(nleffect| when $condition:nlexpr remove $storage:ident [ $owner:nlexpr ]
      [ $keyFields:nlleaves ])
  | `(nleffect| when $condition:nlexpr member $storage:ident [ $owner:nlexpr ]
      [ $keyFields:nlleaves ] as $_:ident) =>
      !mentionsNominal fieldBindings none condition.raw &&
        typedNestedRecordSetKey storage owner keyFields
  | `(nleffect| insert $storage:ident [ $keyFields:nlleaves ])
  | `(nleffect| remove $storage:ident [ $keyFields:nlleaves ]) =>
      typedRecordSetKey storage keyFields
  | `(nleffect| when $condition:nlexpr insert $storage:ident [ $keyFields:nlleaves ])
  | `(nleffect| when $condition:nlexpr remove $storage:ident [ $keyFields:nlleaves ]) =>
      !mentionsNominal fieldBindings none condition.raw &&
        typedRecordSetKey storage keyFields
  | `(nleffect| insert $path:nlpath) => typedScalarSetPath path
  | `(nleffect| insert $storage:ident [ $key:nlexpr ] := emptyMap) =>
      isTwoKeyScalarMap schema storage &&
        mentionsNominal fieldBindings none key.raw
  | `(nleffect| remove $path:nlpath) =>
      typedScalarSetPath path || typedScalarMapPath path || typedTwoKeyScalarMapPath path
  | `(nleffect| member $path:nlpath as $_:ident) =>
      typedScalarSetPath path || typedScalarMapPath path || typedTwoKeyScalarMapPath path
  | `(nleffect| read $path:nlpath as $_:ident) =>
      typedScalarMapPath path || typedTwoKeyScalarMapPath path
  | `(nleffect| when $condition:nlexpr insert $path:nlpath) =>
      !mentionsNominal fieldBindings none condition.raw && typedScalarSetPath path
  | `(nleffect| when $condition:nlexpr remove $path:nlpath) =>
      !mentionsNominal fieldBindings none condition.raw &&
        (typedScalarSetPath path || typedScalarMapPath path || typedTwoKeyScalarMapPath path)
  | `(nleffect| when $condition:nlexpr member $path:nlpath as $_:ident) =>
      !mentionsNominal fieldBindings none condition.raw &&
        (typedScalarSetPath path || typedScalarMapPath path || typedTwoKeyScalarMapPath path)
  | `(nleffect| when $condition:nlexpr read $path:nlpath as $_:ident) =>
      !mentionsNominal fieldBindings none condition.raw &&
        (typedScalarMapPath path || typedTwoKeyScalarMapPath path)
  | `(nleffect| insertDefault $path:nlpath) =>
      typedScalarMapPath path || typedTwoKeyScalarMapPath path ||
        typedTwoKeyScalarMapParentPath path
  | `(nleffect| when $condition:nlexpr insertDefault $path:nlpath) =>
      !mentionsNominal fieldBindings none condition.raw &&
        (typedScalarMapPath path || typedTwoKeyScalarMapPath path ||
          typedTwoKeyScalarMapParentPath path)
  | `(nleffect| assert missing($storage:ident [ $key:nlexpr ]), $_:str) =>
      isRootScalarMap schema storage && mentionsNominal fieldBindings none key.raw
  | `(nleffect| read $storage:ident [ $keyFields:nlleaves ] as $_:ident)
  | `(nleffect| member $storage:ident [ $keyFields:nlleaves ] as $_:ident) =>
      typedKey storage keyFields || typedRecordSetKey storage keyFields
  | `(nleffect| when $condition:nlexpr read $storage:ident [ $keyFields:nlleaves ] as $_:ident)
  | `(nleffect| when $condition:nlexpr member $storage:ident [ $keyFields:nlleaves ] as $_:ident) =>
      !mentionsNominal fieldBindings none condition.raw &&
        (typedKey storage keyFields || typedRecordSetKey storage keyFields)
  | `(nleffect| insert $_:ident [ $outerKey:nlexpr ] [ $keyFields:nlleaves ] := $payload:nlleaves) =>
      !mentionsNominal fieldBindings none outerKey.raw &&
        !mentionsNominal fieldBindings none keyFields.raw &&
        mentionsNominal fieldBindings none payload.raw
  | `(nleffect| when $condition:nlexpr insert $_:ident [ $outerKey:nlexpr ]
      [ $keyFields:nlleaves ] := $payload:nlleaves) =>
      !mentionsNominal fieldBindings none condition.raw &&
        !mentionsNominal fieldBindings none outerKey.raw &&
        !mentionsNominal fieldBindings none keyFields.raw &&
        mentionsNominal fieldBindings none payload.raw
  | `(nleffect| insert $path:nlrecordmapkeypath := $payload:nlleaves) =>
      !mentionsNominal fieldBindings none path.raw &&
        mentionsNominal fieldBindings none payload.raw
  | `(nleffect| when $condition:nlexpr insert $path:nlrecordmapkeypath := $payload:nlleaves) =>
      !mentionsNominal fieldBindings none condition.raw &&
        !mentionsNominal fieldBindings none path.raw &&
        mentionsNominal fieldBindings none payload.raw
  | `(nleffect| pushFront $path:nlpath := $payload:nlleaves) =>
      !mentionsNominal fieldBindings none path.raw &&
        mentionsNominal fieldBindings none payload.raw
  | `(nleffect| when $condition:nlexpr pushFront $path:nlpath := $payload:nlleaves) =>
      !mentionsNominal fieldBindings none condition.raw &&
        !mentionsNominal fieldBindings none path.raw &&
        mentionsNominal fieldBindings none payload.raw
  | _ => _root_.Bool.false

end Frontend.Core.Internal

end Noctium
