import Noctium.Frontend.Core.Expression.Shared

namespace Noctium.Frontend.Core.Internal

open Lean Elab Command

def evaluated (value : TSyntax `term) (name := "$evaluated") : CommandElabM (TSyntax `term) :=
  `(Noctium.Effect.require
    (Noctium.Expr.letE $(stringTerm name) $value (Noctium.Expr.bool Bool.true)))

def constructorStatementAction (source : Syntax) (term guard : TSyntax `term) :
    CommandElabM (TSyntax `term) := do
  match term with
  | `(Noctium.Effect.counterAdjust $name (([] : List Noctium.PathKey) : List Noctium.PathKey)
      Bool.false $amount) =>
    `(Noctium.ConstructorAction.counterIncrement
      (Noctium.ConstructorCounterIncrement.mk $name $amount $guard))
  | `(Noctium.Effect.writeMap $name $kt $vt $key $value) =>
    `(Noctium.ConstructorAction.mapInsert
      (Noctium.ConstructorOrderedMapInsert.mk $name (Noctium.PathKey.mk $kt $key) $vt $value $guard))
  | `(Noctium.Effect.merkleTreeInsertHashIndex $name $hash $index) => do
    let `(none) := guard |
      throwErrorAt source "conditional constructor Merkle inserts are unsupported"
    `(Noctium.ConstructorAction.merkleInsert $name $hash (some $index))
  | `(Noctium.Effect.merkleTreeInsertHash $name $hash) => do
    let `(none) := guard |
      throwErrorAt source "conditional constructor Merkle inserts are unsupported"
    `(Noctium.ConstructorAction.merkleInsert $name $hash none)
  | `(Noctium.Effect.listPushFront $_ $_ $_ $_)
  | `(Noctium.Effect.counterAdjust $_ $_ Bool.true $_)
  | `(Noctium.Effect.counterRead $_ $_ $_)
  | `(Noctium.Effect.counterReset $_ $_)
  | `(Noctium.Effect.require $_)
  | `(Noctium.Effect.readCell $_ $_ $_)
  | `(Noctium.Effect.readMap $_ $_ $_ $_ $_)
  | `(Noctium.Effect.readMember $_ $_ $_ $_ $_)
  | `(Noctium.Effect.memberPath $_ $_ $_)
  | `(Noctium.Effect.removePath $_ $_)
  | `(Noctium.Effect.setInsert $_ $_)
  | `(Noctium.Effect.emptyMapPath $_ $_) =>
    `(Noctium.ConstructorAction.step $term $guard)
  | _ => throwErrorAt source "unsupported constructor operation"

end Noctium.Frontend.Core.Internal
