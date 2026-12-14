import Noctium.Semantics
import Noctium.Disclosure
import tests.PagedOpaqueBridge

open Noctium

private def raw : List Nat := (List.range 29).map (· + 1) ++ [0, 0]
private def littleEndian (bytes : List Nat) : Nat :=
  bytes.zipIdx.foldl (fun n (byte, index) => n + byte * 256 ^ index) 0
private def perm (a b c : Nat) : Array Nat := #[
  (a + 3 * b + 5 * c + 11) % Field.modulus,
  (7 * a + 11 * b + 13 * c + 17) % Field.modulus,
  (19 * a + 23 * b + 29 * c + 31) % Field.modulus]
private def root : Nat :=
  let first := perm 32 1 3
  (perm (first[0]! + littleEndian raw) first[1]! first[2]!)[0]!

private def ctx : EvalContext := {
  modulus := Field.modulus
  enablePoseidonPermutationV1 := Bool.true
  poseidon2 := fun _ _ _ => .error "unused"
  poseidonPermutationV1 := fun a b c => .ok (perm a b c)
  opaqueBytesCompress := fun encoded =>
    if encoded == raw ++ [1] then .ok root else .error "wrong suffix transcript"
  caller := some (.user (List.replicate 32 7))
}

private def initial : LedgerState := {
  cells := [("payload", .opaqueBytes [9, 0]),
    ("published", .bool Bool.false),
    ("uploadOwner", .bytes 32 (List.replicate 32 0)),
    ("uploadSession", .native 0), ("nextIndex", .native 0)]
  maps := [("pages", [])]
}

private def findEntry (name : String) : Entrypoint :=
  (PagedOpaqueBridge.entrypoints.find? (·.name == name)).getD
    {name := "missing", circuit := {name := "missing"}}

private def afterSuffix : Except String LedgerState := do
  let (_, state) ← (findEntry "suffix").run ctx [("session", .native 7)] initial
  pure state

private def afterRaw : Except String LedgerState := do
  let state ← afterSuffix
  let (_, state) ← (findEntry "raw").run ctx [
    ("session", .native 7), ("rawPage", .bytes 31 raw)] state
  pure state

private def afterFinalize : Except String LedgerState := do
  let state ← afterRaw
  let (_, state) ← (findEntry "finalize").run ctx [
    ("session", .native 7), ("rawPage", .bytes 31 raw),
    ("rootField", .native root)] state
  pure state

#guard raw.length == 31
#guard PagedOpaqueBridge.validate Capabilities.sourceContinuation330 |>.isOk
#guard (PagedOpaqueBridge.validate Capabilities.source).toOption.isNone
#guard (PagedOpaqueBridge.validate Capabilities.crypto).toOption.isNone
#guard (afterRaw.toOption.map (fun state => state.cells.lookup "payload")) ==
  some (some (.opaqueBytes [9, 0]))
#guard (afterFinalize.toOption.map (fun state =>
  state.cells.lookup "payload" == some (.opaqueBytes raw) &&
  state.pagedPublished.contains "payload")) == some Bool.true
private def viewResult : Except String _root_.Bool := do
  let state ← afterFinalize
  let (env, _) ← (findEntry "view").run ctx [] state
  pure (env.lookup "observedBytes" == some (.opaqueBytes raw))
#guard viewResult.toOption == some Bool.true
#guard (do
  let state ← afterFinalize
  (findEntry "finalize").run ctx [
    ("session", .native 7), ("rawPage", .bytes 31 raw),
    ("rootField", .native root)] state).toOption.isNone
#guard (do
  let state ← afterRaw
  (findEntry "finalize").run ctx [
    ("session", .native 7), ("rawPage", .bytes 31 raw),
    ("rootField", .native (root + 1))] state).toOption.isNone
#guard (do
  let state ← afterRaw
  let state := {state with maps := [("pages", [
    (.native 0, .bytes 31 ([1] ++ List.replicate 30 0)),
    (.native 1, .bytes 31 (raw.dropLast))])]}
  (findEntry "finalize").run ctx [
    ("session", .native 7), ("rawPage", .bytes 31 raw),
    ("rootField", .native root)] state).toOption.isNone
#guard (do
  let state ← afterRaw
  let badCtx := {ctx with opaqueBytesCompress := fun _ => .ok Field.modulus}
  (findEntry "finalize").run badCtx [
    ("session", .native 7), ("rawPage", .bytes 31 raw),
    ("rootField", .native root)] state).toOption.isNone
#guard (do
  let state ← afterRaw
  (findEntry "view").run ctx [] state).toOption.isNone
private def postPublishPageWrite : Entrypoint := {
  name := "mutatePages"
  circuit := {name := "mutatePages"}
  pagedBindings := [{root := "payload", pages := "pages", marker := "published"}]
  effects := [.writeMap "pages" .native (.bytes 31) (.native 1)
    (.bytesLiteral 31 (List.replicate 31 0))]
}
#guard (do
  let state ← afterFinalize
  postPublishPageWrite.run ctx [] state).toOption.isNone

private def privatePublish : Entrypoint := {
  name := "privatePublish"
  circuit := {name := "privatePublish", inputs := [
    {name := "rawPage", ty := .bytes 31, visibility := .«private»},
    {name := "rootField", ty := .native, visibility := .«private»}]}
  effects := [.publishPagedOpaque "payload" "pages" (.ref "rawPage") (.ref "rootField")]
  pagedBindings := [{root := "payload", pages := "pages", marker := "published"}]
}
#guard (Disclosure.entrypoint privatePublish).toOption.isNone

private def forbiddenMutation (effect : Effect) (guarded : _root_.Bool := Bool.false) : Entrypoint := {
  name := "forbiddenMutation"
  circuit := {name := "forbiddenMutation"}
  effects := [effect]
  effectGuards := if guarded then [some (.bool Bool.true)] else []
  pagedBindings := [{root := "payload", pages := "pages", marker := "published"}]
}
#guard ((forbiddenMutation (.emptyMapPath "pages" [])).validate
  Capabilities.sourceContinuation330 PagedOpaqueBridge.state).toOption.isNone
#guard ((forbiddenMutation (.removePath "pages" [.mk .native (.native 0)]) Bool.true).validate
  Capabilities.sourceContinuation330 PagedOpaqueBridge.state).toOption.isNone
private def inactivePageWrite : Entrypoint := {
  name := "inactivePageWrite"
  circuit := {name := "inactivePageWrite"}
  effects := [.writeMap "pages" .native (.bytes 31) (.native 1)
    (.bytesLiteral 31 (List.replicate 31 0))]
  effectGuards := [some (.bool Bool.false)]
  pagedBindings := [{root := "payload", pages := "pages", marker := "published"}]
}
#guard (inactivePageWrite.validate Capabilities.sourceContinuation330
  PagedOpaqueBridge.state).toOption.isNone
private def multipleBindings : Entrypoint :=
  { (findEntry "view") with pagedBindings := [
    {root := "payload", pages := "pages", marker := "published"},
    {root := "otherRoot", pages := "otherPages", marker := "otherMarker"}] }
#guard match multipleBindings.validate Capabilities.sourceContinuation330
    PagedOpaqueBridge.state with
  | .error diagnostic => diagnostic.message == "multiple paged OpaqueBytes bindings unsupported"
  | .ok _ => Bool.false
#guard (do
  let state ← afterFinalize
  inactivePageWrite.run ctx [] state).toOption.isNone
private def sealedMarkerState : List StateDecl :=
  PagedOpaqueBridge.state.map fun declaration =>
    if declaration.name == "published" then
      StateDecl.mk declaration.name declaration.kind Bool.true declaration.span declaration.cellAlignment?
    else declaration
#guard ((findEntry "finalize").validate Capabilities.sourceContinuation330
  sealedMarkerState).toOption.isNone
#guard (do
  let state ← afterRaw
  (forbiddenMutation (.emptyMapPath "pages" [])).run ctx [] state).toOption.isNone
#guard (do
  let state ← afterRaw
  (forbiddenMutation (.removePath "pages" [.mk .native (.native 0)]) Bool.true).run ctx [] state).toOption.isNone
