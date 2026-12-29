import contracts.NativeSet

open scoped Noctium

open Noctium

#guard
  let tag : Value := .bytes 32 (List.replicate 32 7)
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  match NativeSet.entrypoints.find? (·.name == "update") with
  | some ep =>
    match ep.run ctx [
        ("bucket", .native 1), ("tag", tag), ("adding", .bool Bool.true),
        ("removing", .bool Bool.false), ("clearing", .bool Bool.false)]
        {trees := [("registered", .map []), ("groups", .map [])]} with
    | .ok (outputs, state) =>
      outputs.lookup "containsTag" == some (.bool Bool.true) &&
      outputs.lookup "groupContainsTag" == some (.bool Bool.true) &&
      outputs.lookup "totalTags" == some (.uint (2 ^ 64 - 1) 1) &&
      outputs.lookup "groupTags" == some (.uint (2 ^ 64 - 1) 1) &&
      outputs.lookup "isEmpty" == some (.bool Bool.false) &&
      state.trees.lookup "registered" == some (.map [(tag, .null)]) &&
      state.trees.lookup "groups" == some (.map [(.native 1, .map [(tag, .null)])])
    | .error _ => Bool.false
  | none => Bool.false

#guard
  let tag : Value := .bytes 32 (List.replicate 32 7)
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let initial : LedgerState := {trees := [("registered", .map []), ("groups", .map [])]}
  match NativeSet.entrypoints.find? (·.name == "update") with
  | some ep =>
    match ep.run ctx [
        ("bucket", .native 1), ("tag", tag), ("adding", .bool Bool.true),
        ("removing", .bool Bool.false), ("clearing", .bool Bool.false)] initial with
    | .ok (_, inserted) =>
      match ep.run ctx [
          ("bucket", .native 1), ("tag", tag), ("adding", .bool Bool.false),
          ("removing", .bool Bool.true), ("clearing", .bool Bool.false)] inserted with
      | .ok (outputs, removed) =>
        outputs.lookup "containsTag" == some (.bool Bool.false) &&
        outputs.lookup "groupContainsTag" == some (.bool Bool.false) &&
        outputs.lookup "totalTags" == some (.uint (2 ^ 64 - 1) 0) &&
        outputs.lookup "groupTags" == some (.uint (2 ^ 64 - 1) 0) &&
        outputs.lookup "isEmpty" == some (.bool Bool.true) &&
        removed.trees.lookup "registered" == some (.map [])
      | .error _ => Bool.false
    | .error _ => Bool.false
  | none => Bool.false

#guard
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let initial : LedgerState := {trees := [("registered", .map []), ("groups", .map [])]}
  match NativeSet.entrypoints.find? (·.name == "inspect") with
  | some ep =>
    match ep.run ctx [("bucket", .native 1), ("enabled", .bool Bool.false)] initial with
    | .ok (outputs, after) =>
      outputs.lookup "registeredEmpty" == some (.bool Bool.true) &&
      outputs.lookup "groupsEmpty" == some (.bool Bool.true) &&
      outputs.lookup "selectedEmpty" == some (.bool Bool.false) && after == initial
    | .error _ => Bool.false
  | none => Bool.false

#guard
  let subject : Entrypoint := {
    name := "privateTag"
    circuit := {name := "privateTag", inputs := [{name := "tag", ty := .bytes 32, visibility := .private}]}
    effects := [.setInsert "registered" [.mk (.bytes 32) (.ref "tag")]]
  }
  match Disclosure.entrypoint subject with
  | .error diagnostic => diagnostic.message.contains "undisclosed private parameter 'tag'"
  | .ok _ => Bool.false

#guard
  let subject : Entrypoint := {
    name := "privateGroup"
    circuit := {name := "privateGroup", inputs := [{name := "bucket", ty := .native, visibility := .private}]}
    effects := [.mapIsEmpty "groups" "empty" [.mk .native (.ref "bucket")]]
  }
  match Disclosure.entrypoint subject with
  | .error diagnostic => diagnostic.message.contains "undisclosed private parameter 'bucket'"
  | .ok _ => Bool.false

#guard match (LedgerValueType.set (.bytes 31)).validate Capabilities.source with
  | .ok _ => Bool.true
  | .error _ => Bool.false
