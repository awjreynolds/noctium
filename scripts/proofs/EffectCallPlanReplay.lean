import proofs.EffectCallPlan
import examples.Owned.Contract
import proofs.BooleanCalls
import proofs.EffectCalls

/-! Replay the plan theorems on the files that an ordinary build wrote. Each emitted plan must fit
its circuit, and each plan that a single change produces must be refused. -/
namespace Noctium.EffectCallPlanReplay

open Lean Verification NativeRelation NativeRelationJson EffectCall EffectCalls BooleanCalls

/-- The general claim, with its parts spelled out. Weakening it stops this file. -/
theorem pinned {contract : Lean.Name} {ctor : Option Constructor} {decls : List StateDecl}
    {call : Entrypoint} {circuit impact : ArtifactBytes.Bytes} {ctx : EvalContext} {hash : Hash}
    {state : LedgerState} {xs : List Node} {out : Outcome}
    (checked : check decls call circuit = _root_.Bool.true)
    (planned : checkPlan contract ctor decls call circuit impact = _root_.Bool.true)
    (encoded : encodeState decls state = some xs)
    (native : Accepted circuit ctx hash xs state.events out) :
    ∃ steps w plan env final, circuitRows circuit = .ok steps ∧
      OpenZeppelinPort.ConfidentialTokenNative.Satisfies ctx hash steps w out.streams ∧
      hostPlan call impact = .ok plan ∧ CalledWith decls call ctx state env out ∧
      (∃ made next log, call.circuit.run ctx env = .ok made ∧
        observe ctx (conditional call) (made ++ env) (entering state) = .ok (final, next, log)) ∧
      readTape ctx (view call plan final) plan.reads = some out.streams.publicValues ∧
      (∀ made ∈ plan.outputs, ∃ v, made.value.2.eval ctx (view call plan final) = .ok v ∧
        (Expr.ref (ty := made.value.1) made.name).eval ctx (view call plan final) = .ok v) ∧
      program ctx (view call plan final) plan.items = some (published w steps) ∧
      returnTape ctx (view call plan final) plan.returns = some out.returned ∧
      (∀ test ∈ plan.tests, test.eval ctx (view call plan final) = .ok _root_.Bool.true) ∧
      (∀ test ∈ plan.constraints, test.eval ctx (view call plan final) = .ok _root_.Bool.true) ∧
      execute (published w steps) (holding [] xs state.events) =
        some ⟨[(_root_.Bool.true, .array out.state)], out.events, 0⟩ ∧
      testsSource call plan = _root_.Bool.true ∧
      describesSource contract ctor decls call plan = _root_.Bool.true :=
  let ⟨env, _, steps, w, plan, final, decoded, sat, planRead, called, seen, follows, ran, asks,
    describes⟩ := accepted_builds checked planned encoded native
  ⟨steps, w, plan, env, final, decoded, sat, planRead, called, seen, follows.reads,
    follows.outputs, follows.program, follows.returns, follows.tests, follows.constraints, ran,
    asks, describes⟩

/-- The claim for a caller who fixes the arguments and runs the source. That the next state encodes
and that the circuit accepts are results. Weakening it stops this file. -/
theorem pinned_run {contract : Lean.Name} {ctor : Option Constructor} {decls : List StateDecl}
    {call : Entrypoint} {circuit impact : ArtifactBytes.Bytes} {ctx : EvalContext}
    {state next : LedgerState} {xs : List Node} {env outputs : EvalEnv}
    (checked : check decls call circuit = _root_.Bool.true)
    (planned : checkPlan contract ctor decls call circuit impact = _root_.Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs)
    (order : env.map Prod.fst = call.circuit.inputs.map (·.name))
    (ran : call.run ctx env state = .ok (outputs, next)) :
    ∃ out, encodeState decls next = some out.state ∧ Passes call env out.streams ∧
      CalledWith decls call ctx state env out ∧ Accepted circuit ctx hash xs state.events out ∧
      BuildsWith contract ctor decls call circuit impact ctx hash state xs env out :=
  let ⟨out, after, passes, native, builds⟩ :=
    run_builds checked planned modulus law hash encoded order ran
  let ⟨_, _, _, _, _, _, _, called, _⟩ := id builds
  ⟨out, after, passes, called, native, builds⟩

/-- A circuit accepts fixed canonical arguments exactly when the source runs. -/
theorem pinned_runs {decls : List StateDecl} {call : Entrypoint} {circuit : ArtifactBytes.Bytes}
    {ctx : EvalContext} {state : LedgerState} {xs : List Node} {env : EvalEnv}
    (checked : check decls call circuit = _root_.Bool.true) (modulus : ctx.modulus = Field.modulus)
    (law : OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs)
    (offered : offers call.circuit.inputs env = _root_.Bool.true) :
    (∃ outputs next, call.run ctx env state = .ok (outputs, next)) ↔
      ∃ out, Passes call env out.streams ∧ Accepted circuit ctx hash xs state.events out :=
  runs_iff checked modulus law hash encoded offered

run_cmd do
  for root in [``pinned, ``pinned_run, ``pinned_runs, ``fits_sound, ``accepted_builds,
      ``called_builds, ``run_builds] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

private partial def leaves (names : List String) (json : Json) : List Json :=
  match json with
  | .arr values => (List.range values.size).flatMap fun i =>
      (leaves names values[i]!).map fun other => .arr (values.set! i other)
  | .obj fields => fields.toList.flatMap fun (key, value) =>
      let put (other : Json) := Json.obj (fields.insert key other)
      match key, value with
      | "tag", .str name =>
        if fields.contains "left" then (["eq", "ult", "add", "mul", "sub", "boolAnd", "boolOr",
          "boolXor"].filter (· != name)).map (put ∘ .str) else [put (.str "constant"),
          put (.str "disclose")].filter (· != json)
      | "op", .str name => (["dup", "member", "new", "push", "popeq", "mapRemove", "mapSize",
          "mapIsEmpty", "listLength", "listPopFront", "listReset", "addImmediate",
          "subImmediate"].filter (· != name)).map (put ∘ .str)
      | "type", .str name => (["Native", "Bool", "Bytes<32>", "UIntRange<7>",
          "UIntRange<256>"].filter (· != name)).map (put ∘ .str)
      | "maximum", .str text => match text.toNat? with
        | some n => [put (.str (toString (n + 1)))]
        | none => []
      | "name", .str name =>
        if (json.getObjValAs? String "tag").toOption == some "reference" then
          (names.filter (· != name)).map (put ∘ .str) else []
      | "alignment", .str name =>
        (["field", "bit", "bytes32", "u64", "bytes:1", "bytes:4"].filter (· != name)).map
          (put ∘ .str)
      | "destination", .str name => (names.filter (· != name)).map (put ∘ .str)
      | _, .num _ => match value.getNat? with
        | .ok n => [put (toJson (n + 1))]
        | .error _ => []
      | _, .bool b => [put (.bool !b)]
      | "value", .str text => match text.toNat? with
        | some n => [put (.str (toString (n + 1)))]
        | none => []
      | _, _ => (leaves names value).map put
  | _ => []

private partial def anywhere (path : String) : Json → List (String × Json)
  | .null => [(path, .bool _root_.Bool.false)]
  | .bool b => [(path, .bool !b)]
  | .num n => [(path, .num ⟨n.mantissa + 1, n.exponent⟩)]
  | .str text => [(path, .str (text ++ "x")), (path, .str "")].filter (·.2 != .str text)
  | .arr values => (path ++ "+", .arr (values.push (.str "x"))) ::
      (List.range values.size).flatMap fun i =>
        let here := s!"{path}[{i}]"
        [(s!"{here} missing", .arr (values.eraseIdx! i)),
          (s!"{here} repeated", .arr (values.insertIdx! i values[i]!))] ++
        (if i + 1 < values.size && values[i + 1]! != values[i]! then
          [(s!"{here} exchanged", .arr ((values.set! i values[i + 1]!).set! (i + 1) values[i]!))]
          else []) ++
        (anywhere here values[i]!).map fun (place, other) => (place, .arr (values.set! i other))
  | .obj fields => (path ++ "+", .obj (fields.insert "$added" .null)) ::
      fields.toList.flatMap fun (key, value) =>
        (s!"{path}.{key} missing", .obj (fields.erase key)) ::
        (anywhere s!"{path}.{key}" value).map fun (place, other) =>
          (place, .obj (fields.insert key other))

private def opName (row : Json) : String :=
  match row.getObjVal? "operation" with
  | .ok inner => (inner.getObjValAs? String "op").toOption.getD ""
  | .error _ => (row.getObjValAs? String "op").toOption.getD ""

private inductive Fault where
  | order | missing | repeated | condition | operand | taken | tested | returned | described
  deriving BEq, Repr

private def faults (plan : Json) : Except String (List (Fault × String × Json)) := do
  let rows ← arrayField plan "operations"
  let reads ← arrayField plan "reads"
  let names ← reads.toList.mapM fun row => row.getObjValAs? String "name"
  let conditions := (rows.toList.filterMap fun row => (row.getObjVal? "guard").toOption).eraseDups
  let mut found := []
  let withRows (changed : Array Json) := plan.setObjVal! "operations" (.arr changed)
  for i in List.range rows.size do
    let row := rows[i]!
    let name := s!"{opName row} {i}"
    found := (.missing, name, withRows (rows.eraseIdx! i)) :: found
    found := (.repeated, name, withRows (rows.insertIdx! i row)) :: found
    if i + 1 < rows.size && rows[i + 1]! != row then
      let swapped := (rows.set! i rows[i + 1]!).set! (i + 1) row
      found := (.order, name, withRows swapped) :: found
    match row.getObjVal? "guard", row.getObjVal? "operation" with
    | .ok guard, .ok inner =>
      found := (.condition, name, withRows (rows.set! i inner)) :: found
      for other in leaves names guard ++ conditions.filter (· != guard) do
        found := (.condition, name, withRows (rows.set! i (row.setObjVal! "guard" other))) :: found
      for other in leaves names inner do
        found := (.operand, name, withRows (rows.set! i (row.setObjVal! "operation" other))) ::
          found
    | _, _ =>
      for guard in conditions do
        let guarded := Json.mkObj [("op", "guarded"), ("guard", guard), ("operation", row)]
        found := (.condition, name, withRows (rows.set! i guarded)) :: found
      for other in leaves names row do
        found := (.operand, name, withRows (rows.set! i other)) :: found
  for (key, fault) in [("reads", Fault.taken), ("guards", .tested), ("returns", .returned)] do
    if let .ok rows := arrayField plan key then
      for i in List.range rows.size do
        let row := rows[i]!
        let mut copies := (leaves names row).map fun other => rows.set! i other
        copies := rows.eraseIdx! i :: rows.insertIdx! i row :: copies
        if fault == .taken then
          let changed := match row with
            | .obj fields => if fields.contains "guard" then [Json.obj (fields.erase "guard")]
              else conditions.map (row.setObjVal! "guard" ·)
            | _ => []
          copies := copies ++ changed.map (rows.set! i ·)
        if i + 1 < rows.size then
          copies := (rows.set! i rows[i + 1]!).set! (i + 1) row :: copies
        for copy in copies do
          found := (fault, s!"{key} {i}", plan.setObjVal! key (.arr copy)) :: found
  let .obj fields := plan | throw "a plan is an object"
  found := (.described, "top level", .obj (fields.insert "$added" .null)) :: found
  for (key, value) in fields.toList do
    found := (.described, s!"{key} missing", .obj (fields.erase key)) :: found
    unless key == "operations" || key == "guards" || key == "reads" do
      for (place, other) in anywhere key value do
        found := (.described, place, .obj (fields.insert key other)) :: found
  for (key, field) in [("reads", "name"), ("reads", "projections"), ("reads", "type")] do
    let rows ← arrayField plan key
    for i in List.range rows.size do
      if let .obj row := rows[i]! then
        if let some value := row.get? field then
          for (place, other) in (s!"{key}[{i}].{field} missing", .obj (row.erase field)) ::
              (anywhere s!"{key}[{i}].{field}" value).map fun (place, other) =>
                (place, Json.obj (row.insert field other)) do
            found := (.taken, place, .obj (fields.insert key (.arr (rows.set! i other)))) :: found
  let tests ← arrayField plan "guards"
  for i in List.range tests.size do
    for value in [_root_.Bool.true, _root_.Bool.false] do
      let test := Json.mkObj [("tag", "bool"), ("value", .bool value)]
      let copy := fields.insert "guards" (.arr (tests.set! i test))
      found := (.tested, s!"guards[{i}] := {value}", .obj copy) :: found
  let added := tests.push (Json.mkObj [("tag", "bool"), ("value", .bool _root_.Bool.true)])
  found := (.tested, "guards added := true", .obj (fields.insert "guards" (.arr added))) :: found
  return found.reverse.filter (·.2.2 != plan)

private def topKey (fault : Fault) (place : String) : String :=
  match fault with
  | .taken => "reads"
  | .tested => "guards"
  | .returned => "returns"
  | .described => if place == "top level" then "$added"
    else String.ofList (place.toList.takeWhile (·.isAlpha))
  | _ => "operations"

private def fieldNames : Json → List String
  | .obj fields => fields.toList.map (·.1)
  | _ => []

private def differing (plan copy : Json) : List String :=
  (fieldNames plan ++ fieldNames copy).eraseDups.filter fun key =>
    (plan.getObjVal? key).toOption != (copy.getObjVal? key).toOption

private def byteSample (plan : Json) (changed : List (Fault × String × Json)) :
    Except String (List (String × Json)) := do
  let sorted := changed.map fun (fault, place, copy) => (topKey fault place, place, copy)
  let wanted := ("$added", _root_.Bool.true) ::
    (fieldNames plan).flatMap fun key => [(key, _root_.Bool.true), (key, _root_.Bool.false)]
  let sample ← wanted.mapM fun (key, present) => do
    let some (_, place, copy) := sorted.find? fun (field, _, copy) =>
        field == key && (copy.getObjVal? key).toOption.isSome == present
      | throw s!"no copy {if present then "changes" else "misses"} {key}"
    unless differing plan copy == [key] do throw s!"{place} does not change {key} alone"
    return (place, copy)
  return sample ++ (sorted.filter fun (key, place, _) =>
    key == "guards" && place.endsWith ":= true").map (·.2)

private partial def withUnknownMember : Json → List Json
  | .arr values => (List.range values.size).flatMap fun i =>
      (withUnknownMember values[i]!).map fun other => .arr (values.set! i other)
  | .obj fields => .obj (fields.insert "$added" .null) :: fields.toList.flatMap fun (key, value) =>
      (withUnknownMember value).map fun other => .obj (fields.insert key other)
  | _ => []

private partial def withRepeatedKey : Json → List String
  | .arr values => (List.range values.size).flatMap fun i =>
      (withRepeatedKey values[i]!).map fun text =>
        "[" ++ ",".intercalate ((values.map (·.compress)).set! i text).toList ++ "]"
  | .obj fields =>
      let rows := fields.toArray.map fun (key, value) => (key, value.compress)
      let spelledRow (row : String × String) := (Json.str row.1).compress ++ ":" ++ row.2
      let text (rows : List (String × String)) := "{" ++ ",".intercalate (rows.map spelledRow) ++ "}"
      (rows.toList.head?.map fun row => text (row :: rows.toList)).toList ++
        fields.toList.zipIdx.flatMap fun ((key, value), i) =>
          (withRepeatedKey value).map fun other => text (rows.set! i (key, other)).toList
  | _ => []

private def repeatedKeyRefused (operation : Operation) (text : String) : _root_.Bool :=
  match hostPlan operation.source (text ++ "\n").toUTF8.data.toList with
  | .error message => message == "duplicate JSON object key"
  | .ok _ => _root_.Bool.false

private def ambiguous (file : String) (operation : Operation) (plan : Json)
    (holds : List Json → Json → _root_.Bool) (written : List Json) : IO String := do
  let unknown := withUnknownMember plan
  unless !unknown.isEmpty && unknown.all (!holds written ·) do
    throw (IO.userError s!"{file}: accepted an unknown member")
  let rows ← IO.ofExcept (plan.getObjVal? "operations")
  let operations := (withUnknownMember rows).map (plan.setObjVal! "operations" ·)
  unless !operations.isEmpty && operations.all fun copy => !holds [copy] copy do
    throw (IO.userError s!"{file}: the reader accepted an unknown member in an operation")
  let repeats := withRepeatedKey plan
  unless repeats.length == unknown.length do
    throw (IO.userError s!"{file}: {repeats.length} objects of {unknown.length} repeat a key")
  for text in repeats do
    unless (Json.parse text).toOption == some plan do
      throw (IO.userError s!"{file}: a repeated key changed a value")
    unless repeatedKeyRefused operation text do
      throw (IO.userError s!"{file}: no refusal of a repeated key")
  return s!"{unknown.length} objects refused with an unknown member and with a repeated key"

private def unemitted (plan : Json) (call : Entrypoint) : Except String Json := do
  let circuit := (← plan.getObjVal? "circuit").setObjVal! "file"
    (.str (call.circuit.name ++ ".zkir"))
  let copy := plan.setObjVal! "circuit" circuit
  unless differing plan copy == ["circuit"] do throw "the plan already names a circuit file"
  return copy

private def malformed (ctor : Option Constructor) : Constructor :=
  {ctor.getD {} with
    «witness» := some {name := "bad", type := .native, circuit := "bad", control := "{}"}}

private def foreign (file : String) (contract : Contract) (operation : Operation) (plan : Json)
    (reads : Json → _root_.Bool)
    (holds : Option Constructor → ArtifactBytes.Bytes → _root_.Bool) : IO Unit := do
  let bytes (copy : Json) := (copy.compress ++ "\n").toUTF8.data.toList
  let named ← IO.ofExcept (unemitted plan operation.source)
  unless reads named do throw (IO.userError s!"{file}: the named circuit file changes the call")
  let broken := malformed contract.constructor
  let .error reason := Compiler.constructorJsonChecked broken
    | throw (IO.userError s!"{file}: the compiler writes the malformed constructor")
  unless reason == "constructor witness requires a native control plan" do
    throw (IO.userError s!"{file}: another refusal of the constructor, {reason}")
  let copy := plan.setObjVal! "constructor" (Compiler.constructorJson broken)
  unless reads copy do throw (IO.userError s!"{file}: the constructor changes the call")
  let accepted := (if holds contract.constructor (bytes named) then
      ["a circuit file that was not emitted"] else []) ++
    if holds (some broken) (bytes copy) then ["a malformed constructor"] else []
  unless accepted.isEmpty do throw (IO.userError s!"{file}: accepted {accepted}")

private def replay (directory : System.FilePath) (file : String) (contract : Contract)
    (operation : Operation) (needs : List String) (same total : Nat) : IO String := do
  let circuit := (← IO.FS.readBinFile (directory / (file ++ ".zkir"))).data.toList
  let impact := (← IO.FS.readBinFile (directory / (file ++ ".impact.json"))).data.toList
  unless check contract.state operation.source circuit do
    throw (IO.userError s!"{file}: the circuit failed its check")
  let name := (file.splitOn ".").dropLast.foldl Lean.Name.str .anonymous
  let steps ← IO.ofExcept (circuitRows circuit)
  let some parts := compileParts steps operation.state operation.source
    | throw (IO.userError s!"{file}: the circuit does not fit the call")
  let written := writtenPlans name contract.constructor contract.state operation.source
  let holds := checkParsed steps operation.source parts.final
  let plan ← IO.ofExcept (hostPlan operation.source impact)
  unless checkPlan name contract.constructor contract.state operation.source circuit impact do
    throw (IO.userError s!"{file}: the emitted plan does not fit")
  unless opened operation.source plan == needs do
    throw (IO.userError s!"{file}: the plan opens {opened operation.source plan}")
  let plan ← IO.ofExcept (ArtifactBytes.parseWithLimit (1024 * 1024) impact)
  unless holds written plan do throw (IO.userError s!"{file}: the parsed plan does not fit")
  let changed ← IO.ofExcept (faults plan)
  let mut wrong := []
  let mut alike := 0
  for (fault, name, copy) in changed do
    if holds written copy then wrong := name :: wrong
    if fault != .described && holds [copy] copy then alike := alike + 1
  unless wrong.isEmpty do
    throw (IO.userError
      s!"{file}: accepted {wrong.length} changes, such as {wrong.reverse.take 12}")
  let sample ← IO.ofExcept (byteSample plan changed)
  for (place, copy) in sample do
    let bytes := (copy.compress ++ "\n").toUTF8.data.toList
    if checkPlan name contract.constructor contract.state operation.source circuit bytes then
      throw (IO.userError s!"{file}: the check accepted the bytes of {place}")
  unless (alike, changed.length) == (same, total) do
    throw (IO.userError s!"{file}: {alike} of {changed.length} changes keep the meaning, \
      expected {same} of {total}")
  foreign file contract operation plan (fun copy => holds [copy] copy) fun ctor =>
    checkPlan name ctor contract.state operation.source circuit
  let doubtful ← ambiguous file operation plan holds written
  let count (fault : Fault) := (changed.filter (·.1 == fault)).length
  return s!"{file}: fits, opens {needs}; refused {count .order} orders, \
    {count .missing} missing, {count .repeated} repeated, {count .condition} conditions, \
    {count .operand} operands, {count .taken} reads, {count .tested} tests, \
    {count .returned} returns, {count .described} descriptions; \
    {alike} mean the same for an accepted call, {sample.length} checked from bytes; {doubtful}; \
    refused a circuit file that was not emitted and a malformed constructor"

#eval show IO Unit from do
  let some directory ← IO.getEnv "EFFECT_CALL_ARTIFACTS"
    | throw (IO.userError "EFFECT_CALL_ARTIFACTS must name the artifact directory")
  let tasks ← [
      ("EffectCallCases.transferOwner", EffectCallCases, transferOwner, ["next"], 0, 502),
      ("EffectCallCases.copyShare", EffectCallCases, copyShare, [], 12, 1128),
      ("EffectCallCases.raiseLimit", EffectCallCases, raiseLimit, [], 0, 773),
      ("EffectCallCases.moveLimit", EffectCallCases, moveLimit, [], 4, 654),
      ("EffectCallLedger.spend", EffectCallLedger, spend, ["amount"], 0, 656),
      ("EffectCallLedger.vote", EffectCallLedger, vote, ["weight"], 8, 813),
      ("EffectCallLedger.enroll", EffectCallLedger, enroll, [], 1, 980),
      ("EffectCallLists.take", EffectCallLists, takeStep, [], 0, 459),
      ("EffectCallLists.clear", EffectCallLists, clearSteps, [], 0, 375),
      ("Issue43MapMembership.initOnce", Issue43MapMembership, initOnce, [], 0, 641),
      ("NativeSet.update", NativeSet, updateSets, [], 8, 2756),
      ("NativeSet.inspect", NativeSet, inspectSets, ["bucket"], 1, 470),
      ("NestedMapSize.put", NestedMapSize, putFlag, [], 0, 459),
      ("NestedMapSize.dropKey", NestedMapSize, dropFlag, [], 0, 300),
      ("NestedMapSize.count", NestedMapSize, countFlags, [], 1, 391),
      ("EventAssertionRollback.pauseThenAssert", EventAssertionRollback,
        pauseThenAssert, [], 3, 306),
      ("StandardEvents.Token.logSpend", StandardEvents.Token, logSpend, ["nullifier"], 0, 257),
      ("NativeHelperBranches.update", NativeHelperBranches, update, ["enabled"], 2, 561),
      ("HelperLowering.Vault.transfer", HelperLowering.Vault, transfer, [], 21, 1338),
      ("HelperLowering.Vault.settle", HelperLowering.Vault, settle, [], 310, 9356),
      ("Mine.transfer", Mine, named Mine.state Mine.entrypoints "transfer", ["secret"], 6, 1488),
      ("Mine.mint", Mine, named Mine.state Mine.entrypoints "mint", ["secret"], 17, 1677)].mapM
    fun (file, contract, operation, needs, same, total) =>
      IO.asTask (replay directory file contract operation needs same total)
  let results := tasks.map (·.get)
  for result in results do
    match result with
    | .ok line => IO.println line
    | .error error => IO.println s!"{error}"
  for result in results do discard (IO.ofExcept result)
  for (file, operation) in [("EffectCallRecords.file", fileReceipt),
      ("EffectCallRecords.reprice", reprice), ("EffectCallRecords.withdraw", withdraw),
      ("EffectCallRecords.store", storeReceipt), ("EffectCallLists.append", appendStep),
      ("EffectCallReads.review", reviewReceipts), ("EffectCallReads.search", searchArchive),
      ("EffectCallReads.peek", peekSteps), ("EffectCallReads.audit", auditReserve)] do
    let impact := (← IO.FS.readBinFile (directory / (file ++ ".impact.json"))).data.toList
    match hostPlan operation.source impact with
    | .error message => unless ["unsupported operation", "unsupported type"].contains message do
        throw (IO.userError s!"{file}: another refusal, {message}")
    | .ok _ => throw (IO.userError s!"{file}: a plan with records was read")
  IO.println "9 plans with records are not read"

end Noctium.EffectCallPlanReplay
