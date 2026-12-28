import proofs.EffectCallPlan
import proofs.BooleanCalls
import proofs.EffectCalls

/-! Replay the plan theorems on the files that an ordinary build wrote. Each emitted plan must fit
its circuit, and each plan that a single change produces must be refused. -/
namespace Noctium.EffectCallPlanReplay

open Lean Verification NativeRelation NativeRelationJson EffectCall EffectCalls BooleanCalls

/-- The general claim, with its parts spelled out. Weakening it stops this file. -/
theorem pinned {decls : List StateDecl} {call : Entrypoint} {circuit impact : ArtifactBytes.Bytes}
    {ctx : EvalContext} {hash : Hash} {state : LedgerState} {xs : List Node} {out : Outcome}
    (checked : check decls call circuit = _root_.Bool.true)
    (planned : checkPlan decls call circuit impact = _root_.Bool.true)
    (encoded : encodeState decls state = some xs)
    (native : Accepted circuit ctx hash xs state.events out) :
    ∃ steps w plan env final, circuitRows circuit = .ok steps ∧
      OpenZeppelinPort.ConfidentialTokenNative.Satisfies ctx hash steps w out.streams ∧
      hostPlan call impact = .ok plan ∧ CalledWith decls call ctx state env out ∧
      (∃ made next log, call.circuit.run ctx env = .ok made ∧
        observe ctx (conditional call) (made ++ env) (entering state) = .ok (final, next, log)) ∧
      readTape ctx (view call plan final) plan.reads = some out.streams.publicValues ∧
      (∀ test ∈ plan.tests, test.eval ctx (view call plan final) = .ok _root_.Bool.true) ∧
      program ctx (view call plan final) plan.items = some (published w steps) ∧
      returnTape ctx (view call plan final) plan.returns = some out.returned ∧
      plan.returns.map (·.name) = call.returns.map (·.name) ∧
      testsSource call plan = _root_.Bool.true ∧
      execute (published w steps) (holding [] xs state.events) =
        some ⟨[(_root_.Bool.true, .array out.state)], out.events, 0⟩ :=
  let ⟨steps, w, plan, env, final, decoded, sat, planRead, called, seen, follows, ran⟩ :=
    accepted_builds checked planned encoded native
  ⟨steps, w, plan, env, final, decoded, sat, planRead, called, seen,
    follows.reads, follows.tests, follows.program, follows.returns, follows.names, follows.source, ran⟩

run_cmd do
  for root in [``pinned, ``fits_sound, ``accepted_builds, ``called_builds] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

private partial def mentions (name : String) : Json → _root_.Bool
  | .arr values => values.any (mentions name)
  | .obj fields => (fields.get? "name") == some (.str name) ||
      fields.toList.any fun (_, value) => mentions name value
  | _ => _root_.Bool.false

private def unused (json : Json) : _root_.Bool :=
  match json.getObjValAs? String "tag", json.getObjValAs? String "name", json.getObjVal? "body" with
  | .ok "let", .ok name, .ok body => !mentions name body
  | _, _, _ => _root_.Bool.false

private def renamed (json : Json) : List (String × String) :=
  let name (value : Json) (tag : String) := do
    guard ((value.getObjValAs? String "tag").toOption == some tag)
    (value.getObjValAs? String "name").toOption
  ((do return [(← name json "let", ← name (← (json.getObjVal? "value").toOption) "reference")]) :
    Option _).getD []

private partial def leaves (names : List String) (json : Json)
    (same : List (String × String) := []) : List Json :=
  match json with
  | .arr values => (List.range values.size).flatMap fun i =>
      (leaves names values[i]! same).map fun other => .arr (values.set! i other)
  | .obj fields => fields.toList.flatMap fun (key, value) =>
      let put (other : Json) := Json.obj (fields.insert key other)
      if key == "value" && unused json then [] else
      match key, value with
      | "tag", _ | "op", _ | "type", _ | "maximum", _ => []
      | "name", .str name =>
        if (json.getObjValAs? String "tag").toOption == some "reference" then
          (names.filter fun other => other != name && same.lookup name != some other).map
            (put ∘ .str) else []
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
      | _, _ => (leaves names value (renamed json ++ same)).map put
  | _ => []

private def opName (row : Json) : String :=
  match row.getObjVal? "operation" with
  | .ok inner => (inner.getObjValAs? String "op").toOption.getD ""
  | .error _ => (row.getObjValAs? String "op").toOption.getD ""

private inductive Fault where
  | order | missing | repeated | condition | operand | taken | tested | returned
  deriving BEq, Repr

private def meaning (condition : Json) : Json :=
  match condition.getObjValAs? String "tag", condition.getObjVal? "body" with
  | .ok "lets", .ok body => body
  | _, _ => condition

private def faults (exchange : _root_.Bool) (plan : Json) : Except String (List (Fault × String × Json)) := do
  let rows ← arrayField plan "operations"
  let reads ← arrayField plan "reads"
  let declared ← reads.toList.mapM fun row => row.getObjValAs? String "name"
  let names := if exchange then declared else []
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
      for other in leaves names guard ++ conditions.filter (meaning · != meaning guard) do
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
  return found.reverse

private def replay (directory : System.FilePath) (file : String) (operation : Operation)
    (needs : List String) (exchange := _root_.Bool.true) : IO Unit := do
  let circuit := (← IO.FS.readBinFile (directory / (file ++ ".zkir"))).data.toList
  let impact := (← IO.FS.readBinFile (directory / (file ++ ".impact.json"))).data.toList
  let steps ← IO.ofExcept (circuitRows circuit)
  let some parts := compileParts steps operation.state operation.source
    | throw (IO.userError s!"{file}: the circuit does not fit the call")
  let admits (copy : Json) := match readPlan operation.source copy with
    | .ok plan => agreesPlan steps operation.source parts.final plan
    | .error _ => _root_.Bool.false
  let plan ← IO.ofExcept (hostPlan operation.source impact)
  unless checkPlan operation.state operation.source circuit impact do throw (IO.userError s!"{file}: the emitted plan does not fit")
  unless opened operation.source plan == needs do
    throw (IO.userError s!"{file}: the plan opens {opened operation.source plan}")
  let plan ← IO.ofExcept (ArtifactBytes.parseWithLimit (1024 * 1024) impact)
  unless admits plan do throw (IO.userError s!"{file}: the parsed plan does not fit")
  let changed ← IO.ofExcept (faults exchange plan)
  let mut wrong := []
  for (_, name, copy) in changed do
    if admits copy then wrong := name :: wrong
  unless wrong.isEmpty do throw (IO.userError s!"{file}: accepted changes in {wrong}")
  let count (fault : Fault) := (changed.filter (·.1 == fault)).length
  IO.println s!"{file}: fits, opens {needs}; refused {count .order} orders, \
    {count .missing} missing, {count .repeated} repeated, {count .condition} conditions, \
    {count .operand} operands, {count .taken} reads, {count .tested} tests, \
    {count .returned} returns"

#eval show IO Unit from do
  let some directory ← IO.getEnv "EFFECT_CALL_ARTIFACTS"
    | throw (IO.userError "EFFECT_CALL_ARTIFACTS must name the artifact directory")
  for (file, operation, needs) in [
      ("EffectCallCases.transferOwner", transferOwner, ["next"]),
      ("EffectCallCases.copyShare", copyShare, []),
      ("EffectCallCases.raiseLimit", raiseLimit, []),
      ("EffectCallCases.moveLimit", moveLimit, []),
      ("EffectCallLedger.spend", spend, ["amount"]),
      ("EffectCallLedger.vote", vote, ["weight"]),
      ("EffectCallLedger.enroll", enroll, []),
      ("EffectCallLists.take", takeStep, []),
      ("EffectCallLists.clear", clearSteps, []),
      ("Issue43MapMembership.initOnce", initOnce, []),
      ("NativeSet.update", updateSets, []),
      ("NativeSet.inspect", inspectSets, ["bucket"]),
      ("NestedMapSize.put", putFlag, []),
      ("NestedMapSize.dropKey", dropFlag, []),
      ("NestedMapSize.count", countFlags, []),
      ("EventAssertionRollback.pauseThenAssert", pauseThenAssert, []),
      ("StandardEvents.Token.logSpend", logSpend, ["nullifier"])] do
    replay directory file operation needs
  for (file, operation, needs) in [("NativeHelperBranches.update", update, ["enabled"]),
      ("HelperLowering.Vault.transfer", transfer, [])] do
    replay directory file operation needs (exchange := _root_.Bool.false)
  for (file, operation) in [("EffectCallRecords.file", fileReceipt),
      ("EffectCallRecords.reprice", reprice), ("EffectCallRecords.withdraw", withdraw),
      ("EffectCallRecords.store", storeReceipt), ("EffectCallLists.append", appendStep),
      ("EffectCallReads.review", reviewReceipts), ("EffectCallReads.search", searchArchive),
      ("EffectCallReads.peek", peekSteps), ("EffectCallReads.audit", auditReserve),
      ("HelperLowering.Vault.settle", settle)] do
    let impact := (← IO.FS.readBinFile (directory / (file ++ ".impact.json"))).data.toList
    match hostPlan operation.source impact with
    | .error message => unless ["unsupported operation", "unsupported type", "unsupported plan field"].contains message do
        throw (IO.userError s!"{file}: another refusal, {message}")
    | .ok _ => throw (IO.userError s!"{file}: a plan with records was read")
  IO.println "10 plans with records are not read"

end Noctium.EffectCallPlanReplay
