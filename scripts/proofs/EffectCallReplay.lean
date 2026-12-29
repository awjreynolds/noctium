import proofs.BooleanCalls
import proofs.EffectCalls
import tests.ZeroWidthSet

/-! Replay the whole-call theorems on the files that an ordinary build wrote. The replay runs
the check on every file, then requires it to refuse each file that a single change produces. -/
namespace Noctium.EffectCallReplay

open Lean Verification NativeRelation EffectCall EffectCalls BooleanCalls

/-- The general claim, with the equivalence spelled out. Weakening it stops this file. -/
theorem pinned {decls : List StateDecl} {call : Entrypoint} {circuit : ArtifactBytes.Bytes}
    (checked : check decls call circuit = _root_.Bool.true) :
    (∃ state slots, encodeState decls state = some slots) ∧
    ∀ (ctx : EvalContext) (hash : Hash) (state : LedgerState) (slots : List Node)
      (env : EvalEnv) (out : Outcome), ctx.modulus = Field.modulus →
      OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx →
      encodeState decls state = some slots →
      offers call.circuit.inputs env = _root_.Bool.true →
      ((Passes call env out.streams ∧ Accepted circuit ctx hash slots state.events out) ↔
        CalledWith decls call ctx state env out) := by
  refine ⟨(check_applicable checked (ctx := context) rfl).1, ?_⟩
  intro ctx hash state slots env out modulus law encoded offered
  obtain ⟨_, _, _, _, _, observed, _⟩ := check_parts checked
  rw [decides checked modulus law hash encoded offered, outcome_iff observed]

/-- The claim for a call that may read the block time or the contract address, above any lower
stack that holds the ones of the source context. -/
theorem pinned_in {decls : List StateDecl} {call : Entrypoint} {circuit : ArtifactBytes.Bytes}
    (checked : checkIn decls call circuit = _root_.Bool.true) :
    ∀ (ctx : EvalContext) (hash : Hash) (effects : _root_.Bool × Node) (strong : _root_.Bool)
      (items : List Node) (rest : List (_root_.Bool × Node)) (state : LedgerState)
      (slots : List Node) (env : EvalEnv) (out : Outcome), ctx.modulus = Field.modulus →
      OpenZeppelinPort.ConfidentialTokenNative.Coordinates ctx →
      items[0]? = some (addressNode ctx) → items[2]? = some (timeNode ctx) →
      encodeState decls state = some slots →
      offers call.circuit.inputs env = _root_.Bool.true →
      ((Passes call env out.streams ∧ AcceptedIn circuit ctx hash
          (effects :: (strong, .array items) :: rest) slots state.events out) ↔
        outcome decls call ctx state env = some out) := by
  intro ctx hash effects strong items rest state slots env out modulus law address time
  exact decides_in checked modulus law hash ⟨_, _, _, _, rfl, address, time⟩

/-- `Accepted` in terms of the rows as they were emitted: their constraints, the run of the
instructions that they publish, and the transcripts. A test of the VM is not a premise. -/
theorem pinned_emitted {decls : List StateDecl} {call : Entrypoint}
    {circuit : ArtifactBytes.Bytes} {ctx : EvalContext} {hash : Hash} {state : LedgerState}
    {slots : List Node} {out : Outcome} (checked : check decls call circuit = _root_.Bool.true)
    (encoded : encodeState decls state = some slots) :
    Accepted circuit ctx hash slots state.events out ↔
      ctx.modulus = Field.modulus ∧ ∃ steps w, unsharedRows circuit = .ok steps ∧
        (∀ step ∈ steps, Zkir.Constraint.Holds ctx hash w step) ∧
        out.streams.publicValues = OpenZeppelinPort.ConfidentialTokenNative.consumed w.native
          (OpenZeppelinPort.ConfidentialTokenNative.inputNames .«public» steps) ∧
        out.streams.privateValues = OpenZeppelinPort.ConfidentialTokenNative.consumed w.native
          (OpenZeppelinPort.ConfidentialTokenNative.inputNames .«private» steps) ∧
        execute (published w steps) (holding [] slots state.events) =
          some ⟨[(_root_.Bool.true, .array out.state)], out.events, 0⟩ ∧
        out.returned = (returnRow steps).map (·.read w.native) :=
  accepted_emitted checked encoded

open Zkir OpenZeppelinPort.ConfidentialTokenNative in
def comparedTwice (ranges : List String) (guard : String) : List Constraint :=
  ranges.map (fun name => (.bits (.reference name) 1)) ++
  [.lessThan (.reference "p") (.reference "q") 1 "less",
    .testEq (.reference "less") (.immediate zero) "first",
    .lessThan (.reference "p") (.reference "q") 1 "again",
    .testEq (.reference "again") (.immediate zero) "second",
    .select (.reference guard) (.immediate one) (.immediate zero) "result"]

/-- Two equal comparisons share a guard only when rows hold both operands to the width. -/
theorem sharing_needs_ranges :
    shareGuards (comparedTwice ["p", "q"] "second") = comparedTwice ["p", "q"] "first" ∧
    ∀ ranges ∈ [[], ["p"], ["q"]],
      shareGuards (comparedTwice ranges "second") = comparedTwice ranges "second" := by
  decide +kernel

run_cmd do
  for root in [``pinned, ``pinned_emitted, ``sharing_needs_ranges, ``accepted_emitted,
      ``constraints_suffice_unshared, ``run_accepted, ``runs_iff, ``pinned_in, ``iff_source_in, ``effect_agrees, ``gather_agrees, ``call_ran,
      ``iff_source, ``decides, ``decides_in, ``constraints_suffice, ``constraints_suffice_in,
      ``check_applicable,
      ``transfer_owner_accepts, ``transfer_owner_refuses,
      ``copy_share_writes, ``copy_share_skips, ``copy_share_refuses, ``init_once_writes,
      ``init_once_keeps, ``init_once_refuses, ``update_sets_inserts, ``update_sets_removes,
      ``inspect_sets_decides, ``pause_then_assert_decides, ``log_spend_decides,
      ``log_spend_refuses, ``put_flag_decides, ``drop_flag_decides, ``count_flags_decides,
      ``spend_accepts, ``spend_refuses, ``vote_accepts, ``vote_skips, ``vote_refuses,
      ``enroll_accepts, ``enroll_refuses,
      ``file_receipt_decides, ``reprice_accepts, ``reprice_refuses, ``withdraw_decides,
      ``store_receipt_decides, ``append_step_accepts, ``append_step_skips,
      ``append_step_refuses, ``take_step_accepts, ``take_step_refuses, ``clear_steps_decides,
      ``review_receipts_accepts, ``review_receipts_refuses, ``search_archive_decides,
      ``peek_steps_accepts, ``peek_steps_refuses, ``audit_reserve_decides,
      ``check_time_before, ``check_time_at, ``check_time_missing, ``identify_decides,
      ``identify_missing,
      ``HelperCalls.bytes_follow_helper, ``vault_follows, ``raise_limit_writes,
      ``raise_limit_skips, ``raise_limit_refuses, ``move_limit_writes, ``move_limit_decides] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

run_cmd do
  for (op, accepted, refused, limit) in
      [("eq", maxCellSize 60, maxCellSize 61, eqLimit),
       ("log", maxLogSize 955, maxLogSize 956, logLimit)] do
    unless (checkCellLimit "boundary" op accepted limit).isOk do
      throwError "refused the {op} boundary"
    let .error reason := checkCellLimit "boundary" op refused limit
      | throwError "accepted oversized {op}"
    unless reason == s!"boundary: {op} needs up to {refused} bytes, limit {limit}" do
      throwError "wrong size refusal: {reason}"

run_cmd do
  let count : Effect := .mapIsEmpty "members" "empty" []
  let event : Effect := .emitEvent .shieldedSpend (.ref "nullifier")
  for (bad, good, op, size, eqBytes, logBytes) in
      [(count, event, "eq", 10, 9, logLimit), (event, count, "log", 101, eqLimit, 100)] do
    let effects := [good, good, good]
    for i in [:effects.length] do
      let name := s!"call{i}"
      let checkList := fun xs => checkSizesAt eqBytes logBytes
        { name, circuit := { name }, effects := xs }
      let changed := effects.set i bad
      unless (checkList (changed.eraseIdx i)).isOk do
        throwError "refused after removing {op} at {i}"
      for xs in [changed, effects.insertIdx i bad] do
        let .error reason := checkList xs | throwError "missed {op} at {i}"
        unless reason == s!"{name}: {op} needs up to {size} bytes, limit {size - 1}" do
          throwError "wrong named refusal: {reason}"

#guard !OpenZeppelinPort.ConfidentialTokenNative.ordered []
  [.transientHash [.reference "%unknown"] "%h", .transientHash [.reference "%unknown"] "%h"]
#guard !OpenZeppelinPort.ConfidentialTokenNative.ordered [] [.transientHash [] "%h"]

private def withRows (json : Json) (rows : Array Json) : Except String ArtifactBytes.Bytes := do
  let changed := Json.obj ((← json.getObj?).insert "instructions" (.arr rows))
  pure (changed.pretty ++ "\n").toUTF8.data.toList

private def opcode (row : Json) : String := (row.getObjValAs? String "op").toOption.getD ""

private def setField (row : Json) (key : String) (value : Json) : Except String Json := do
  pure (.obj ((← row.getObj?).insert key value))

/-- Every row with one listed operand replaced by a literal that it does not hold. -/
private def operandChanges (key : String) (row : Json) : Except String (List Json) := do
  let .ok (.arr values) := row.getObjVal? key | return []
  (List.range values.size).mapM fun i =>
    let other := if values[i]! == Json.str "0x07" then "0x06" else "0x07"
    setField row key (.arr (values.set! i (.str other)))

/-- A row that loses its condition. -/
private def guardChanges (row : Json) : Except String (List Json) :=
  match row.getObjValAs? String "guard" with
  | .ok guard => if guard.startsWith "%" then do
      return [← setField row "guard" (if opcode row == "impact" then "0x01" else .null)]
    else return []
  | .error _ => return []

/-- Rows with one changed Bool operand: the other constant, exchanged alternatives, one operand
used twice, or another result to encode. Every change keeps a well-typed row. -/
private def booleanChanges (rows : Array Json) (i : Nat) : Except String (List Json) := do
  let row := rows[i]!
  let field key := row.getObjVal? key
  match opcode row with
  | "load_constant" =>
    let other := if (← field "encoding") == .arr #["0x01"] then "0x00" else "0x01"
    return [← setField row "encoding" (.arr #[.str other])]
  | "cond_select" =>
    return [← setField (← setField row "a" (← field "b")) "b" (← field "a")]
  | "and" =>
    let .ok (.arr #[left, right]) := field "inputs" | throw "malformed conjunction"
    return (← [left, right].mapM fun operand => setField row "inputs" (.arr #[operand, operand]))
  | "encode" =>
    let earlier := (rows.toList.take i).filter (opcode · == "load_constant")
    earlier.mapM fun constant => do setField row "input" (← constant.getObjVal? "output")
  | _ => return []

/-- A comparison with another operand, or with a width that is one bit narrower or wider. -/
private def comparisonChanges (row : Json) : Except String (List Json) := do
  unless opcode row == "less_than" do return []
  let width ← row.getObjValAs? Nat "bits"
  let edits : List (String × Json) := [("a", "0x07"), ("b", "0x07"), ("a", ← row.getObjVal? "b"),
    ("b", ← row.getObjVal? "a"), ("bits", toJson (width - 1)), ("bits", toJson (width + 1))]
  edits.mapM fun (key, value) => setField row key value

private def compared (a b : String) : Json :=
  .mkObj [("op", "less_than"), ("a", a), ("b", b), ("bits", 1), ("output", "%stray")]

/-- Rows that stop the pinned VM because a literal is out of range. -/
private def strayLiterals : List Json :=
  [compared "0x02" "0x01", compared "0x01" "0x02", .mkObj [("op", "assert"), ("cond", "0x02")]]

/-- Rows that stop the pinned VM unless their operand is in range. `wire` names an input that no
row holds to one bit. `scripts/proofs/native/row_checks.rs` runs the same kinds of row there. -/
private def strayWires (wire : String) : List Json :=
  [compared wire "0x01", compared "0x01" wire, .mkObj [("op", "assert"), ("cond", wire)],
    .mkObj [("op", "constrain_bits"), ("val", wire), ("bits", 1)],
    .mkObj [("op", "constrain_to_boolean"), ("val", wire)],
    .mkObj [("op", "public_input"), ("guard", wire), ("type", "Scalar<BLS12-381>"),
      ("output", "%stray")]]

private def unusedHash : Json :=
  .mkObj [("op", "transient_hash"), ("inputs", .arr #["0x01", "0x02"]), ("output", "%stray")]

/-- The first input that no row holds to one bit. -/
private def wideInput (rows : Array Json) : Option String := do
  let text (row : Json) key := (row.getObjValAs? String key).toOption
  let flags := rows.filterMap fun row =>
    if opcode row == "constrain_to_boolean" then text row "val" else none
  let first ← rows.find? fun row => ["public_input", "private_input"].contains (opcode row) &&
    (text row "output").any (!flags.contains ·)
  text first "output"

/-- The comparison whose result a row asserts, without the name of that result. -/
private def assertedComparison (rows : Array Json) (row : Json) : Option Json := do
  guard (opcode row == "assert")
  let result ← (row.getObjVal? "cond").toOption
  let compared ← rows.find? fun other =>
    opcode other == "less_than" && (other.getObjVal? "output").toOption == some result
  (setField compared "output" .null).toOption

/-- Whether a file without this row states the same relation, so that the check accepts both.
A range check on a literal and an assertion of one hold for every witness, and the compiler
repeats an asserted comparison with a new result name. -/
private def redundant (rows : Array Json) (i : Nat) : _root_.Bool :=
  let operand key := (rows[i]!.getObjValAs? String key).toOption.getD "%"
  match opcode rows[i]! with
  | "constrain_bits" => (operand "val").startsWith "0x"
  | "assert" => operand "cond" == "0x01" || (assertedComparison rows rows[i]!).any fun compared =>
      (List.range rows.size).any fun j =>
        j != i && assertedComparison rows rows[j]! == some compared
  | _ => _root_.Bool.false

/-- Every file that one removal, exchange or changed operand produces. -/
private def changes (json : Json) : Except String (List (String × ArtifactBytes.Bytes)) := do
  let rows ← Backend.Native.arrayField json "instructions"
  let mut changed := []
  for i in List.range rows.size do
    let row := rows[i]!
    let name := s!"{opcode row} row {i}"
    unless redundant rows i do
      changed := (s!"without {name}", ← withRows json (rows.eraseIdx! i)) :: changed
    let edits := (← operandChanges "inputs" row) ++ (← operandChanges "vals" row) ++
      (← guardChanges row) ++ (← booleanChanges rows i) ++ (← comparisonChanges row)
    for edit in edits do
      changed := (s!"altered {name}", ← withRows json (rows.set! i edit)) :: changed
    if opcode row == "impact" && i + 1 < rows.size && opcode rows[i + 1]! == "impact" &&
        rows[i + 1]! != row then
      let swapped := (rows.set! i rows[i + 1]!).set! (i + 1) row
      changed := (s!"exchanged {name}", ← withRows json swapped) :: changed
  for row in strayLiterals ++ (wideInput rows).elim [] strayWires do
    let copy ← withRows json (rows.insertIdx! (rows.size - 1) row)
    changed := (s!"an inserted row {row.compress}", copy) :: changed
  return changed.reverse

/-- The files whose inputs are all held to one bit. Another file without a wide input is an error,
because the replay would then leave out the inserted rows that need one. -/
private def bitInputsOnly : List String := ["EventAssertionRollback.pauseThenAssert.zkir"]

private def replay (directory : System.FilePath) (file : String) (operation : Operation)
    (check := EffectCall.check) : IO Unit := do
  let bytes := (← IO.FS.readBinFile (directory / file)).data.toList
  IO.ofExcept (checkSizes operation.source)
  let admits := check operation.state operation.source
  unless admits bytes do throw (IO.userError s!"{file}: the emitted bytes failed the check")
  let json ← IO.ofExcept (ArtifactBytes.parse bytes)
  let rows ← IO.ofExcept (Backend.Native.arrayField json "instructions")
  unless (wideInput rows).isNone == bitInputsOnly.contains file do
    throw (IO.userError s!"{file}: unexpected inputs for the inserted rows")
  let changed ← IO.ofExcept (changes json)
  let decoded := (changed.filter fun copy => (circuitRows copy.2).isOk).length
  for (change, altered) in changed do
    if admits altered then throw (IO.userError s!"{file}: accepted {change}")
  let hashed ← IO.ofExcept (withRows json (rows.insertIdx! (rows.size - 1) unusedHash))
  unless (circuitRows hashed).isOk && !admits hashed do
    throw (IO.userError s!"{file}: an unused transient hash was not read and refused")
  let merkle : StateDecl := {name := "$unused", kind := .merkleTree 4}
  for (what, state) in [("an unencodable declaration", operation.state ++ [merkle]),
      ("a repeated declaration", operation.state ++ operation.state.take 1)] do
    if state.length != operation.state.length && check state operation.source bytes then
      throw (IO.userError s!"{file}: accepted {what}")
  IO.println s!"{file}: {bytes.length} bytes accepted, {changed.length} changed copies refused, \
    {changed.length - decoded} of them by the decoder"

private def refuse (directory : System.FilePath) (file : String) (state : List StateDecl)
    (entries : List Entrypoint) (name : String) : IO Unit := do
  let some call := entries.find? (·.name == name) | throw (IO.userError s!"no entrypoint {name}")
  let bytes := (← IO.FS.readBinFile (directory / file)).data.toList
  if check state call bytes then throw (IO.userError s!"{file}: accepted an unsupported call")
  IO.println s!"{file}: refused"

#eval show IO Unit from do
  let some directory ← IO.getEnv "EFFECT_CALL_ARTIFACTS"
    | throw (IO.userError "EFFECT_CALL_ARTIFACTS must name the artifact directory")
  for (file, operation) in [("EffectCallCases.transferOwner", transferOwner),
      ("EffectCallCases.copyShare", copyShare), ("Issue43MapMembership.initOnce", initOnce),
      ("NativeSet.update", updateSets), ("NativeSet.inspect", inspectSets),
      ("EventAssertionRollback.pauseThenAssert", pauseThenAssert),
      ("StandardEvents.Token.logSpend", logSpend), ("NestedMapSize.put", putFlag),
      ("NestedMapSize.dropKey", dropFlag), ("NestedMapSize.count", countFlags),
      ("EffectCallLedger.spend", spend), ("EffectCallLedger.vote", vote),
      ("EffectCallLedger.enroll", enroll),
      ("EffectCallRecords.file", fileReceipt), ("EffectCallRecords.reprice", reprice),
      ("EffectCallRecords.withdraw", withdraw), ("EffectCallRecords.store", storeReceipt),
      ("EffectCallLists.append", appendStep), ("EffectCallLists.take", takeStep),
      ("EffectCallLists.clear", clearSteps),
      ("EffectCallReads.review", reviewReceipts), ("EffectCallReads.search", searchArchive),
      ("EffectCallReads.peek", peekSteps), ("EffectCallReads.audit", auditReserve),
      ("StandardEvents.Token.logHelperSpend",
        named StandardEvents.Token.state StandardEvents.Token.entrypoints "logHelperSpend"),
      ("EffectCallCases.raiseLimit", raiseLimit), ("EffectCallCases.moveLimit", moveLimit),
      ("NativeHelperBranches.update", update), ("HelperLowering.Vault.transfer", transfer),
      ("HelperLowering.Vault.settle", settle), ("HelperLowering.Vault.batch",
        named HelperLowering.Vault.state HelperLowering.Vault.entrypoints "batch")] do
    replay directory (file ++ ".zkir") operation
  for (file, operation) in [("NativeBlockTime.checkTime", checkTime),
      ("NativeContractAddress.identify", identify)] do
    replay directory (file ++ ".zkir") operation checkIn
    refuse directory (file ++ ".zkir") operation.state [operation.source] operation.source.name
  for name in ["transfer", "batch", "settle"] do
    unless (HelperCertificate.inspect HelperLowering.program name
        (HelperLowering.compiled name)).isOk do
      throw (IO.userError s!"{name}: the compiled helper failed its check")
  for name in ["readMember", "addMember", "deleteMember"] do
    refuse directory s!"ZeroWidthSet.{name}.zkir" ZeroWidthSet.state ZeroWidthSet.entrypoints name
  refuse directory "StandardEvents.Token.logCatalog.zkir" StandardEvents.Token.state
    StandardEvents.Token.entrypoints "logCatalog"

deriving instance BEq for Node, InputStreams, Outcome

private def field (n : Nat) : Cell := ⟨[fieldTag], [scalar n]⟩

/-- An integer up to 65535. -/
private def short (n : Nat) : Cell := ⟨[scalar 2], [scalar n]⟩

/-- Helper calls that the kernel cannot evaluate, with their single outcomes. The theorems make
each one the only outcome that the checked bytes accept. -/
private def helperCalls :
    List (String × Operation × LedgerState × EvalEnv × Option Outcome) :=
  let balance : LedgerState := {cells := [("balance", .native 3)]}
  let updating (enabled : _root_.Bool) (value : Nat) : EvalEnv :=
    [("enabled", .bool enabled), ("value", .native value)]
  let vault : LedgerState := {
    cells := [("last", .uint 65535 0)]
    maps := [("balances", [(.native 1, .uint 65535 100), (.native 2, .uint 65535 5)])]}
  let moving (value : Nat) : EvalEnv :=
    [("from", .native 1), ("to", .native 2), ("value", .uint 65535 value)]
  let bank (balance : Nat) : LedgerState :=
    {vault with maps := [("balances", [(.native 9, .uint 65535 balance)])]}
  let settling (bonus side : Nat × Nat) : EvalEnv :=
    [("account", .native 9), ("order.count", .native 4),
      ("order.bonus.$tag", .native bonus.1), ("order.bonus.$payload0", .native bonus.2),
      ("order.side.$tag", .native side.1), ("order.side.$payload0", .native side.2)]
  let settled (public_ : List Nat) (balance last : Nat) (returned : List Nat) : Option Outcome :=
    some ⟨⟨public_.map scalar, []⟩,
      [.map [(field 9, .cell (short balance))], .cell (short last)], [], returned.map scalar⟩
  [("update accepted", update, balance, updating _root_.Bool.true 7,
      some ⟨⟨[scalar 7], [one]⟩, [.cell (field 7)], [], [scalar 7]⟩),
    ("update skipped", update, balance, updating _root_.Bool.false 8,
      some ⟨⟨[scalar 8], [zero]⟩, [.cell (field 3)], [], [scalar 8]⟩),
    ("update refused", update, balance, updating _root_.Bool.true 8, none),
    ("transfer accepted", transfer, vault, moving 60, some {
      streams := ⟨[1, 2, 60, 100, 5].map scalar, []⟩
      state := [.map [(field 2, .cell (short 65)), (field 1, .cell (short 40))], .cell (short 0)]
      events := []
      returned := [scalar 65]}),
    ("transfer refused", transfer, vault, moving 101, none),
    ("settle with a bonus", settle, bank 10, settling (1, 5) (1, 1),
      settled [9, 4, 1, 5, 1, 1, 10] 15 5 [1, 5]),
    ("settle without a bonus", settle, bank 10, settling (0, 0) (0, 7),
      settled [9, 4, 0, 0, 0, 7] 10 4 [0, 0]),
    ("settle over the limit", settle, bank 65531, settling (1, 5) (0, 7), none),
    ("settle at the limit without a bonus", settle, bank 65535, settling (0, 0) (0, 7),
      settled [9, 4, 0, 0, 0, 7] 65535 4 [0, 0])]

#eval show IO Unit from do
  for (name, operation, state, env, expected) in helperCalls do
    unless offers operation.source.circuit.inputs env do
      throw (IO.userError s!"{name}: the arguments do not fit the inputs")
    let found := outcome operation.state operation.source context state env
    unless found == expected do
      throw (IO.userError s!"{name}: another outcome, {repr (found.map (·.state))}")
  IO.println s!"{helperCalls.length} helper calls have their expected outcomes"

end Noctium.EffectCallReplay
