import Noctium.PublicView

open Noctium

private def samples : List Effect :=
  let n := Expr.ref (ty := .native) "secret"
  let b := Expr.ref (ty := .bool) "secret"
  let h := Expr.ref (ty := .bytes 32) "secret"
  let u := Expr.ref (ty := .uint (2 ^ 64 - 1)) "secret"
  let key := PathKey.mk .native n
  let keys := [key]
  let values := [LedgerFieldExpr.mk .native n]
  let fields := [("read", Ty.native)]
  [.readCell "s" "r" .native, .readMap "s" "r" .native .native n,
   .readMember "s" "r" .native .native n, .readContractAddress "r", .require b,
   .writeCell "s" .native n, .writeMap "s" .native .native n n, .requireAbsent "s" .native n,
   .claimContractCall h h n, .claimShielded .receive h, .mintShielded h u, .mintUnshielded h u,
   .incUnshieldedInputs h (.ref "secret") b, .incUnshieldedOutputs h (.ref "secret") b,
   .claimUnshieldedCoinSpend h (.ref "secret") b b h, .requireContractCaller h, .checkpoint,
   .readCaller ⟨"a", "b", "c", "d"⟩, .readTokenBalance "r" h b .exact,
   .blockTimeCompare "r" _root_.Bool.true u, .emitEvent .paused (.ref "secret"),
   .readPath "s" "r" keys .native, .memberPath "s" "r" keys,
   .memberRecordSet "s" "r" keys values, .readRecordMap "s" "r" .native values keys,
   .readRecordMapComposite "s" "r" .unit values fields keys, .memberRecordMap "s" "r" values keys,
   .writeRecordMap "s" values .native n keys, .writeRecordMapComposite "s" .unit values values keys,
   .removeRecordMap "s" values keys, .mapIsEmpty "s" "r" keys, .mapSize "s" "r" keys,
   .counterRead "s" "r" keys, .counterLessThan "s" "r" keys u, .numberedInsert "s" key _root_.Bool.true,
   .counterBound "s" keys .raiseTo u, .counterAdjust "s" keys _root_.Bool.false (.ref "secret"),
   .counterReset "s" keys, .insertPath "s" keys .native n, .writePath "s" keys .native n,
   .readCompositePath "s" "r" keys .unit fields, .writeCompositePath "s" keys .unit values,
   .listLength "s" "r" keys, .listHead "s" "r" keys .unit fields, .listPushFront "s" keys .unit values,
   .listPopFront "s" keys, .listReset "s" keys, .merkleTreeIsFull "s" "r",
   .merkleTreeCheckRoot "s" n "r", .merkleTreeInsertHash "s" h, .merkleTreeInsertHashIndex "s" h u,
   .merkleTreeReset "s", .merkleTreeResetHistory "s", .merkleTreeIsFullAt "s" keys "r",
   .merkleTreeCheckRootAt "s" keys n "r", .merkleTreeInsertHashAt "s" keys h,
   .merkleTreeInsertHashIndexAt "s" keys h u, .merkleTreeResetAt "s" keys 8 _root_.Bool.false _root_.Bool.false,
   .merkleTreeResetHistoryAt "s" keys, .emptyMapPath "s" keys, .setInsert "s" keys,
   .setInsertRecord "s" keys values, .removeRecordSet "s" keys values, .removePath "s" keys,
   .shielded .receive h h (.ref "secret") h]

run_cmd do
  let .inductInfo info ← Lean.getConstInfo ``Noctium.Effect | throwError "expected Effect"
  let mut seen := #[]
  for effect in samples do
    let sampleEntry : Entrypoint := {name := "sample", effects := [effect], circuit := {
      name := "example", inputs := [⟨"secret", .native, .private, {}⟩]}}
    let lines := (PublicView.operation `Test sampleEntry).lines
    let expected := match Disclosure.describeEffect effect with
      | .proofConstraint .. => "success requires"
      | .publicEffect kind .. => kind
    unless lines.any (fun line => line.label == expected || line.label.startsWith s!"  {expected} ") &&
        lines.getLast?.map (·.label) == some "call succeeded" do
      throwError "unlisted effect {expected}"
    seen := seen.push expected
  unless seen.toList.eraseDups.length == info.ctors.length do throwError "missing Effect sample"
  Lean.logInfo m!"listed all {info.ctors.length} effect forms"

run_cmd do
  let released : Output := {name := "voteDelta", ty := .native, value := .disclose {} (.ref "choice")}
  let ballot : Circuit := {name := "ballot", inputs := [⟨"choice", .native, .private, {}⟩], outputs := [released]}
  let vote : Entrypoint := {
    name := "vote", circuit := ballot, effects := [.writeCell "total" .native (.ref "voteDelta")]}
  let view := PublicView.operation `Poll vote
  unless view.lines.any (fun line => line.label == "  writeCell value" && line.dependencies == ["choice"]) do
    throwError "vote total lost private choice"
  Lean.logInfo "vote total names private choice"

run_cmd do
  let args : Circuit := {name := "args", inputs := [⟨"account", .native, .private, {}⟩]}
  let getter : Entrypoint := {
    name := "lookup", circuit := args, callInputs := ["account"]
    returns := [{name := "key", ty := .native, value := .disclose {} (.ref "account")}]}
  let view := PublicView.operation `Book getter
  unless (view.report.getObjVal? "publicInputs").toOption == some (.arr #[]) &&
      (view.report.getObjVal? "committedArguments").toOption == some (Lean.toJson ["account"]) &&
      view.lines.map (·.label) == ["argument commitment account", "return commitment key", "call succeeded"] do
    throwError "commitment presented as clear data"
  Lean.logInfo "committed argument and return kept separate"

run_cmd do
  let inputs : Circuit := {name := "amounts", inputs := [
    ⟨"who", .native, .private, {}⟩, ⟨"amount", .native, .private, {}⟩]}
  let sampleEntry : Entrypoint := {name := "copy", circuit := inputs, effects := [
    .writeCell "total" .native (.disclose {} (.ref "amount")), .readCell "total" "after" .native,
    .writeCell "copy" .native (.ref "after"),
    .writeMap "balances" .native .native (.disclose {} (.ref "who")) (.ref "after"),
    .readMap "balances" "third" .native .native (.disclose {} (.ref "who")),
    .require (.eq (.ref (ty := .native) "third") (.native 100))]}
  let lines := (PublicView.operation `Book sampleEntry).lines
  unless (lines.filter (·.label == "  writeCell value")).map (·.dependencies) == [["amount"], ["amount"]] do
    throwError "cell read lost amount"
  unless lines.any (fun l => l.label == "success requires" && l.dependencies == ["who", "amount"]) do
    throwError "map read lost amount or key"
  Lean.logInfo "cell and map readbacks preserve private origins"

run_cmd do
  let released : Output := {name := "code", ty := .native, value := .disclose {} (.ref "choice")}
  let answerInputs : Circuit := {
    name := "answerInputs", inputs := [⟨"choice", .native, .private, {}⟩]
    outputs := [released, {released with name := "unused"}]}
  let sampleEntry : Entrypoint := {
    name := "answer", circuit := answerInputs
    returns := [{name := "answer", ty := .native, value := .ref "code"}]}
  let view := PublicView.operation `Book sampleEntry
  let values := (view.report.getObjVal? "publicValues").toOption.getD .null
  unless (values.getObjVal? "outputs").toOption == some (.arr #[]) &&
      view.lines.map (·.label) == ["return commitment answer", "call succeeded"] do
    throwError "committed or unused output listed as clear"
  Lean.logInfo "return-only and unused results stay out of public outputs"

run_cmd do
  let inputs : Circuit := {name := "pick", inputs := [
    ⟨"left", .native, .private, {}⟩, ⟨"right", .native, .private, {}⟩, ⟨"active", .bool, .public, {}⟩]}
  let ep : Entrypoint := {
    name := "replace", circuit := inputs
    effects := [.writeCell "total" .native (.ref "left"), .writeCell "total" .native (.ref "right"),
      .readCell "total" "stored" .native, .writeCell "copy" .native (.ref "stored")]
    effectGuards := [none, some (.ref "active"), none, none]}
  let lines := (PublicView.operation `Book ep).lines
  unless lines.any (fun l => l.label == "  writeCell value" && l.dependencies.contains "left" &&
      l.dependencies.contains "right") do throwError "guarded replacement forgot an earlier write"
  Lean.logInfo "guarded replacement keeps both origins"

run_cmd do
  let circuit : Circuit := {
    name := "test"
    inputs := [⟨"choice", .bool, .private, {}⟩, ⟨"wide", .uint 65535, .private, {}⟩]
    constraints := [.ref "choice"]}
  let ep : Entrypoint := {
    name := "answer", circuit := circuit
    returns := [{name := "small", ty := .uint 255, value := .cast (.uint 255) (.ref (ty := .uint 65535) "wide")}]}
  let lines := (PublicView.operation `Book ep).lines
  unless lines.any (fun l => l.label == "success requires a value from 0 to 255" && l.dependencies == ["wide"]) do
    throwError "return lost narrowing condition"
  unless lines.any (fun l => l.label == "call succeeded" && l.dependencies.contains "choice") do
    throwError "call success lost circuit condition"
  Lean.logInfo "return narrowing and circuit success keep their inputs"
