import proofs.SDKPairSource

/-! Parse the prefix of contracts/WitnessSource.lean through both pair wrappers.
The typed circuit has its own reconstruction proof. This driver reads surface
commands and never elaborates or executes them. -/
namespace Noctium.SDKPairSourceChecks

open Lean SDKPairSource
open scoped Noctium

private partial def tokens : Syntax → List String
  | .atom _ value => [value]
  | .ident _ raw _ _ => [raw.toString]
  | .node _ _ children => children.toList.flatMap tokens
  | .missing => []

/-- Keep the reviewed helper syntax beside the wrapper checks. Quotations
produce syntax trees without elaborating the enclosed declarations. -/
private def reviewedHelpers : Elab.Command.CommandElabM (List String × List String) := do
  let pairType ← `(command| def pairType : Types.CompositeType := .structure "TypedWitness.Pair")
  let pairProgram ← `(command| def pairProgram : Program := {
    composites := {structures := [{id := "TypedWitness.Pair", fields := [
      {name := "amount", type := .scalar (.uint 255)}, {name := "okay", type := .scalar .bool}]}]}
    witnesses := [
      {name := "pair", operation := "noctium.pair.v1", capability := "pair",
        parameters := [{name := "request", type := .composite pairType}], result := .composite pairType}]
    declarations := [
      {id := ⟨0, 0⟩, name := "fetchPair", parameters := [{name := "request", ty := .native}],
        compositeParameters := [("request", pairType)], result := .composite pairType,
        body := [.return (some (.witnessCall "fetch-pair" "pair" [.ref "request"]))]},
      {id := ⟨0, 1⟩, name := "claimPair",
        parameters := [{name := "expected", ty := .uint 255}, {name := "request", ty := .native}],
        compositeParameters := [("request", pairType)], result := .composite pairType, body := [
          .bind "answer" (.composite pairType) (.call "fetchPair" [.ref "request"]),
          .assert (.eq (.project (.ref "answer") (.field "amount")) (.ref "expected")),
          .assert (.project (.ref "answer") (.field "okay")),
          .stage "private" "cache/last" (.scalar (.uint 255)) (.project (.ref "answer") (.field "amount")),
          .return (some (.disclose {} (.ref "answer")))]}]
    exports := [
      {name := "pair", target := ⟨0, 1⟩,
        inputs := [{name := "expected", ty := .uint 255, visibility := .public}],
        compositeInputs := [{name := "request", type := pairType, visibility := .private}]}]
  })
  return (tokens pairType.raw, tokens pairProgram.raw)

private def castReference (expr : Syntax) : Except String (Nat × String) := do
  let `(nlexpr| cast(UInt $bits:num, $value:ident)) := expr
    | throw "expected a UInt cast of a reference"
  return (bits.getNat, value.getId.toString)

private def parseReturn (clause : Syntax) : Except String (String × Nat × Nat × String) := do
  let `(nlreturn| return $name:ident : UInt $bits:num := $value:nlexpr) := clause
    | throw "expected a typed UInt return"
  let (castBits, ref) ← castReference value
  return (name.getId.toString, bits.getNat, castBits, ref)

private def wrapper (scope program exportName circuit : String) (contract : Syntax) :
    Except String Fragment := do
  let `(noctium_contract $name:ident where $states:nlstate* $entries:nlentry* end) := contract
    | throw "expected a pair contract"
  let [field] := states.toList | throw "expected one cell"
  let `(nlstate| cell $cellName:ident : UInt $bits:num) := field | throw "expected a UInt cell"
  let [op] := entries.toList | throw "expected one entrypoint"
  let (entryName, usesCircuit, arguments, body, returns) ←
    match op with
    | `(nlentry| entry $id:ident uses $relation:ident where
          $body:nlstatement* $returns:nlreturn* end) =>
      pure (id, relation, [], body, returns)
    | `(nlentry| entry $id:ident uses $relation:ident $keyword:ident [$args,*] where
          $body:nlstatement* $returns:nlreturn* end) => do
      unless keyword.getId == `arguments do throw "expected the arguments clause"
      unless !args.getElems.isEmpty do throw "expected a nonempty arguments clause"
      pure (id, relation, args.getElems.toList.map fun arg => arg.getId.toString, body, returns)
    | _ => throw "expected a circuit entrypoint"
  let [statement] := body.toList | throw "expected one write"
  let `(nlstatement| $effect:nleffect) := statement | throw "expected a ledger effect"
  let `(nleffect| write $dest:ident := $value:nlexpr) := effect | throw "expected a cell write"
  let (writeBits, writeRef) ← castReference value
  let returnFields ← returns.toList.mapM (parseReturn ·.raw)
  return ⟨scope, program, exportName, circuit, name.getId.toString, cellName.getId.toString, bits.getNat,
    entryName.getId.toString, usesCircuit.getId.toString, arguments, dest.getId.toString,
    writeBits, writeRef, returnFields⟩

private def parse (env : Environment) (file : String) (helpers : List String × List String)
    (source : String) : IO (Except String (Fragment × Fragment)) := do
  let input := Parser.mkInputContext source file
  let (header, initial, initialMessages) ← Parser.parseHeader input
  let context : Parser.ParserModuleContext := {env, options := {}}
  let mut state := initial
  let mut messages := initialMessages
  let mut commands := #[]
  for _ in [:11] do
    let (cmd, next, diagnostics) := Parser.parseCommand input context state messages
    state := next
    messages := diagnostics
    commands := commands.push cmd
  return do
    unless !messages.hasErrors do throw "source parser reported an error"
    let [names, opened, scope, _, _, _, pairType, program, witnessCmd, first, second] := commands.toList
      | throw "expected the pair declaration prefix"
    unless tokens header.raw == ["import", "Noctium.Compile.Witness", "import", "Noctium.Frontend"] &&
        tokens names == ["open", "Noctium", "Noctium.Helpers"] &&
        tokens opened == ["open", "scoped", "Noctium"] do throw "unexpected source imports"
    let `(namespace $ns:ident) := scope | throw "expected a namespace"
    let `(def $programName:ident : $ty:ident := $_:term) := program
      | throw "expected a typed pair program declaration"
    unless ty.getId == `Program do throw "expected a Program"
    unless tokens pairType == helpers.1 do throw "pairType differs from the reviewed syntax"
    unless tokens program == helpers.2 do throw "pairProgram differs from the reviewed syntax"
    let `(noctium_witness_circuit $circuit:ident from $target:ident entry $exportName:str) := witnessCmd
      | throw "expected a direct witness export"
    unless target.getId == programName.getId do throw "witness export refers to another program"
    let decodeWrapper := wrapper ns.getId.toString programName.getId.toString
      exportName.getString circuit.getId.toString
    return (← decodeWrapper first, ← decodeWrapper second)

private def reviewed (pair : Fragment × Fragment) : _root_.Bool :=
  pair.1 == «witness» && pair.2 == callArguments

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let file := "contracts/WitnessSource.lean"
  let source ← IO.FS.readFile file
  let env ← getEnv
  let parseFragment := parse env file (← reviewedHelpers)
  let parsed ← IO.ofExcept (← parseFragment source)
  unless reviewed parsed do throwError "pair wrappers differ from the reviewed syntax"
  unless (interpret parsed.1 default).isSome && (interpret parsed.2 default).isSome do
    throwError "the pair source interpreter rejected a reviewed wrapper"
  let reordered := source.replace "arguments [request]" "arguments [request, expected]"
  let (_, withTwoArguments) ← IO.ofExcept (← parseFragment reordered)
  unless withTwoArguments.arguments == ["request", "expected"] do
    throwError "parser changed the call argument order"
  for (before, after) in [
      ("namespace TypedWitness", "namespace OtherWitness"),
      ("def pairProgram : Program", "def otherProgram : Program"),
      ("def pairType : Types.CompositeType", "def otherType : Types.CompositeType"),
      (".structure \"TypedWitness.Pair\"", ".structure \"TypedWitness.OtherPair\""),
      ("operation := \"noctium.pair.v1\"", "operation := \"noctium.pair.v2\""),
      (".stage \"private\" \"cache/last\"", ".stage \"private\" \"cache/other\""),
      ("        .assert (.project (.ref \"answer\") (.field \"okay\")),\n", ""),
      ("from pairProgram entry \"pair\"", "from scalarProgram entry \"pair\""),
      ("from pairProgram entry \"pair\"", "from pairProgram entry \"scalar\""),
      ("noctium_contract PairWitness where", "noctium_contract PairCallArguments where"),
      ("noctium_contract PairCallArguments where", "noctium_contract PairWitness where"),
      ("uses pairRelation where", "uses scalarRelation where"),
      ("entry claim uses pairRelation", "entry inspect uses pairRelation"),
      ("cell total : UInt 8\n  entry claim uses pairRelation",
        "cell total : UInt 16\n  entry claim uses pairRelation"),
      ("arguments [request]", "arguments [request, expected]"),
      ("arguments [request]", "arguments [expected, request]"),
      ("arguments [request]", "arguments [expected]"),
      ("arguments [request]", "arguments [request, request]"),
      ("arguments [request]", "arguments []"),
      ("uses pairRelation where", "uses pairRelation arguments [] where"),
      ("arguments [request]", "inputs [request]"),
      ("write total := cast(UInt 8, result.amount)", "write other := cast(UInt 8, result.amount)"),
      ("write total := cast(UInt 8, result.amount)", "write total := cast(UInt 8, expected)"),
      ("write total := cast(UInt 8, result.amount)", "write total := cast(UInt 16, result.amount)"),
      ("write total := cast(UInt 8, result.amount)", "write total := result.amount"),
      ("write total := cast(UInt 8, result.amount)", "require result.okay\n    write total := cast(UInt 8, result.amount)"),
      ("return amount : UInt 8 := cast(UInt 8, result.amount)", ""),
      ("return amount : UInt 8", "return other : UInt 8"),
      ("return amount : UInt 8", "return amount : UInt 16"),
      ("return amount : UInt 8 := cast(UInt 8, result.amount)",
        "return amount : UInt 8 := cast(UInt 16, result.amount)"),
      ("return amount : UInt 8 := cast(UInt 8, result.amount)",
        "return amount : UInt 8 := cast(UInt 8, expected)"),
      ("return amount : UInt 8 := cast(UInt 8, result.amount)",
        "return amount : UInt 8 := (cast(UInt 8, result.amount)") ] do
    let changed := source.replace before after
    unless changed != source do throwError "mutation missed {before}"
    if let .ok actual ← parseFragment changed then
      if reviewed actual then throwError "accepted changed source {after}"
  let mut evidence := #[]
  for root in [``exact_circuit, ``exact_declaration, ``execution, ``refusal_iff] do
    let .thmInfo info ← getConstInfo root | throwError "expected theorem {root}"
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    let proposition ← Elab.Command.liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    evidence := evidence.push (Json.mkObj [("declaration", toJson root.toString),
      ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr evidence)]).compress

end Noctium.SDKPairSourceChecks
