import Noctium.Frontend
import proofs.SDKCallerSource

/-! Parse the prefix of WitnessSource through PairCaller without elaborating fixture commands. -/
namespace Noctium.SDKCallerSource

open Lean
open scoped Noctium

private partial def tokens : Syntax → List String
  | .atom _ value => [value]
  | .ident _ raw _ _ => [raw.toString]
  | .node _ _ children => children.toList.flatMap tokens
  | .missing => []

private def decode (scope circuit contract : Syntax) : Except String Fragment := do
  let `(namespace $ns:ident) := scope | throw "expected a namespace"
  let `(noctium_circuit $circuitName:ident where $declarations:nlcstmt* end) := circuit
    | throw "expected a circuit declaration"
  let [first, second, third, fourth] := declarations.toList
    | throw "expected four circuit inputs"
  let `(nlcstmt| private $opening:ident : Native) := first | throw "expected a private Native opening"
  let `(nlcstmt| private $amount:ident : UInt 8) := second | throw "expected a private UInt 8 amount"
  let `(nlcstmt| private $okay:ident : Bool) := third | throw "expected a private Bool flag"
  let `(nlcstmt| private $expected:ident : UInt 8) := fourth | throw "expected a private UInt 8 return input"

  let `(noctium_contract $name:ident where $states:nlstate* $entries:nlentry* end) := contract
    | throw "expected a contract declaration"
  let [field, ctor] := states.toList | throw "expected one cell and its constructor"
  let `(nlstate| cell $route:ident : Bytes32) := field | throw "expected a Bytes32 route cell"
  let `(nlstate| constructor($arg:ident : Bytes32) where initialize $dest:ident := $src:ident end) := ctor
    | throw "expected a route constructor"
  unless [arg, dest, src].all (·.getId == route.getId) do throw "wrong route initializer"
  let [operation] := entries.toList | throw "expected one entrypoint"
  let `(nlentry| entry $entryName:ident uses $usesCircuit:ident where
      $body:nlstatement* $returns:nlreturn* end) := operation | throw "expected a circuit entrypoint"
  unless returns.isEmpty do throw "unexpected caller return"
  let [routeStatement, claimStatement] := body.toList | throw "expected a route read followed by a call claim"
  let `(nlstatement| read $path:nlpath as $binding:ident) := routeStatement | throw "expected a route read"
  let `(nlpath| $readCell:ident) := path | throw "expected an unindexed route cell"
  let `(nlstatement| claimContractCall($address:nlexpr, $payload:nlexpr)) := claimStatement
    | throw "expected a call claim"
  let `(nlexpr| $target:ident) := address | throw "expected a route reference"
  let `(nlexpr| disclose(callCommitment($callee:ident, $selector:str, $openingExpr,
      [$args,*], [$outputs,*]))) := payload | throw "expected a disclosed callee commitment"
  let `(nlexpr| $openingRef:ident) := openingExpr | throw "expected an opening reference"
  let [arg] := args.getElems.toList | throw "expected one aggregate argument"
  let `(nlcallvalue| $requestLabel:ident := fields($fields,*)) := arg
    | throw "expected named request fields"
  let [amountExpr, okayExpr] := fields.getElems.toList | throw "expected two request fields"
  let `(nlexpr| $amountRef:ident) := amountExpr | throw "expected an amount reference"
  let `(nlexpr| $okayRef:ident) := okayExpr | throw "expected a flag reference"
  let [calleeReturn] := outputs.getElems.toList | throw "expected one committed callee return"
  let `(nlcallvalue| $expectedExpr:nlexpr) := calleeReturn | throw "expected a scalar callee return"
  let `(nlexpr| $expectedRef:ident) := expectedExpr | throw "expected a return input reference"

  return ⟨ns.getId.toString, circuitName.getId.toString, opening.getId.toString,
    amount.getId.toString, okay.getId.toString, expected.getId.toString, name.getId.toString,
    route.getId.toString, entryName.getId.toString, usesCircuit.getId.toString,
    readCell.getId.toString, binding.getId.toString, target.getId.toString, callee.getId.toString,
    selector.getString, openingRef.getId.toString, requestLabel.getId.toString,
    amountRef.getId.toString, okayRef.getId.toString, expectedRef.getId.toString⟩

private def prefixDeclaration : Syntax → _root_.Bool
  | `(def $_:ident : $_:term := $_:term) => _root_.Bool.true
  | `(noctium_witness_circuit $_:ident from $_:ident entry $_:str) => _root_.Bool.true
  | `(noctium_contract $_:ident where $_:nlstate* $_:nlentry* end) => _root_.Bool.true
  | _ => _root_.Bool.false

private def parse (env : Environment) (file source : String) : IO (Except String Fragment) := do
  let input := Parser.mkInputContext source file
  let (header, state, messages) ← Parser.parseHeader input
  let context : Parser.ParserModuleContext := { env, options := {} }
  let (names, state, messages) := Parser.parseCommand input context state messages
  let (opened, state, messages) := Parser.parseCommand input context state messages
  let (scope, state, messages) := Parser.parseCommand input context state messages
  unless tokens header.raw == ["import", "Noctium.Compile.Witness", "import", "Noctium.Frontend"] &&
      tokens names == ["open", "Noctium", "Noctium.Helpers"] &&
      tokens opened == ["open", "scoped", "Noctium"] do
    return .error "unexpected source imports"
  let mut state := state
  let mut messages := messages
  repeat
    let (command, next, reported) := Parser.parseCommand input context state messages
    if reported.hasErrors then return .error "source parser reported an error"
    if let `(noctium_circuit $_:ident where $_:nlcstmt* end) := command then
      let (contract, _, reported) := Parser.parseCommand input context next reported
      if reported.hasErrors then return .error "source parser reported an error"
      return decode scope command contract
    unless prefixDeclaration command do return .error "unexpected command before the caller circuit"
    state := next
    messages := reported

private def check (env : Environment) (file source : String) : IO (Except String Unit) := do
  let parsed ← parse env file source
  return do
    unless (← parsed) == reviewed do throw "caller differs from the reviewed syntax"

run_cmd do
  let file := "contracts/WitnessSource.lean"
  let source ← IO.FS.readFile file
  let env ← getEnv
  IO.ofExcept (← check env file source)
  let reformatted := source.replace "read route as target" "read  route /- route cell -/ as target"
  IO.ofExcept (← check env file reformatted)
  let mismatch := "caller differs from the reviewed syntax"
  let changes := [
    ("namespace TypedWitness", "namespace OtherWitness", mismatch),
    ("private opening : Native", "private opening : UInt 8", "expected a private Native opening"),
    ("private requestAmount : UInt 8", "public requestAmount : UInt 8", "expected a private UInt 8 amount"),
    ("private requestOkay : Bool", "private requestOkay : UInt 8", "expected a private Bool flag"),
    ("private expected : UInt 8", "private expected : UInt 16", "expected a private UInt 8 return input"),
    ("cell route : Bytes32", "cell route : Bytes 32", "expected a Bytes32 route cell"),
    ("initialize route := route", "initialize route := other", "wrong route initializer"),
    ("uses pairClaimInputs where", "uses pairRelation where", mismatch),
    ("read route as target", "read other as target", mismatch),
    ("claimContractCall(target,", "claimContractCall(other,", mismatch),
    ("callCommitment(PairCallArguments,", "callCommitment(PairWitness,", mismatch),
    ("PairCallArguments, \"claim\", opening", "PairCallArguments, \"forward\", opening", mismatch),
    ("PairCallArguments, \"claim\", opening", "PairCallArguments, \"claim\", expected", mismatch),
    ("[request := fields", "[other := fields", mismatch),
    ("fields(requestAmount, requestOkay)", "fields(requestOkay, requestAmount)", mismatch),
    ("fields(requestAmount, requestOkay)", "fields(requestAmount)", "expected two request fields"),
    ("], [expected])))", "], [requestAmount])))", mismatch),
    ("], [expected])))", "], [])))", "expected one committed callee return"),
    ("], [expected])))", "], [expected])))\n    return expected", "unexpected caller return")]
  for (before, after, reason) in changes do
    let changed := source.replace before after
    unless changed != source do throwError "mutation missed {before}"
    match ← check env file changed with
    | .ok () => throwError "accepted changed caller source {after}"
    | .error actual =>
      unless actual == reason do throwError "mutation of {before} reported '{actual}' instead of '{reason}'"
  IO.println s!"PairCaller source matched the reviewed private circuit and wrapper. Rejected {changes.length} source mutations."

end Noctium.SDKCallerSource
