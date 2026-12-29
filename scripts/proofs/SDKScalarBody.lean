import proofs.SDKScalarBody

/-! Parse the scalarProgram literal without evaluating source commands.
The companion wrapper check validates imports, export and contract. -/
namespace SDKScalarBodyEvidence

open Noctium.SDKScalarBody

open Lean

private def operand : Syntax → Except String Operand
  | `((.uint 255 1)) => .ok .one
  | `((.ref $name:str)) => .ok (.ref name.getString)
  | _ => .error "expected a byte literal one or a reference"

private def step : Syntax → Except String Step
  | `(.stage $cap:str $key:str (.scalar (.uint 255)) $v:term) => do
      return .stage cap.getString key.getString (← operand v)
  | `(.bind $dest:str (.scalar (.uint 255)) (.witnessCall $site:str $fn:str [])) =>
      .ok (.read dest.getString site.getString fn.getString)
  | `(.bind $dest:str (.scalar (.uint 255)) (.call $fn:str [.ref $arg:str])) =>
      .ok (.call dest.getString fn.getString arg.getString)
  | `(.assert (.eq (.ref $name:str) $v:term)) => do
      return .check name.getString (← operand v)
  | `(.return (some (.witnessCall $site:str $fn:str [.ref $arg:str]))) =>
      .ok (.reply site.getString fn.getString arg.getString)
  | `(.return (some (.ref $name:str))) => .ok (.result name.getString)
  | _ => .error "unsupported scalar statement"

set_option maxRecDepth 4096 in
private def decode (source : Syntax) : Except String Body := do
  let `(def scalarProgram : Program := $body:term) := source | throw "expected scalarProgram"
  let `({witnesses := [$lookup, $cache]
         declarations := [$fetch, $claim]
         exports := [$entry]}) := body | throw "expected the scalar program literal"
  let `({name := $ln:str, operation := $lo:str, capability := $lc:str,
         parameters := [{name := $arg:str, type := .scalar (.uint 255)}],
         result := .scalar (.uint 255)}) := lookup | throw "expected a unary byte provider"
  let `({name := $cn:str, operation := $co:str, capability := $cc:str, privateKey := some $key:str,
         result := .scalar (.uint 255)}) := cache | throw "expected a private byte read"
  let `({id := ⟨0, 0⟩, name := $fn:str, parameters := [{name := $p:str, ty := .uint 255}],
         result := .scalar (.uint 255), body := [$xs,*]}) := fetch | throw "expected a unary helper"
  let `({id := ⟨0, 1⟩, name := $name:str,
         parameters := [{name := $x:str, ty := .uint 255}, {name := $seed:str, ty := .uint 255}],
         result := .scalar (.uint 255), body := [$ys,*]}) := claim | throw "expected a binary claim"
  let `({name := $spec:str, target := ⟨0, 1⟩, inputs := [
           {name := $pubName:str, ty := .uint 255, visibility := .public},
           {name := $privateName:str, ty := .uint 255, visibility := .private}]}) := entry
    | throw "expected one public and one private byte"
  return {
    lookup := (ln.getString, lo.getString, lc.getString, arg.getString)
    cache := (cn.getString, co.getString, cc.getString, key.getString)
    fetch := (fn.getString, p.getString, ← xs.getElems.toList.mapM fun x => step x.raw)
    claim := (name.getString, x.getString, seed.getString, ← ys.getElems.toList.mapM fun y => step y.raw)
    exportSpec := (spec.getString, pubName.getString, privateName.getString)
  }

private def parse (env : Environment) (file source : String) : IO (Except String Body) := do
  let input := Parser.mkInputContext source file
  let (_, state, messages) ← Parser.parseHeader input
  let context : Parser.ParserModuleContext := { env, options := {} }
  let (_, state, messages) := Parser.parseCommand input context state messages
  let (_, state, messages) := Parser.parseCommand input context state messages
  let (scope, state, messages) := Parser.parseCommand input context state messages
  let (decl, _, messages) := Parser.parseCommand input context state messages
  return do
    unless !messages.hasErrors do throw "source parser reported an error"
    let `(namespace TypedWitness) := scope | throw "expected the TypedWitness namespace"
    decode decl

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let file := "contracts/WitnessSource.lean"
  let source ← IO.FS.readFile file
  let env ← getEnv
  let parsed ← IO.ofExcept (← parse env file source)
  unless parsed = reviewed do throwError "scalarProgram differs from the reviewed body"
  for (before, after) in [
      ("{name := \"expected\", ty := .uint 255}, {name := \"seed\", ty := .uint 255}",
       "{name := \"seed\", ty := .uint 255}, {name := \"expected\", ty := .uint 255}"),
      ("(.uint 255 1),\n        .bind \"afterStage\"", "(.uint 255 0),\n        .bind \"afterStage\""),
      ("(.ref \"second\"),\n        .return", "(.ref \"first\"),\n        .return"),
      ("noctium.lookup.v1", "noctium.lookup.v2"),
      ("privateKey := some \"cache/last\"", "privateKey := some \"cache/other\""),
      (".witnessCall \"fetch-value\" \"lookup\"", ".witnessCall \"fetch-value\" \"cache\""),
      (".call \"fetch\" [.ref \"seed\"]", ".call \"fetch\" [.ref \"expected\"]"),
      (".assert (.eq (.ref \"previous\") (.uint 255 1)),", ""),
      (".return (some (.ref \"expected\"))", ".return (some (.ref \"seed\"))"),
      ("target := ⟨0, 1⟩", "target := ⟨0, 0⟩"),
      ("visibility := .private", "visibility := .public")] do
    let changed := source.replace before after
    unless changed != source do throwError "mutation missed {before}"
    if let .ok actual ← parse env file changed then
      if actual = reviewed then throwError "accepted changed scalarProgram for {before}"
  let mut evidence := #[]
  for root in [``exact_program, ``exact_schedule, ``success_iff, ``refusal_iff] do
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

end SDKScalarBodyEvidence
