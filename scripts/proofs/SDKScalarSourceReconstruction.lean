import proofs.SDKScalarSourceReconstruction

/-! Read the prefix of contracts/WitnessSource.lean through ScalarWitness.
The parser never executes file commands. SDKScalarElaboration checks the
typed helper bodies separately. Other contracts in the file are out of scope. -/
namespace Noctium.SDKScalarSourceReconstruction

open Lean
open scoped Noctium

private partial def tokens : Syntax → List String
  | .atom _ value => [value]
  | .ident _ raw _ _ => [raw.toString]
  | .node _ _ children => children.toList.flatMap tokens
  | .missing => []

private def decode (scope source witnessCmd contract : Syntax) : Except String Fragment := do
  let `(namespace $ns:ident) := scope | throw "expected a namespace"
  let `(def $program:ident : $ty:ident := $_:term) := source
    | throw "expected a typed program declaration"
  unless ty.getId == `Program do throw "expected a Program"
  let `(noctium_witness_circuit $relation:ident from $target:ident entry $exportName:str) := witnessCmd
    | throw "expected a direct witness export"
  unless target.getId == program.getId do throw "witness export refers to another program"
  let `(noctium_contract $name:ident where $states:nlstate* $entries:nlentry* end) := contract
    | throw "expected a contract"
  let [field] := states.toList | throw "expected one cell"
  let `(nlstate| cell $fieldName:ident : UInt $bits:num) := field | throw "expected a UInt cell"
  let [op] := entries.toList | throw "expected one entrypoint"
  let `(nlentry| entry $id:ident uses $relationRef:ident where
      $body:nlstatement* $returns:nlreturn* end) := op | throw "expected a circuit entrypoint"
  unless returns.isEmpty do throw "unexpected public return"
  let [statement] := body.toList | throw "expected one write"
  let `(nlstatement| $effect:nleffect) := statement | throw "expected a ledger effect"
  let `(nleffect| write $dest:ident := $value:ident) := effect | throw "expected a reference write"
  return ⟨ns.getId.toString, program.getId.toString, exportName.getString,
    relation.getId.toString, name.getId.toString, fieldName.getId.toString, bits.getNat,
    id.getId.toString, relationRef.getId.toString, dest.getId.toString, value.getId.toString⟩

private def parse (env : Environment) (file source : String) : IO (Except String Fragment) := do
  let input := Parser.mkInputContext source file
  let (header, state, messages) ← Parser.parseHeader input
  let context : Parser.ParserModuleContext := { env, options := {} }
  let (names, state, messages) := Parser.parseCommand input context state messages
  let (opened, state, messages) := Parser.parseCommand input context state messages
  let (scope, state, messages) := Parser.parseCommand input context state messages
  let (program, state, messages) := Parser.parseCommand input context state messages
  let (witnessCmd, state, messages) := Parser.parseCommand input context state messages
  let (contract, _, messages) := Parser.parseCommand input context state messages
  return do
    unless !messages.hasErrors do throw "source parser reported an error"
    unless tokens header.raw == ["import", "Noctium.Compile.Witness", "import", "Noctium.Frontend"] &&
        tokens names == ["open", "Noctium", "Noctium.Helpers"] &&
        tokens opened == ["open", "scoped", "Noctium"] do throw "unexpected source imports"
    decode scope program witnessCmd contract

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let file := "contracts/WitnessSource.lean"
  let source ← IO.FS.readFile file
  let env ← getEnv
  let parsed ← IO.ofExcept (← parse env file source)
  unless parsed == reviewed do throwError "ScalarWitness differs from the reviewed syntax"
  for (before, after) in [
      ("from scalarProgram entry", "from pairProgram entry"),
      ("entry \"scalar\"", "entry \"pair\""),
      ("cell total : UInt 8", "cell total : UInt 16"),
      ("entry claim uses scalarRelation", "entry inspect uses scalarRelation"),
      ("uses scalarRelation where", "uses pairRelation where"),
      ("write total := result", "write other := result"),
      ("write total := result", "write total := expected"),
      ("write total := result", "write total := result\n    write total := result"),
      ("write total := result", "write total := result\n    return result")] do
    let changed := source.replace before after
    unless changed != source do throwError "mutation missed {before}"
    if let .ok actual ← parse env file changed then
      if actual == reviewed then throwError "accepted changed source {after}"
  let mut evidence := #[]
  for root in [``exact_declaration, ``execution, ``success_iff, ``refusal_iff, ``crossed_entry] do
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

end Noctium.SDKScalarSourceReconstruction
