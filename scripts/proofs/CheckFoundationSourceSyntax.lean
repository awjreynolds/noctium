import Noctium.Frontend
import scripts.proofs.FoundationSourceSyntax

/-! Parse the two Foundation fixtures without evaluating their commands. -/
namespace FoundationSourceSyntax

open Lean Noctium
open scoped Noctium

private def readType : TSyntax `nltype → Except String TypeSyntax
  | `(nltype| Native) => pure .native
  | `(nltype| Bool) => pure .bool
  | `(nltype| UInt $bits:num) => pure (.uint bits.getNat)
  | `(nltype| UIntRange $exclusive:num) => pure (.uintRange exclusive.getNat)
  | _ => throw "unexpected source type"

private def readExpression : Nat → TSyntax `nlexpr → Except String Expression
  | 0, _ => throw "source expression exceeds the supported depth"
  | depth + 1, source => do
    match source with
    | `(nlexpr| $id:ident) => pure (.reference id.getId)
    | `(nlexpr| $n:num) => pure (.number n.getNat)
    | `(nlexpr| true) => pure .trueLiteral
    | `(nlexpr| add($a, $b)) => pure (.add (← readExpression depth a) (← readExpression depth b))
    | `(nlexpr| eq($a, $b)) => pure (.equal (← readExpression depth a) (← readExpression depth b))
    | `(nlexpr| select($c, $a, $b)) =>
      pure (.select (← readExpression depth c) (← readExpression depth a) (← readExpression depth b))
    | `(nlexpr| poseidon2($domain:num, $a, $b)) =>
      pure (.poseidon domain.getNat (← readExpression depth a) (← readExpression depth b))
    | _ => throw "unexpected source expression"

private def readCircuitStatement : TSyntax `nlcstmt → Except String CircuitStatement
  | `(nlcstmt| public $id:ident : $ty:nltype) => return .input Bool.true id.getId (← readType ty)
  | `(nlcstmt| private $id:ident : $ty:nltype) => return .input Bool.false id.getId (← readType ty)
  | `(nlcstmt| let $id:ident : $ty:nltype := $value:nlexpr) =>
    return .binding id.getId (← readType ty) (← readExpression 16 value)
  | `(nlcstmt| assert $condition:nlexpr, $_:str) => return .assertion (← readExpression 16 condition)
  | `(nlcstmt| output $id:ident : $ty:nltype := $value:nlexpr) =>
    return .result id.getId (← readType ty) (← readExpression 16 value)
  | _ => throw "unexpected circuit statement"

private def readStateField : TSyntax `nlstate → Except String StateField
  | `(nlstate| cell $id:ident : $ty:nltype) => return .cell id.getId (← readType ty)
  | `(nlstate| map $id:ident : $key:nltype => $value:nltype) =>
    return .map id.getId (← readType key) (← readType value)
  | `(nlstate| constructor($r:ident : Native, $c:ident : Native) where
      initialize $a:ident := $x:ident
      initialize $b:ident := $y:ident end) =>
    if [r, c, a, x, b, y].map (·.getId) == [`root, `campaign, `acceptedRoot, `root, `campaignId, `campaign]
    then pure .claimConstructor else throw "unexpected claim initializer"
  | _ => throw "unexpected state declaration"

private def readLedgerEffect (statement : TSyntax `nlstatement) : Except String LedgerEffect := do
  let `(nlstatement| $effect:nleffect) := statement | throw "unexpected entry body"
  match effect with
  | `(nleffect| read $field:ident as $destination:ident) => pure (.read field.getId destination.getId)
  | `(nleffect| assert $condition:nlexpr, $_:str) => return .require (← readExpression 16 condition)
  | `(nleffect| write $field:ident := $value:nlexpr) =>
    return .write field.getId (← readExpression 16 value)
  | `(nleffect| assert missing($field:ident [ $key:nlexpr ]), $_:str) => return .absent field.getId (← readExpression 16 key)
  | `(nleffect| insert $field:ident [ $key:nlexpr ] := $value:nlexpr) =>
    return .insert field.getId (← readExpression 16 key) (← readExpression 16 value)
  | _ => throw "unexpected ledger effect"

def decode (circuit contract : Syntax) : Except String Program := do
  let `(noctium_circuit $circuitName:ident where $statements:nlcstmt* end) := circuit
    | throw "expected one Noctium circuit"
  let `(noctium_contract $contractName:ident where $fields:nlstate* $entries:nlentry* end) := contract
    | throw "expected one Noctium contract"
  let [operation] := entries.toList | throw "expected one entrypoint"
  let `(nlentry| entry $entryName:ident uses $entryCircuit:ident where
      $effects:nlstatement* $returns:nlreturn* end) := operation
    | throw "unexpected entrypoint shape"
  unless returns.isEmpty do throw "unexpected entrypoint returns"
  return {
    circuitName := circuitName.getId
    statements := ← statements.toList.mapM readCircuitStatement
    contractName := contractName.getId
    fields := ← fields.toList.mapM readStateField
    entryName := entryName.getId
    entryCircuit := entryCircuit.getId
    effects := ← effects.toList.mapM readLedgerEffect
  }

private partial def tokens : Syntax → List String
  | .atom _ value => [value]
  | .ident _ raw _ _ => [raw.toString]
  | .node _ _ children => children.toList.flatMap tokens
  | .missing => []

/-- The environment must have the Noctium scope active. Check all module
commands without evaluating the input's imports or scope command. -/
def parseSource (env : Environment) (file source : String) : IO (Except String Program) := do
  let input := Parser.mkInputContext source file
  let (header, state, messages) ← Parser.parseHeader input
  let context : Parser.ParserModuleContext := { env, options := {} }
  let (scope, state, messages) := Parser.parseCommand input context state messages
  let (circuit, state, messages) := Parser.parseCommand input context state messages
  let (contract, state, messages) := Parser.parseCommand input context state messages
  let (ending, _, messages) := Parser.parseCommand input context state messages
  return do
    unless !messages.hasErrors do throw "source parser reported an error"
    unless tokens header.raw == ["import", "Noctium.Frontend"] do throw "unexpected module header"
    unless tokens scope == ["open", "scoped", "Noctium"] do throw "unexpected scope command"
    unless ending.getKind == ``Lean.Parser.Command.eoi do throw "unexpected trailing command"
    decode circuit contract

def checkSource (env : Environment) (file source : String) (reviewed : Program) : IO Unit := do
  let actual ← IO.ofExcept (← parseSource env file source)
  unless actual == reviewed do
    throw (IO.userError "parsed source differs from reviewed source structure")

private def expectRejected (env : Environment) (file source mutant : String)
    (reviewed : Program) (expected : String) : IO Unit := do
  unless mutant != source do throw (IO.userError "source mutation did not change the input")
  let failure ← try
    checkSource env file mutant reviewed
    pure none
  catch error =>
    pure (some error.toString)
  unless failure == some expected do
    throw (IO.userError s!"source mutation expected {expected}, got {failure}")

run_cmd do
  let env ← getEnv
  let boundedFile := "examples/BoundedScalars.lean"
  let bounded ← IO.FS.readFile boundedFile
  checkSource env boundedFile bounded boundedScalars
  expectRejected env boundedFile bounded
    (bounded.replace "private left : UInt 8\n  private right : UInt 8"
      "private right : UInt 8\n  private left : UInt 8")
    boundedScalars "parsed source differs from reviewed source structure"
  expectRejected env boundedFile bounded (bounded.replace "add(left, right)" "mul(left, right)")
    boundedScalars "unexpected source expression"
  expectRejected env boundedFile bounded (bounded ++ "\ndef unexpected : Nat := 0\n")
    boundedScalars "unexpected trailing command"

  let claimFile := "examples/PrivateClaim.lean"
  let claim ← IO.FS.readFile claimFile
  checkSource env claimFile claim privateClaim
  expectRejected env claimFile claim (claim.replace "initialize campaignId := campaign"
    "initialize campaignId := root") privateClaim "unexpected claim initializer"
  expectRejected env claimFile claim
    (claim.replace "assert missing(spent[nullifier]), \"nullifier already spent\"\n    insert spent[nullifier] := true"
      "insert spent[nullifier] := true\n    assert missing(spent[nullifier]), \"nullifier already spent\"")
    privateClaim "parsed source differs from reviewed source structure"
  expectRejected env claimFile claim
    (claim.replace "insert spent[nullifier] := true"
      "insert spent[nullifier] := true\n    return nullifier")
    privateClaim "unexpected entrypoint returns"
  expectRejected env claimFile claim (claim ++ "\ndef broken :\n")
    privateClaim "source parser reported an error"
  logInfo "Checked BoundedScalars and PrivateClaim source syntax and seven rejection controls."

end FoundationSourceSyntax
