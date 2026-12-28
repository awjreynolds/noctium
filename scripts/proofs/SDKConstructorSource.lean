import Noctium.Frontend
import proofs.SDKConstructorSource

/-! Parse the complete ConstructorPreflight fixture without elaborating its commands.
The verification environment supplies the grammar. The token comparison ignores comments and whitespace between tokens. -/
namespace Noctium.SDKConstructorSource

open Lean
open scoped Noctium

private partial def tokens : Syntax → List String
  | .atom _ value => [value]
  | .ident _ raw _ _ => [raw.toString]
  | .node _ _ children => children.toList.flatMap tokens
  | .missing => []

private def checkShape (circuit contract : Syntax) : Except String Unit := do
  let `(noctium_circuit $_:ident where $statements:nlcstmt* end) := circuit
    | throw "expected one Noctium circuit"
  let [input, assertion] := statements.toList | throw "expected two circuit statements"
  let `(nlcstmt| public $_:ident : $_:nltype) := input | throw "expected one public circuit input"
  let `(nlcstmt| assert $_:nlexpr, $_:str) := assertion | throw "expected one circuit assertion"
  let `(noctium_contract $_:ident where $states:nlstate* $entries:nlentry* end) := contract
    | throw "expected one Noctium contract"
  let [sealedCell, flag, initializer] := states.toList | throw "expected two cells and a constructor"
  let `(nlstate| sealed cell $_:ident : $_:nltype) := sealedCell | throw "expected a sealed cell"
  let `(nlstate| cell $_:ident : $_:nltype) := flag | throw "expected an open cell"
  let `(nlstate| constructor($args:nlconstructorparam,*) where $inits:nlconstructorinit* end) := initializer
    | throw "expected an inline constructor"
  let [arg] := args.getElems.toList | throw "expected one constructor argument"
  let `(nlconstructorparam| $_:ident : $_:nltype) := arg | throw "expected a scalar constructor argument"
  let [seed, spent] := inits.toList | throw "expected two constructor initializations"
  let `(nlconstructorinit| initialize $_:ident := $_:nlexpr) := seed | throw "expected an expression initializer"
  let `(nlconstructorinit| initialize $_:ident := $_:nlexpr) := spent | throw "expected an expression initializer"
  let [operation] := entries.toList | throw "expected one entrypoint"
  let `(nlentry| entry $_:ident uses $_:ident where $body:nlstatement* $returns:nlreturn* end) := operation
    | throw "expected a circuit entrypoint"
  let [readSeed, readSpent, guard, effect] := body.toList | throw "expected four entrypoint statements"
  let `(nlstatement| read $_:nlpath as $_:ident) := readSeed | throw "expected a cell read"
  let `(nlstatement| read $_:nlpath as $_:ident) := readSpent | throw "expected a cell read"
  let `(nlstatement| assert $_:nlexpr, $_:str) := guard | throw "expected a guard before the write"
  let `(nlstatement| write $_:ident := $_:nlexpr) := effect | throw "expected a cell write"
  let [result] := returns.toList | throw "expected one public return"
  let `(nlreturn| return $_:ident : $_:nltype := $_:nlexpr) := result | throw "expected a typed public return"
  pure ()

private def checkSource (env : Environment) (file source : String) : IO (Except String Unit) := do
  let input := Parser.mkInputContext source file
  let (header, state, messages) ← Parser.parseHeader input
  let context : Parser.ParserModuleContext := { env, options := {} }
  let (scope, state, messages) := Parser.parseCommand input context state messages
  let (names, state, messages) := Parser.parseCommand input context state messages
  let (circuit, state, messages) := Parser.parseCommand input context state messages
  let (contract, state, messages) := Parser.parseCommand input context state messages
  let (ending, _, messages) := Parser.parseCommand input context state messages
  return do
    unless !messages.hasErrors do throw "source parser reported an error"
    unless tokens header.raw == ["import", "Noctium.Frontend"] do throw "unexpected module header"
    unless scope.getKind == ``Lean.Parser.Command.open && tokens scope == ["open", "scoped", "Noctium"] do
      throw "unexpected scope command"
    unless names.getKind == ``Lean.Parser.Command.open && tokens names == ["open", "Noctium"] do
      throw "unexpected open command"
    unless ending.getKind == ``Lean.Parser.Command.eoi do throw "unexpected trailing command"
    checkShape circuit contract
    unless tokens circuit ++ tokens contract == reviewedTokens do
      throw "parsed circuit and contract differ from reviewed tokens"

run_cmd do
  let file := "contracts/ConstructorPreflight.lean"
  let source ← IO.FS.readFile file
  let env ← getEnv
  IO.ofExcept (← checkSource env file source)
  let reformatted := source.replace "read spent as wasSpent" "read  spent  as  wasSpent"
  IO.ofExcept (← checkSource env file ("-- Fixture comment\n" ++ reformatted ++ "\n/- Trailing comment -/\n"))
  let tokenMismatch := "parsed circuit and contract differ from reviewed tokens"
  let mutations := [
    ("import Noctium.Frontend", "import Noctium.Frontend\nimport Lean", "unexpected module header"),
    ("open scoped Noctium\nopen Noctium", "open Noctium\nopen scoped Noctium", "unexpected scope command"),
    ("open Noctium\n\n", "open Noctium Lean\n\n", "unexpected open command"),
    ("public allowCall", "private allowCall", "expected one public circuit input"),
    ("assert eq(allowCall, true)", "assert eq(allowCall, false)", tokenMismatch),
    ("sealed cell initialAmount", "cell initialAmount", "expected a sealed cell"),
    ("initialAmount : UInt 16", "initialAmount : UInt 8", tokenMismatch),
    ("constructor(seedValue : UInt 16)", "constructor(seedValue : UInt 8)", tokenMismatch),
    ("constructor(seedValue : UInt 16)", "constructor(seedValue : UInt 16, extra : Bool)",
      "expected one constructor argument"),
    ("disclose(seedValue)", "seedValue", tokenMismatch),
    ("initialize initialAmount := disclose(seedValue)\n    initialize spent := false",
      "initialize spent := false\n    initialize initialAmount := disclose(seedValue)", tokenMismatch),
    ("initialize spent := false", "initialize spent := true", tokenMismatch),
    ("entry inspect uses constructorPreflightInputs", "entry inspect uses otherInputs", tokenMismatch),
    ("read initialAmount as observedAmount", "read initialAmount as otherAmount", tokenMismatch),
    ("assert eq(wasSpent, false), \"wasSpent must be false\"", "assert eq(wasSpent, true), \"wasSpent must be false\"", tokenMismatch),
    ("assert eq(wasSpent, false), \"wasSpent must be false\"\n    write spent := true",
      "write spent := true\n    assert eq(wasSpent, false), \"wasSpent must be false\"", "expected a guard before the write"),
    ("write spent := true", "write spent := false", tokenMismatch),
    ("return amountResult : UInt 16 := observedAmount", "return amountResult : UInt 8 := observedAmount", tokenMismatch),
    ("return amountResult : UInt 16 := observedAmount", "return amountResult : UInt 16 := 0", tokenMismatch),
    (source, source ++ "\ndef unexpected : Nat := 0\n", "unexpected trailing command"),
    (source, source ++ "\ndef broken :\n", "source parser reported an error")]
  for (before, after, expected) in mutations do
    let label := if before == source then "trailing command" else before
    let changed := source.replace before after
    unless changed != source do throwError "source mutation missed {label}"
    match ← checkSource env file changed with
    | .ok () => throwError "accepted mutation of {label}"
    | .error actual =>
      unless actual == expected do throwError "mutation of {label} reported '{actual}' instead of '{expected}'"
  logInfo m!"Checked ConstructorPreflight source syntax and {mutations.length} rejection controls."

end Noctium.SDKConstructorSource
