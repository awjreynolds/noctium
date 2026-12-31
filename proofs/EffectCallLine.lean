import proofs.EffectCallBuild

/-! The lines of `noctium test` about the circuit of each entry. -/
namespace Noctium.EffectCall.Reason

open Lean Verification

/-- Returns the statement with the one time test that this part of the source calls first. -/
def writtenTest (source statement : String) : String :=
  [Bool.true, Bool.false].foldl choose statement
where
  position (word : String) : Nat := ((source.splitOn (word ++ "(")).headD "").length
  choose (statement : String) (before : _root_.Bool) : String :=
    let (test, opposite) := timeTests before
    match statement.splitOn s!" or {opposite}(" with
    | [first, second] =>
      if !first.startsWith test || position test == position opposite then statement
      else if position test < position opposite then first else s!"{opposite}({second}"
    | _ => statement

/-- Returns the source text from the place of a reason, or no text without a readable file. -/
def sourceFrom (span : SourceSpan) : IO String := do
  let text ← try IO.FS.readFile span.file catch _ => return ""
  let lines := (text.splitOn "\n").drop (span.line - 1)
  return "\n".intercalate (((lines.headD "").drop (span.column - 1)).toString :: lines.drop 1)

/-- Returns whether the files of an entry match it in our model, or why not. -/
def verdict (built : Built) : IO String := do
  let {declared, call, circuit, plan, fields} := built
  if declared.migration then return "no. Not compared: the comparison does not know migrations"
  let {contract, ..} := declared
  match compare declared.name contract.constructor contract.state call circuit plan fields with
  | [] => return if call.effects.any readsTime then s!"{scope}, if {premise}" else scope
  | reason :: more =>
    let statement := writtenTest (← sourceFrom reason.span) reason.statement
    let rest := if more.isEmpty then "" else s!" (and {more.length} more)"
    return s!"no. {({reason with statement} : Reason).text}{rest}"
where
  scope := "yes, in our model of Midnight, for this entry and this circuit file"
  premise := "Midnight gives the block time in Unix seconds at the place that our model assumes"

/-- Prints one line for each entry of the source, with the same reason for files of another build. -/
def printLines (directory : String) (source : Declarations) : IO Unit := do
  let put (declared : Declared) (call : Entrypoint) (answer : String) : IO Unit :=
    IO.println s!"{declared.entry call}: circuit compared with contract: {answer}"
  match ← (sameBuild directory source).run with
  | .ok found => for built in found do put built.declared built.call (← verdict built)
  | .error reason =>
    for declared in source.contracts do
      for call in declared.contract.entrypoints do put declared call s!"no. Not compared: {reason}"

open Elab Command in
elab "#compare_circuits " directory:str part:(inModule)? : command => do
  elabCommand (← `(#eval printLines $directory $(← declarations part)))

end Noctium.EffectCall.Reason
