import Noctium.PublicCheck
import Noctium.Testing.Pair
import Noctium.Cli
import Noctium.Compiler
import Noctium.Frontend

namespace Noctium.Cli

private def proofUsage := "Usage: noctium proof scaffold <module> <Contract.operation> <policy> <functional|privacy>\n\
       noctium proof check <module> <Contract.operation> <policy> <functional|privacy> <theorem>\n\
Use fully qualified declarations from a trusted, compiled Lean module on LEAN_PATH.\n\
Scaffold writes Lean source to stdout. Check verifies one source proposition and its axioms.\n\
Example: noctium proof scaffold proofs.PrivateClaimVerification PrivateClaim.claim Noctium.PrivateClaimVerification.policy functional"

private def proofError (message : String) : IO UInt32 := do
  (← IO.getStderr).putStrLn s!"noctium: error: {message}"
  return 1

/-- The generated Lean input contains only names, an operation string and
fixed commands. Escape each segment so a Lean keyword stays an identifier. -/
private def leanIdent (name : String) : Except String String := do
  let parts := name.splitOn "."
  for part in parts do
    unless !part.isEmpty && Lean.isIdFirst part.front && part.toList.all Lean.isIdRest do
      throw "expected a qualified Lean identifier"
  return String.intercalate "." (parts.map fun part => s!"«{part}»")

private def proofSource (mod operation policy role : String) (proof : Option String) :
    Except String String := do
  unless role == "functional" || role == "privacy" do
    throw "proof role must be functional or privacy"
  let parts := operation.splitOn "."
  unless parts.length >= 2 do throw "expected Contract.operation"
  let op := parts.getLast?.getD ""
  discard (leanIdent op)
  let contract ← leanIdent (String.intercalate "." parts.dropLast)
  let policy ← leanIdent policy
  let mod ← leanIdent mod
  let candidate ← match proof with
    | none => pure ""
    | some name => pure s!" => {← leanIdent name}"
  return s!"import Noctium.Verification\nimport {mod}\n#noctium_author {mod} {role} for {policy} in {contract} {(Lean.toJson op).compress}{candidate}\n"

private def runProof (mod operation policy role : String) (proof : Option String) :
    IO UInt32 := do
  let source ← match proofSource mod operation policy role proof with
    | .ok value => pure value
    | .error message => return ← proofError message
  -- Use the caller's precompiled modules directly, including any isolated
  -- proof build. A bare executable needs Lake to locate project libraries.
  let args := #["-D", "Elab.async=false", "--stdin"]
  let child : IO.Process.SpawnArgs ←
    if (← IO.getEnv "LEAN_PATH").isSome then pure {cmd := "lean", args}
    else pure {cmd := "lake", args := #["env", "lean"] ++ args}
  let result ← try IO.Process.output child (some source)
    catch e => return ← proofError e.toString
  let out ← if result.exitCode == 0 then IO.getStdout else IO.getStderr
  out.putStr result.stdout
  (← IO.getStderr).putStr result.stderr
  return result.exitCode

def runWithProofs (args : List String) : IO UInt32 := do
  match args with
  | [] | ["-h"] | ["--help"] =>
    IO.println usage
    IO.println proofUsage
    return 0
  | ["proof", "-h"] | ["proof", "--help"]
  | ["proof", "scaffold", "-h"] | ["proof", "scaffold", "--help"]
  | ["proof", "check", "-h"] | ["proof", "check", "--help"] =>
    IO.println proofUsage
    return 0
  | ["proof", "scaffold", mod, op, policy, role] => runProof mod op policy role none
  | ["proof", "check", mod, op, policy, role, proof] => runProof mod op policy role (some proof)
  | "proof" :: _ => proofError proofUsage
  | _ => run args

end Noctium.Cli

def main (args : List String) : IO UInt32 := Noctium.Cli.runWithProofs args
