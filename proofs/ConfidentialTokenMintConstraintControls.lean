import proofs.ConfidentialTokenMintSourceInputs
import proofs.ConfidentialTokenMintCandidate

namespace OpenZeppelinPort.ConfidentialTokenMintConstraintControls

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintNativeMeaning ConfidentialTokenMintRelation ConfidentialTokenMintCandidate
open ConfidentialTokenMintRunExamples ConfidentialTokenMintSupply ConfidentialTokenMintSourceInputs
open ConfidentialTokenMintAssignment (validAssignment)

/-- Change only the selected credit-domain response of the cap test oracle.
Byte 39 is the eighth byte of the domain, immediately after the 32-byte seed. -/
private def zeroDomain (tag : Nat) : EvalContext :=
  { testContext with persistentHash32 := fun bs =>
      if bs.length == 128 && bs[39]? == some tag then .ok (List.replicate 32 0)
      else testContext.persistentHash32 bs }

/-- Rebuild every native wire and the nine source inputs from the same tapes.
Require the exact native assertion to fail alone and the source evaluator to
reject at its constraints. -/
private def compareCase (p : MintProgram) (label : String) (ctx : EvalContext)
    (args : List Scalar) (expected : List (Row × Nat)) : IO Unit := do
  let w := construct ctx p args capStreams
  let groups := p.rows.filterMap (impactFields w.native)
  let accepted := validAssignment ctx (fun _ => zero) p w args capStreams groups
  let failures := p.rows.zipIdx.filter fun (row, _) => !decide (Holds ctx (fun _ => zero) w row)
  unless accepted == expected.isEmpty && failures == expected do
    throw (IO.userError s!"{label} failed unexpected mint rows {failures.map Prod.snd}")
  let some source := reconstruct args capStreams | throw (IO.userError "missing source inputs")
  unless source == environment w capStreams do throw (IO.userError "incorrect source projection")
  match mintEntry.circuit.run ctx source, expected with
  | .ok outputs, [] =>
    unless outputs == expectedOutputs do throw (IO.userError "unexpected source circuit output")
  | .error "circuit constraint failed", _ :: _ => pure ()
  | _, _ => throw (IO.userError s!"unexpected source outcome for {label}")

def run (zkirPath : System.FilePath) : IO Unit := do
  let raw ← IO.ofExcept (ArtifactBytes.parse (← IO.FS.readBinFile zkirPath).data.toList)
  let p ← IO.ofExcept (decode raw)
  compareCase p "cap" testContext capArguments []
  compareCase p "zero recipient" testContext [zero, zero, one]
    [(.scalar (.assert (.reference "%v94")), 172)]
  compareCase p "zero balance mask" (zeroDomain 98) capArguments
    [(.scalar (.assert (.reference "%v85")), 161)]
  compareCase p "zero memo mask" (zeroDomain 109) capArguments
    [(.scalar (.assert (.reference "%v89")), 166)]
  IO.println "Mint source constraints matched native acceptance and rejections at rows 172, 161, 166."

end OpenZeppelinPort.ConfidentialTokenMintConstraintControls
