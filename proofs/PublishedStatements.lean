import proofs.StatementFingerprint
import Noctium.Passes
import Noctium.Verification.ShippedCertificate
import proofs.EffectCallExact
import proofs.HelperCalls
import proofs.ConfidentialTokenNativeExact

open Lean

set_option maxRecDepth 8192 in
run_cmd do
  let driver := "scripts/proofs/published-statements.py"
  let published ← IO.Process.run { cmd := "python3", args := #[driver, "--names"] }
  let env ← getEnv
  let mut names := []
  for row in published.trimAscii.toString.splitOn "\n" do
    let [mod, short] := row.splitOn " " | throwError "unsupported link {row}"
    let some idx := env.getModuleIdx? mod.toName | throwError "missing module for {row}"
    let matchesName := env.header.moduleData[idx.toNat]!.constNames.filter fun n =>
      n.components.getLast?.any (· == short.toName) && (env.find? n).any (fun c => c matches .thmInfo _)
    let #[name] := matchesName | throwError "{mod} does not declare a unique theorem {short}"
    names := name.toString :: names
  let resolved := names.eraseDups.mergeSort
  let result ← Elab.Command.liftTermElabM <| PublishedStatements.manifest resolved
  let text := result.pretty 100 ++ "\n"
  if let some path ← IO.getEnv "NOCTIUM_PUBLISHED_STATEMENTS" then
    IO.FS.writeFile path text
  else
    IO.FS.withTempFile fun handle file => do
      handle.putStr text
      handle.flush
      let check ← IO.Process.output { cmd := "python3", args := #[driver, "--compare", file.toString] }
      unless check.exitCode == 0 do throwError "{check.stderr}"
