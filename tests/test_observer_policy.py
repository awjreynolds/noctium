#!/usr/bin/env python3
"""Run after the observer build with its OLEANS directory and REPORT path.

python3 -B tests/test_observer_policy.py "$scratch/oleans" "$scratch/report.json"

The imported Lean modules must come from the trusted local build. These
execution controls complement the separate kernel audit of the pinned report.
"""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "scripts/proofs"
MINT = runpy.run_path(str(PROOFS / "check-confidential-token-mint.py"))
OBSERVER = runpy.run_path(str(PROOFS / "check-observer-export.py"))

DRIVER = r"""
import proofs.ObserverPolicy
import Noctium.Backend.Zkir

open OpenZeppelinPort Noctium Noctium.Backend
open ConfidentialTokenMintPairExamples
open ConfidentialTokenMintRelease (Release allowed activity recover sourceActivity)

private def guards (path original : String) (mutants : List String) : IO Unit := do
  let .ok (_, program) := Zkir.lowerPrunedEntrypoint ConfidentialToken.state
    (Passes.pruneEntrypoint ConfidentialTokenMintSupply.mintEntry) .rangeAndAssertions
    | throw (IO.userError "mint lowering failed")
  let bytes := (program.pretty ++ "\n").toUTF8
  IO.FS.writeBinFile path bytes
  let accepted := ConfidentialTokenMintSoundness.check bytes.data.toList
  unless accepted (← IO.FS.readBinFile original).data.toList do
    throw (IO.userError "original mint guard rejected")
  for file in mutants do
    let raw := (← IO.FS.readBinFile file).data.toList
    let plan ← IO.ofExcept ((Verification.ArtifactBytes.parse raw).bind ConfidentialTokenMintImpactPlan.decode)
    if plan = ConfidentialTokenMintImpactPlan.expected || accepted raw then
      throw (IO.userError "crossed mint guard accepted")
  for memo in [Bool.false, Bool.true] do
    for epoch in [Bool.false, Bool.true] do
      let r : Release := ⟨request.recipient, memo, epoch⟩
      let view := allowed r
      let source ← IO.ofExcept (sourceActivity ctx r)
      unless source == (!memo, !epoch) && activity view == source && decide (recover view = some r) do
        throw (IO.userError "membership release changed")
  let mint : ConfidentialTokenMintFailureRelease.Attempt := ⟨ctx, inputs.source, before.callee⟩
  let released : Release := ⟨request.recipient, Bool.true, Bool.true⟩
  unless decide (ConfidentialTokenMintFailureRelease.observe mint = (Bool.true, some released)) do
    throw (IO.userError "successful mint concealed or changed the bound recipient")
  let overflow := { mint with state := fullSupply.callee }
  unless decide (ConfidentialTokenMintFailureRelease.observe overflow = (Bool.false, none)) do
    throw (IO.userError "overflow released membership")

private def pairViews : IO Unit := do
  let pass : ConfidentialTokenMintPairRelease.Attempt :=
    ⟨reviewed, identifier, Bool.true, ctx, intent, request, inputs, before⟩
  let cases := [(pass, Bool.true, claim), ({pass with accepted := Bool.false}, Bool.false, claim),
    ({pass with req := differentRecipient}, Bool.false, claim),
    ({pass with req := differentAmount}, Bool.false, claim),
    ({pass with start := after}, Bool.false, claim),
    ({pass with start := fullSupply}, Bool.false, claim),
    ({pass with start := misrouted}, Bool.false, wrongClaim)]
  for (a, committed, expected) in cases do
    let released := if committed then some claim else none
    unless decide (ObserverPolicy.event a .chain = some (committed, released)) do
      throw (IO.userError "wrong public claim release")
    unless decide (ObserverPolicy.preview a (.peer reviewed.token.address) = some expected) do
      throw (IO.userError "missing reviewed peer preview")
    for other in [.peer reviewed.token.address, .peer wrongClaim.target, .journal, .provider, .caller] do
      unless (ObserverPolicy.event a other).isNone do
        throw (IO.userError "wrong event audience")
    for other in [.chain, .peer wrongClaim.target, .journal, .provider, .caller] do
      unless (ObserverPolicy.preview a other).isNone do
        throw (IO.userError "preview reached another recipient")
    let (bit, state) := ConfidentialTokenMintChainObserver.observe a
    unless bit == committed && state.isSome == committed do
      throw (IO.userError "chain state released under the wrong guard")
    if let some view := state then
      unless decide (view.claim = some claim) && view.recoveredAmount == some 1 &&
          decide (view.membership = ⟨request.recipient, Bool.true, Bool.true⟩) do
        throw (IO.userError "wrong committed chain projection")

def main (args : List String) : IO Unit := do
  let [path, original, memo, epoch, key] := args | throw (IO.userError "expected three mutations")
  guards path original [memo, epoch, key]
  pairViews
"""


def mutated_plans(original, work):
    # Each mutation still parses as a typed plan. The last changes only the
    # nested recipient operand and leaves the outer memo reset guard intact.
    plan = MINT["strict_json"](original.read_bytes(), original.name)
    for label in ("memo", "epoch", "key"):
        rows = deepcopy(plan)
        memo, epoch = (rows["operations"][index] for index in (33, 39))
        if label == "memo":
            memo["guard"] = epoch["guard"]
        elif label == "epoch":
            epoch["guard"] = memo["guard"]
        else:
            memo["operation"]["keys"][0]["expression"]["value"] = epoch["guard"]
        path = work / f"{label}.json"
        path.write_text(json.dumps(rows, separators=(",", ":")))
        yield path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oleans", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    if not (args.oleans / "proofs/ObserverPolicy.olean").is_file():
        parser.error("expected the compiled observer policy in the supplied directory")
    check = OBSERVER["check"]
    check(args.report, OBSERVER["REPORT"])
    impact = ROOT / "runtime/tests/fixtures/confidential-token/321" / MINT["IMPACT"]
    for path in (ROOT / MINT["SOURCE"], ROOT / MINT["PROFILE"], impact):
        key = path.name if path == impact else str(path.relative_to(ROOT))
        check(path, MINT["PINS"][key])
    imports = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    env = dict(os.environ, LEAN_PATH=str(args.oleans.resolve()) + os.pathsep + imports)
    with TemporaryDirectory(prefix="observer-mint.", dir=ROOT / "build/experiments") as scratch:
        work = Path(scratch)
        driver = work / "ObserverMint.lean"
        driver.write_text(DRIVER)
        zkir = work / MINT["ZKIR"]
        subprocess.run(["lean", "-DwarningAsError=true", "--run", driver, zkir, impact,
                        *mutated_plans(impact, work)], cwd=ROOT, env=env, timeout=90, check=True)
        check(zkir, MINT["PINS"][MINT["ZKIR"]])
    print("Checked four membership combinations, three guard refusals, two mint outcomes and seven pair outcomes.")


if __name__ == "__main__":
    main()
