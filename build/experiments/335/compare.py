import difflib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

import split


PROBE = r'''import Noctium.Frontend.Core
open Lean Elab Command

namespace Probe
def aux (n : Name) : Bool := match n with
  | .str _ "_unsafe_rec" => false
  | .str _ s => ["match_","_sparse","_proof_","proof_","unsafe_","_unsafe_","_lam","_f","_aux","_nativeDecide"].any (fun p => p.isPrefixOf s)
  | .num _ _ => true
  | _ => false

def norm (n : Name) : Name :=
  let n := n.eraseMacroScopes
  let n := (privateToUserName? n).getD n
  n.replacePrefix `Noctium.Frontend.Core.Internal `Noctium

abbrev M := StateM (NameMap UInt64 × Std.HashMap Expr UInt64 × NameSet)

mutual
partial def hc (env : Environment) (core : Name → Bool) (n : Name) : M UInt64 := do
  if aux n && core n then
    let (memo, _, busy) ← get
    if let some h := memo.find? n then return h
    if busy.contains n then return hash (norm n.getPrefix)
    modify fun (a,b,c) => (a,b,c.insert n)
    let some ci := env.find? n | return 7
    let h ← hci env core ci
    modify fun (a,b,c) => (a.insert n h,b,c)
    return h
  return hash (norm n)
partial def hci (env : Environment) (core : Name → Bool) (ci : ConstantInfo) : M UInt64 := do
  let t ← he env core ci.type
  let v ← match ci.value? (allowOpaque := true) with
    | some v => he env core v
    | none => pure 3
  return mixHash (hash ci.levelParams.length) (mixHash t v)
partial def he (env : Environment) (core : Name → Bool) (e : Expr) : M UInt64 := do
  if let some h := (← get).2.1[e]? then return h
  let h ← if let some n := e.name? then
      pure (mixHash 101 (hash (norm n)))
    else match e with
    | .const n us => return mixHash (← hc env core n) (hash us)
    | .app f a => return mixHash 11 (mixHash (← he env core f) (← he env core a))
    | .lam _ t b i | .forallE _ t b i => return mixHash (if e.isLambda then 13 else 17) (mixHash (hash (toString (repr i))) (mixHash (← he env core t) (← he env core b)))
    | .letE _ t v b _ => return mixHash 19 (mixHash (← he env core t) (mixHash (← he env core v) (← he env core b)))
    | .mdata _ b => he env core b
    | .proj s i b => return mixHash (hash (norm s)) (mixHash (hash i) (← he env core b))
    | .lit l => return hash l
    | e => return hash e
  modify fun (a,b,c) => (a,b.insert e h,c)
  return h
end
end Probe

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let old := [`Noctium.Frontend.Core] ++ ([PART_NAMES].map fun s => Name.str `Noctium.Frontend.Core s)
  let core := fun n => match env.getModuleIdxFor? n with
    | some i => old.contains mods[i.toNat]!
    | none => false
  let mut st := ({}, {}, {})
  let mut out := #[]
  for mod in mods, data in env.header.moduleData do
    unless old.contains mod do continue
    for ci in data.constants do
      if Probe.aux ci.name then continue
      let (h, s) := (Probe.hci env core ci).run st
      st := s
      out := out.push s!"V {Probe.norm ci.name}\t{h}\t{ci.isUnsafe}\t{ci.isPartial}"
  for l in out.qsort (· < ·) do IO.println l
  for mod in mods, i in [0:mods.size] do
    unless old.contains mod do continue
    for x in Lean.Parser.parserExtension.ext.getModuleEntries env i do
      let (sc, e) := match x with
        | .global e => ("global", e)
        | .scoped ns e => (s!"scoped {ns}", e)
      let t := match e with
        | .token t => s!"token {repr t}"
        | .kind k => s!"kind {k.eraseMacroScopes}"
        | .category c d b => s!"category {c} {d} {repr b}"
        | .parser c d p => s!"parser {c} {d.eraseMacroScopes} {p}"
      IO.println s!"P {sc} {t}"
    for x in commandElabAttribute.ext.ext.getModuleEntries env i do
      let (sc, e) := match x with
        | .global e => ("global", e)
        | .scoped ns e => (s!"scoped {ns}", e)
      IO.println s!"E {sc} {e.key} {Probe.norm e.declName}"
'''


def compare(source):
    split.split(source)
    overlay = runpy.run_path("scripts/lean_mutation_overlay.py")["overlay"]
    with tempfile.TemporaryDirectory(dir="build/experiments") as temp:
        root = Path(temp).resolve()
        probe = root / "Probe.lean"
        probe.write_text(PROBE.replace("PART_NAMES", ", ".join(map(json.dumps, split.PARTS))))
        old = root / "old"
        overlay(Path(".lake/build/lib/lean").resolve(), old, {split.ROOT.with_suffix("")})
        original = root / "src" / split.ROOT
        original.parent.mkdir(parents=True)
        original.write_text(source)
        subprocess.run(["lake", "env", "lean", "--root", root / "src", "-o",
                        old / split.ROOT.with_suffix(".olean"), original], check=True)
        lean = Path(subprocess.check_output(["lake", "env", "printenv", "LEAN_SYSROOT"], text=True).strip()) / "bin/lean"

        def read(lib):
            result = subprocess.run([lean, probe], env=dict(os.environ, LEAN_PATH=str(lib)),
                                    stdout=subprocess.PIPE, text=True)
            if result.returncode:
                raise SystemExit(result.stdout or f"probe failed: {result.returncode}")
            rows = result.stdout.splitlines()
            return [[line for line in rows if line.startswith(prefix)] for prefix in ("V ", "P ", "E ")]

        before = read(old)
        after = read(Path(".lake/build/lib/lean").resolve())
        for label, lhs, rhs in zip(("declarations", "parser entries", "elaborators"), before, after):
            if not lhs or lhs != rhs:
                diff = difflib.unified_diff(lhs, rhs, "original", "split", n=1, lineterm="")
                raise SystemExit(f"{label} differ or empty\n" + "\n".join(diff))
            print(f"PASS {len(lhs)} {label}")


if __name__ == "__main__":
    compare(Path(sys.argv[1]).read_text())
