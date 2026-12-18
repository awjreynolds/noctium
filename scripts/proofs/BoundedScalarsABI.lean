import proofs.BoundedScalarsABI

open Lean Noctium Noctium.Verification Noctium.BoundedScalarsABI

run_cmd do
  let env ← getEnv
  for root in [``layout, ``parse_iff, ``decode_iff, ``project_iff, ``accepted_iff, ``unique_frame,
      ``checkFrame_iff] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing BoundedScalars ABI theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private abbrev ABICase := Frame × Nat

private def vector (x l r : Nat) (prior := 0) : ABICase :=
  (encode ⟨x, l, r⟩, prior)

-- The private tape distinguishes the two calls with sum three.
private def accepted : List ABICase :=
  [vector 0 0 0, vector 3 1 2, vector 3 2 1, vector 510 255 255]

private def rejected : List ABICase :=
  [vector 509 255 255, vector 3 1 2 1, vector 510 255 255 510]

private def malformed : List ABICase :=
  [vector 511 255 255, vector 256 256 0, vector 256 0 256, vector 3 1 2 511,
   ([("expected", .str "3"), ("left", .str "1")], 0),
   (encode ⟨3, 1, 2⟩ ++ [("total", .str "0")], 0),
   ([("expected", .str "3"), ("left", .str "1"), ("wrong", .str "2")], 0),
   ([("expected", toJson 3), ("left", .str "1"), ("right", .str "2")], 0),
   ([("expected", .str "3"), ("left", .null), ("right", .str "2")], 0),
   ([("expected", .str "3"), ("left", .str "1"), ("right", .bool Bool.true)], 0)] ++
  ["", "00", "03", "+3", "-3", " 3", "3 ", "٣", "3.0",
   toString (Field.modulus + 3)].map fun s =>
    ([("expected", .str s), ("left", .str "1"), ("right", .str "2")], 0)

private def row (projected success : _root_.Bool) (v : ABICase) : IO Json := do
  let (frame, prior) := v
  let raw := project frame prior
  unless raw.isSome == projected && checkFrame frame prior == success do
    throw (IO.userError "BoundedScalars.apply ABI prediction disagrees with control")
  let fields := raw.map fun stream =>
    Json.mkObj [("popeq", toJson (stream.publicValues.map Fin.val)),
                ("tape", toJson (stream.privateValues.map Fin.val))]
  return Json.mkObj [("inputs", Json.mkObj frame), ("prior", toJson prior),
    ("fields", toJson fields), ("accepted", toJson success)]

def main (args : List String) : IO Unit := do
  let [dir, path] := args | throw (IO.userError "expected artifact directory and output file")
  let root := System.FilePath.mk dir
  let plan ← IO.FS.readBinFile (root / "BoundedScalars.apply.impact.json")
  let call ← IO.FS.readBinFile (root / "BoundedScalars.apply.zkir")
  unless BoundedScalarsIdentity.check BoundedScalarsRelation.program
      BoundedScalarsImpact.referencePlan plan.data.toList call.data.toList do
    throw (IO.userError "BoundedScalars.apply artifact certificate failed")
  let rows := (← accepted.mapM (row Bool.true Bool.true)) ++
    (← rejected.mapM (row Bool.true Bool.false)) ++
    (← malformed.mapM (row Bool.false Bool.false))
  IO.FS.writeFile path ((toJson rows).compress ++ "\n")
  IO.println s!"BoundedScalars.apply ABI checked 7 theorems and emitted {rows.length} synthetic cases."
