import proofs.SDKScalarStatement

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open Noctium.SDKScalarStatement

run_cmd do
  let env ← getEnv
  for root in [``layout, ``fields_eq_iff, ``statement, ``accepted_transcript, ``check_iff] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing ScalarWitness statement theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

/- runtime/tests/witness_checker.rs uses diagnostic prepare with binding zero,
empty committed arguments and returns, and opening zero. The Rust oracle's
callerCommitment with zero opening returned this canonical little-endian field:
7af466f7035f09875c6e3817d3a329bbf7c204d23e6ebfcc9e0052d0dbbd4415.
The fixture supplies the value. No hash computation is certified here. -/
private def header : ImpactCallStatement.Header :=
  ⟨zero, ⟨9620025776880078320084866401708960911381310259544672466178048295274965038202,
    by decide⟩⟩

private def impactDigest := "f271beb300c2cf3ca8272fb0c2534d398ac7724b7693b527b6d378406adfb692"
private def callDigest := "338e14c842cdbbb50fbde5d702f94077bb45c5227a6de839d055ea16cbf56720"

private def decimal (x : Scalar) := toString x.val
private def decimals (xs : List Scalar) := xs.map decimal

private def replay (plan : Json) (x seed old : Scalar) : Except String (Transcript × Json) := do
  let env := SDKScalarImpact.environment x x
  let some ops := ImpactPlanAgreement.evaluatePlan 2 SDKScalarImpact.context env plan
    | throw "Impact evaluation failed"
  let some after := NativeState.run ops (SDKScalarImpact.initial old)
    | throw "Impact execution failed"
  let groups := ops.map ImpactStatementScalar.opFields
  let some activity :=
      ImpactTranscriptSchedule.evaluateSchedule 2 SDKScalarImpact.context env (fun _ => none) plan
    | throw "activity evaluation failed"
  unless after == SDKScalarImpact.successor x && groups == SDKScalarRelation.groups x &&
      groups.map List.length == [5, 4, 5, 5, 1] && activity == List.replicate 5 none do
    throw "wrong successor, ordered groups or activity"
  let t : Transcript := {
    privateTape := [seed, one, one, x, one, x]
    publicOutputs := after.reads.map NativeState.Cell.value
    publicInputs := groups.flatten
    statement := [header.bindingInput, header.communicationsCommitment] ++ groups.flatten }
  unless t.publicOutputs == [x] && t.statement.length == 22 && checkTranscript header x x x t do
    throw "valid processor transcript rejected"
  for n in [:6] do
    let partition := fun (rows : List NativeState.Op) =>
      if rows.isEmpty then none else some (ImpactCallPreview.Transcript.mk
        (rows.map ImpactNoopPreview.PreviewEntry.active) 0)
    let parts : Partitions := ⟨partition (ops.take n), partition (ops.drop n)⟩
    unless ImpactCallStatement.publicInputs ImpactStatementScalar.opFields header parts ==
        some t.statement do
      throw s!"wrong statement at transcript split {n}"
  let [.vector [.cell total]] := after.stack | throw "unexpected total slot"
  let observed := Json.mkObj [
    ("expected", toJson (decimal x)), ("seed", toJson (decimal seed)), ("old", toJson (decimal old)),
    ("total", toJson (decimals [total.value])), ("activity", toJson activity),
    ("bindingInput", toJson (decimal header.bindingInput)),
    ("commitment", toJson (decimal header.communicationsCommitment)), ("callInputs", .arr #[]),
    ("privateTape", toJson (decimals t.privateTape)), ("publicOutputs", toJson (decimals t.publicOutputs)),
    ("publicInputs", toJson (decimals t.publicInputs)), ("groups", toJson (groups.map decimals))]
  return (t, observed)

private def changeRow (tape : String) (index : Nat) (v : Scalar) (passed : _root_.Bool) : Json :=
  .arr #[toJson tape, toJson index, toJson (decimal v), toJson passed]

private def verify (plan call : Json) : Except String Json := do
  unless SDKScalarRelation.checked call &&
      SDKScalarImpact.matchesPlan plan do
    throw "unexpected ScalarWitness circuit or Impact schedule"
  let high := scalar 255
  let (_, first) ← replay plan zero high high
  let (_, second) ← replay plan high zero zero
  let x := scalar 14
  let (t, third) ← replay plan x (scalar 7) (scalar 19)
  let passes := checkTranscript header x x x
  let alternate := passes {t with privateTape := t.privateTape.set 0 high}
  unless alternate do throw "rejected alternative bounded seed"
  let mut changes := #[changeRow "privateTape" 0 high alternate]
  -- Match the six private and 21 public transcript changes in the Rust test.
  for changed in [256, 0, 0, 13, 0, 13], i in [:6] do
    let passed := passes {t with privateTape := t.privateTape.set i (scalar changed)}
    if passed then throw s!"accepted private tape change {i}"
    changes := changes.push (changeRow "privateTape" i (scalar changed) passed)
  let crossed := passes {t with publicOutputs := [scalar 13]}
  if crossed then throw "accepted changed Popeq result"
  changes := changes.push (changeRow "publicOutputs" 0 (scalar 13) crossed)
  let previous := fun (v : Scalar) => scalar (v.val + Field.modulus - 1)
  for v in t.publicInputs, i in [:20] do
    let passed := passes {t with publicInputs := t.publicInputs.set i (previous v)}
    if passed then throw s!"accepted Impact field change {i}"
    changes := changes.push (changeRow "publicInputs" i (previous v) passed)
  for v in t.statement, i in [:22] do
    let passed := passes {t with statement := t.statement.set i (previous v)}
    if passed then throw s!"accepted proof statement change {i}"
    changes := changes.push (changeRow "statement" i (previous v) passed)
  if passes {t with statement := t.statement.drop 1} ||
      passes {t with statement := t.statement ++ [zero]} then
    throw "accepted wrong statement width"
  return Json.mkObj [("schemaVersion", toJson (1 : Nat)),
    ("operation", .str "TypedWitness.ScalarWitness.claim"),
    ("callSha256", .str callDigest), ("impactSha256", .str impactDigest), ("k", toJson (9 : Nat)),
    ("cases", .arr #[first, second, third]), ("proofStatement", toJson (decimals t.statement)),
    ("changes", .arr changes)]

private def withKey (fixture : Option System.FilePath) (expected : Json) : IO Json := do
  let some path := fixture | return expected
  let found ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let digest ← IO.ofExcept (found.getObjValAs? String "verifierKeySha256")
  unless digest.length == 64 && digest.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') do
    throw (IO.userError "expected a SHA-256 of the verifier key in the Rust ScalarWitness fixture")
  return expected.setObjVal! "verifierKeySha256" (.str digest)

def main (args : List String) : IO Unit := do
  let (dir, fixture) ← match args with
    | [dir] => pure (dir, none)
    | [dir, "--fixture", path] => pure (dir, some path)
    | _ => throw (IO.userError "expected SDK artifact directory [--fixture PATH]")
  let loadArtifact := fun (suffix digest : String) => do
    let path := System.FilePath.mk dir / ("TypedWitness.ScalarWitness.claim." ++ suffix)
    let bytes ← IO.FS.readBinFile path
    unless EntryPointHash.sha256Hex bytes == digest do
      throw (IO.userError s!"wrong ScalarWitness {suffix} SHA-256")
    let some text := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8")
    IO.ofExcept (Json.parse text)
  let plan ← loadArtifact "impact.json" impactDigest
  let call ← loadArtifact "zkir" callDigest
  let expected ← withKey fixture (← IO.ofExcept (verify plan call))
  if let some path := fixture then
    -- Comparing canonical bytes rejects duplicates, extra fields and noncanonical scalars.
    unless (← IO.FS.readBinFile path) == expected.compress.toUTF8 do
      throw (IO.userError "Rust ScalarWitness fixture differs from the Lean replay")
    IO.println "Rust fixture matched 3 transcripts, 22 proof fields and 50 changes."
  IO.println "ScalarWitness statement checked 5 theorems, 3 processor cases, 6 splits each and 51 refusals."
