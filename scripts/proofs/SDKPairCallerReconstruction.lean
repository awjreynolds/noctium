import proofs.SDKPairCallerReconstruction

namespace Noctium.SDKPairCallerReconstructionChecks

open Lean Verification NativeRelation SDKPairCallerReconstruction
open SDKPairCallerImpact (matchesPlan transcript)
open SDKPairCallerRelation (groups selectorBytes)

run_cmd do
  let env ← getEnv
  for root in [``route_inverse, ``decode_encode, ``decode_iff, ``accepted_raw_iff,
      ``checkInputs_iff, ``SDKPairCallerReconstruction.unique, ``reconstruct] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing PairCaller reconstruction theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- A deterministic test oracle distinguishes the selected input orders.
private def digest (ns : List Nat) := (ns.foldl (fun n x => 257 * n + x) 0) % Field.modulus
private def hash : Hash := fun xs => scalar (digest (xs.map Fin.val))

private def verify (plan : Json) : Except String Nat := do
  let route := List.range 32
  let top := scalar 31
  let rest := scalar (NativeRelationJson.littleEndianValue (List.range 31))
  let fields := [scalar 101, scalar 7, one, scalar 14]
  let raw : InputStreams := ⟨[top, rest], fields⟩
  let view := transcript route route selectorBytes (hash fields)
  unless checkInputs hash raw view do throw "rejected nonuniform PairCaller route"
  let ctx : EvalContext := {
    modulus := Field.modulus
    poseidon2 := fun _ _ _ => .error "unexpected hash"
    transientHash := fun ns => .ok (digest ns)}
  let max := scalar 255
  let maxLow := scalar (2^248 - 1)
  for (hi, lo, address) in [(zero, zero, List.replicate 32 0),
      (top, rest, route), (max, maxLow, List.replicate 32 255)] do
    for priv in [fields, [zero, zero, zero, zero],
        [scalar (Field.modulus - 1), max, one, max]] do
      let inputs : InputStreams := ⟨[hi, lo], priv⟩
      let some (decoded, f) := decodeInputs inputs | throw "failed to reconstruct a canonical tape"
      unless decoded == address && f.fields == priv.map Fin.val do throw "wrong reconstructed values"
      let [opening, amount, flag, expected] := priv | throw "wrong test input length"
      let publicGroups := groups hi lo (hash priv)
      unless checkInputs hash inputs publicGroups &&
          SDKPairCallerImpact.evaluatePlan plan hash decoded opening amount flag expected ==
            some publicGroups do throw "Impact and native groups differ"
      let (target, selector, value) ← SDKPairCallerVerification.evaluate ctx f decoded
      unless target == address && selector == selectorBytes && value == (hash priv).val do
        throw "caller inspection disagreed with the test oracle"

  -- Change both the tape and its proposed public statement, so failure
  -- must follow from the domain check. Truncated tapes are model inputs.
  let wide := scalar 256
  let invalid := [([wide, rest], fields), ([top, scalar (2^248)], fields),
    ([top, rest], fields.set 1 wide), ([top, rest], fields.set 2 (scalar 2)),
    ([top, rest], fields.set 3 wide), ([top], fields), ([top, rest, one], fields),
    ([top, rest], fields.take 3), ([top, rest], fields ++ [zero])]
  for (pub, priv) in invalid do
    let inputs : InputStreams := ⟨pub, priv⟩
    if (decodeInputs inputs).isSome ||
        checkInputs hash inputs (groups (pub[0]?.getD top) (pub[1]?.getD rest) (hash priv)) then
      throw "accepted malformed PairCaller tape"

  let other := route.reverse
  let changed := [transcript other route selectorBytes (hash fields),
    transcript route other selectorBytes (hash fields),
    transcript route route selectorBytes.reverse (hash fields),
    groups top rest (hash fields.reverse), groups rest top (hash fields),
    view.take 11, view ++ [[zero]], view.set 2 (view[2]! ++ [zero]),
    view.set 7 (view[7]! ++ [zero])]
  if changed.any (checkInputs hash raw) then throw "accepted crossed or partial PairCaller transcript"

  -- A colliding oracle allows two different private requests with the
  -- same public transcript. Each full tape still decodes uniquely.
  let same : Hash := fun _ => zero
  let colliding := groups top rest zero
  let second := {raw with privateValues := fields.set 1 (scalar 8)}
  let some (_, first) := decodeInputs raw | throw "missing first caller"
  let some (_, next) := decodeInputs second | throw "missing second caller"
  unless first.fields != next.fields && checkInputs same raw colliding &&
      checkInputs same second colliding && !(checkInputs hash second view) do
    throw "confused transcript equality with request identity"
  return invalid.length + changed.length + 1

/- Fixed synthetic samples from the pinned Ledger 9 K8 test. These two
canonical field values are measured assumptions, independent of the fixture
under test. Lean checks the ordering and the full public statement here,
without computing the native hash or verifying the proof. -/
private def own : Scalar :=
  -- Empty caller input and return, with opening 53.
  ⟨42136613800282697139854500937025732720047473267269359751128184275192926334109, by decide⟩

private def linked : Scalar :=
  -- Callee commitment for [opening, amount, flag, return] = [101, 7, 1, 14].
  ⟨5062371911444227527711847324292699089714691138831849718299389258090338099425, by decide⟩

private def decimals (xs : List Scalar) := xs.map fun x => toString x.val

private def sample (plan : Json) (route : List Nat) : Except String (List Scalar × Json) := do
  let fields := [scalar 101, scalar 7, one, scalar 14]
  let oracle : Hash := fun xs => if xs = fields then linked else zero
  let outputs := [SDKPairCallerImpact.high route, SDKPairCallerImpact.low route]
  let raw : InputStreams := ⟨outputs, fields⟩
  let some (address, f) := decodeInputs raw | throw "missing caller sample"
  let some rows := SDKPairCallerImpact.evaluatePlan plan oracle address f.opening
      (SDKPairCallerVerification.embed f.request.amount) (bit f.request.okay)
      (SDKPairCallerVerification.embed f.expected) | throw "caller plan rejected sample"
  unless address == route && f.fields == fields.map Fin.val && checkInputs oracle raw rows &&
      rows == transcript route route selectorBytes linked && rows.length == 12 &&
      rows.flatten.length == 34 do throw "caller sample disagreed with the decoded operation"
  let sample := Json.mkObj [
    ("route", toJson address), ("callInputs", .arr #[]),
    ("privateTape", toJson (decimals fields)), ("publicOutputs", toJson (decimals outputs)),
    ("publicInputs", toJson (decimals rows.flatten)), ("groups", toJson (rows.map decimals)),
    ("activity", toJson (List.replicate 12 (none : Option Nat)))]
  return (rows.flatten, sample)

private def expectedFixture (plan : Json) (impactSha callSha : String) : Except String Json := do
  let (flat, assembled) ← sample plan (List.replicate 32 170)
  let (_, prepared) ← sample plan (List.range 32)
  -- The nonuniform route was prepared and checked only. The proof comes
  -- from the assembled caller and uses its own two-field statement header.
  return Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("k", toJson (8 : Nat)),
    ("operation", .str "TypedWitness.PairCaller.forward"),
    ("impactSha256", .str impactSha), ("callSha256", .str callSha),
    ("assembled", assembled), ("prepared", prepared),
    ("proofStatement", toJson (decimals (zero :: own :: flat)))]

def run (dir : System.FilePath) (fixture : Option System.FilePath) : IO Unit := do
  let load := fun (suffix : String) => do
    let path := dir / ("TypedWitness.PairCaller.forward." ++ suffix)
    let bytes ← IO.FS.readBinFile path
    let some text := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8")
    return (← IO.ofExcept (Json.parse text), bytes)
  let (plan, impactBytes) ← load "impact.json"
  let (call, callBytes) ← load "zkir"
  unless matchesPlan plan && SDKPairCallerRelation.checked call do
    throw (IO.userError "unexpected PairCaller circuit or Impact plan")
  let refusals ← IO.ofExcept (verify plan)
  if let some path := fixture then
    let expected ← IO.ofExcept (expectedFixture plan (EntryPointHash.sha256Hex impactBytes)
      (EntryPointHash.sha256Hex callBytes))
    unless (← IO.FS.readBinFile path) == expected.compress.toUTF8 do
      throw (IO.userError "Rust PairCaller K8 fixture differs from the Lean replay")
    IO.println "Rust K8 fixture matched 2 caller tapes, 12 groups each and 36 assembled proof fields."
  IO.println s!"PairCaller.forward reconstruction checked 7 theorems, 9 boundary cases, a colliding test oracle and {refusals} refusals."

end Noctium.SDKPairCallerReconstructionChecks

def main (args : List String) : IO Unit := do
  let (dir, fixture) ← match args with
    | [dir] => pure (dir, none)
    | [dir, "--fixture", path] => pure (dir, some (System.FilePath.mk path))
    | _ => throw (IO.userError "expected SDK artifact directory [--fixture PATH]")
  Noctium.SDKPairCallerReconstructionChecks.run dir fixture
