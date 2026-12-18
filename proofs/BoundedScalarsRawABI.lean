import proofs.BoundedScalarsABI

/-! Read the two-object configuration used to initialize the local bounded
scalar replay. The strict ASCII artifact parser rejects repeated decoded
member names before creating a JSON object. The proof describes this Lean
parser, the selected artifacts and the synthetic initial cell. Agreement with
Serde and the Rust processor is checked separately on the same fixture bytes. -/
namespace Noctium.BoundedScalarsRawABI

open Lean Verification NativeRelation BoundedScalarsVerification BoundedScalarsReconstruction
open BoundedScalarsOperation (certifiedBytes)
open BoundedScalarsRelation (streams)
open BoundedScalarsABI (Frame encode parse parse_iff project project_iff)

abbrev Config := Frame × Frame

def parseConfig (bytes : ArtifactBytes.Bytes) : Except String Config := do
  let json ← ArtifactBytes.parse bytes
  let object ← json.getObj?
  let [("inputs", rawInputs), ("state", rawState)] := object.toList
    | throw "expected input and state objects"
  return ((← rawInputs.getObj?).toList, (← rawState.getObj?).toList)

def encodeConfig (input : Inputs) (prior : Nat) : Config :=
  (encode input, [("total", .str (toString prior))])

private def parsePrior : Frame → Option Nat
  | [("total", value)] => parse value
  | _ => none

private theorem parsePrior_iff (state : Frame) (prior : Nat) :
    parsePrior state = some prior ↔ state = [("total", .str (toString prior))] := by
  unfold parsePrior
  split
  · simp [parse_iff]
  · simp_all

def projectConfig (config : Config) : Option InputStreams := do
  project config.1 (← parsePrior config.2)

theorem projectConfig_iff (c : Config) (raw : InputStreams) :
    projectConfig c = some raw ↔
      ∃ input prior, c = encodeConfig input prior ∧ Encodes raw input prior := by
  rcases c with ⟨inputs, state⟩
  simp only [projectConfig, Option.bind_eq_bind, Option.bind_eq_some_iff,
    parsePrior_iff, project_iff, encodeConfig, Prod.mk.injEq]
  constructor
  · rintro ⟨prior, rfl, input, rfl, encoded⟩
    exact ⟨input, prior, ⟨rfl, rfl⟩, encoded⟩
  · rintro ⟨input, prior, ⟨rfl, rfl⟩, encoded⟩
    exact ⟨prior, rfl, input, rfl, encoded⟩

def projectRaw (bytes : ArtifactBytes.Bytes) : Option InputStreams :=
  (parseConfig bytes).toOption.bind projectConfig

theorem projectRaw_iff (bytes : ArtifactBytes.Bytes) (raw : InputStreams) :
    projectRaw bytes = some raw ↔
      ∃ input prior, parseConfig bytes = .ok (encodeConfig input prior) ∧
        Encodes raw input prior := by
  unfold projectRaw
  cases h : parseConfig bytes with
  | error message => simp [Except.toOption]
  | ok config => simp [Except.toOption, projectConfig_iff]

def checkRaw (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  ((projectRaw bytes).map checkInputs).getD Bool.false

variable {plan call : ArtifactBytes.Bytes}

theorem checkRaw_native_iff (checked : certifiedBytes plan call) (hash : Hash)
    (bytes : ArtifactBytes.Bytes) :
    checkRaw bytes = Bool.true ↔
      ∃ raw target w groups, projectRaw bytes = some raw ∧
        BoundedScalarsOperation.decode call = .ok target ∧
        CircuitSatisfies hash target.body raw w groups := by
  unfold checkRaw
  cases h : projectRaw bytes with
  | none => simp
  | some raw => simp [checkInputs_iff checked hash]

/-- The raw fixture is accepted exactly when it supplies bounded source inputs
and the source invocation from the decoded initial cell writes the result. -/
theorem checkRaw_iff (checked : certifiedBytes plan call) (hash : Hash)
    (bytes : ArtifactBytes.Bytes) :
    checkRaw bytes = Bool.true ↔
      ∃ input prior, parseConfig bytes = .ok (encodeConfig input prior) ∧
        input.expected ≤ 510 ∧ input.left ≤ 255 ∧ input.right ≤ 255 ∧ prior ≤ 510 ∧
        policy.subject.execute (invocation input prior) =
          .ok ([("result", .uint 510 input.expected)], state input.expected) := by
  rw [checkRaw_native_iff checked hash]
  constructor
  · rintro ⟨raw, target, w, groups, projected, decoded, sat⟩
    obtain ⟨input, prior, parsed, represented⟩ := (projectRaw_iff bytes raw).mp projected
    obtain ⟨sourceInput, sourcePrior, _, unique, _, _, _, succeeded, _⟩ :=
      reconstruct checked decoded sat
    obtain ⟨rfl, rfl⟩ := unique input prior represented
    exact ⟨input, prior, parsed, represented.expected, represented.left,
      represented.right, represented.old, succeeded⟩
  · rintro ⟨input, prior, parsed, he, hl, hr, ht, succeeded⟩
    obtain ⟨_, _, _, target, w, groups, decoded, _, sat, _⟩ :=
      BoundedScalarsOperation.completeness plan call checked hash input prior he hl hr ht
        [("result", .uint 510 input.expected)] (state input.expected) succeeded
    exact ⟨_, target, w, groups,
      (projectRaw_iff bytes _).mpr ⟨input, prior, parsed, rfl, he, hl, hr, ht⟩, decoded, sat⟩

private def bytes (s : String) : ArtifactBytes.Bytes := s.toUTF8.data.toList

/-- Reordering and escaping a unique key preserve its value. An escaped
alias of a prior key fails before the JSON object is built. -/
theorem decoded_key_controls :
    parseConfig (bytes r#"{"state":{"\u0074otal":"0"},"inputs":{"right":"2","\u006ceft":"1","expected":"3"}}"#) =
      .ok (encodeConfig ⟨3, 1, 2⟩ 0) ∧
    parseConfig (bytes r#"{"inputs":{"expected":"3","left":"1","\u006ceft":"1","right":"2"},"state":{"total":"0"}}"#) =
      .error "duplicate JSON object key" ∧
    parseConfig (bytes r#"{"inputs":{"expected":"3","left":"1","right":"2"},"state":{"total":"0","\u0074otal":"1"}}"#) =
      .error "duplicate JSON object key" := by
  exact ⟨rfl, rfl, rfl⟩

private def sumFixture (expected : Nat) : ArtifactBytes.Bytes :=
  bytes ("{\"inputs\":{\"expected\":\"" ++ toString expected ++
    "\",\"left\":\"1\",\"right\":\"2\"},\"state\":{\"total\":\"0\"}}")

/-- A wrong sum reaches the circuit decision with a well-formed stream. -/
theorem decision_controls :
    checkRaw (sumFixture 3) = Bool.true ∧
    (projectRaw (sumFixture 4)).isSome = Bool.true ∧
    checkRaw (sumFixture 4) = Bool.false := by
  have good : Encodes (streams 3 1 2 0) ⟨3, 1, 2⟩ 0 :=
    ⟨rfl, by decide, by decide, by decide, by decide⟩
  have bad : Encodes (streams 4 1 2 0) ⟨4, 1, 2⟩ 0 :=
    ⟨rfl, by decide, by decide, by decide, by decide⟩
  have projectedGood := (projectRaw_iff (sumFixture 3) _).mpr ⟨_, _, rfl, good⟩
  have projectedBad := (projectRaw_iff (sumFixture 4) _).mpr ⟨_, _, rfl, bad⟩
  simp [checkRaw, projectedGood, projectedBad, checkInputs, unpack_iff.mpr good,
    unpack_iff.mpr bad]

end Noctium.BoundedScalarsRawABI
