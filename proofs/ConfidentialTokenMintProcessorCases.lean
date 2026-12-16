import proofs.ConfidentialTokenMintInputCursors
import proofs.ConfidentialTokenMintRustScalar

/-! Concrete replay of the pinned mint processor with crypto results requested
from the zkir-321 sidecar. This is an executable comparison, not a Rust VM
refinement theorem. The JSON sidecar boundary remains trusted. -/

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorAgreement

open Lean Noctium Noctium.Verification NativeRelation NativeRelationJson
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintProcessorScalar ConfidentialTokenMintProcessorTyped
open ConfidentialTokenMintProcessorWhole ConfidentialTokenMintProcessorSound

private def hexByte (value : Nat) : String :=
  let digit (n : Nat) : Char :=
    Char.ofNat ((if n < 10 then '0'.toNat else 'a'.toNat - 10) + n)
  String.ofList [digit (value / 16), digit (value % 16)]

private def hex (bytes : List Nat) : String := String.join (bytes.map hexByte)
def nativeHex (value : Nat) : String := hex (littleEndian value 32)

private def hexBytes (text : String) : Except String (List Nat) :=
  decodeHexBytes text.toList

private def native (text : String) : Except String Scalar := do
  unless text.length == 64 do throw "expected 32-byte native field"
  let bytes ← hexBytes text
  let value := littleEndianValue bytes
  unless value < Field.modulus do throw "noncanonical native field"
  return scalar value

def field (json : Json) : Except String Scalar := do
  native (← json.getStr?)

def bytes (json : Json) : Except String (List Nat) := do
  hexBytes (← json.getStr?)

def fields (json : Json) : Except String (List Scalar) := do
  let array ← json.getArr?
  array.toList.mapM field

private def pointResult (json : Json) : Except String (Nat × Nat) := do
  return ((← native (← json.getObjValAs? String "x")).val,
    (← native (← json.getObjValAs? String "y")).val)

def request (sidecar : String) (data : Json) : IO Json := do
  let process ← IO.Process.output { cmd := sidecar } (some data.compress)
  unless process.exitCode == 0 do
    throw (IO.userError s!"mint crypto oracle rejected request: {process.stderr.trimAscii.toString}")
  IO.ofExcept (Json.parse process.stdout)

private def pointRequest (sidecar : String) (data : Json) : IO (Nat × Nat) := do
  IO.ofExcept (pointResult (← request sidecar data))

private def verifiedPoint (sidecar : String) (p : Nat × Nat) : IO Unit := do
  let result ← request sidecar (Json.mkObj [
    ("op", toJson "valid"), ("x", toJson (nativeHex p.1)),
    ("y", toJson (nativeHex p.2))])
  unless (← IO.ofExcept (result.getObjValAs? _root_.Bool "valid")) do
    throw (IO.userError "sidecar returned an invalid Jubjub point")

private structure Trace where
  valid : List (Nat × Nat) := []
  coordinates : List ((Nat × Nat) × (Nat × Nat)) := []
  generators : List (Nat × (Nat × Nat)) := []
  products : List (((Nat × Nat) × Nat) × (Nat × Nat)) := []
  sums : List (((Nat × Nat) × (Nat × Nat)) × (Nat × Nat)) := []
  hashes : List ((List Nat) × (List Nat)) := []

private def lookup [BEq α] (entries : List (α × β)) (key : α) : Option β :=
  (entries.find? (fun pair => pair.1 == key)).map Prod.snd

private def optionExcept (value : Option α) (message : String) : Except String α :=
  match value with
  | some found => .ok found
  | none => .error message

private def context (trace : Trace) : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unexpected Poseidon request"
  jubjub := {
    pointValid := fun p => if trace.valid.contains p then .ok () else .error "unknown point"
    fromCoordinates := fun x y =>
      optionExcept (lookup trace.coordinates (x, y)) "unknown coordinate request"
    mulGenerator := fun n =>
      optionExcept (lookup trace.generators n) "unknown generator request"
    mul := fun p n =>
      optionExcept (lookup trace.products (p, n)) "unknown multiplication request"
    add := fun a b =>
      optionExcept (lookup trace.sums (a, b)) "unknown addition request"
  }
  persistentHash32 := fun preimage =>
    optionExcept (lookup trace.hashes preimage) "unknown hash request"
}

def needed (value : Option α) (message : String) : IO α :=
  IO.ofExcept (optionExcept value message)

private def extend (sidecar : String) (trace : Trace) (state : TypedState)
    (row : Row) : IO Trace := do
  match row with
  | .fromCoordinates x y _ =>
    let a ← needed (readOperand state.scalar x) "missing coordinate x"
    let b ← needed (readOperand state.scalar y) "missing coordinate y"
    let p ← pointRequest sidecar (Json.mkObj [
      ("op", toJson "fromCoordinates"), ("x", toJson (nativeHex a.val)),
      ("y", toJson (nativeHex b.val))])
    unless p == (a.val, b.val) do throw (IO.userError "coordinate sidecar changed inputs")
    verifiedPoint sidecar p
    return { trace with valid := p :: trace.valid, coordinates :=
      ((a.val, b.val), p) :: trace.coordinates }
  | .mulGenerator source _ =>
    let exponent ← needed (state.exponent source) "missing generator exponent"
    let p ← pointRequest sidecar (Json.mkObj [
      ("op", toJson "mulGenerator"), ("scalar", toJson (nativeHex exponent.val))])
    verifiedPoint sidecar p
    return { trace with valid := p :: trace.valid, generators :=
      (exponent.val, p) :: trace.generators }
  | .pointMul source exponentName _ =>
    let p ← needed (state.point source) "missing multiplication point"
    let exponent ← needed (state.exponent exponentName) "missing multiplication exponent"
    let result ← pointRequest sidecar (Json.mkObj [
      ("op", toJson "mul"), ("x", toJson (nativeHex p.1)),
      ("y", toJson (nativeHex p.2)), ("scalar", toJson (nativeHex exponent.val))])
    verifiedPoint sidecar result
    return { trace with valid := result :: trace.valid, products :=
      ((p, exponent.val), result) :: trace.products }
  | .pointAdd left right _ =>
    let a ← needed (state.point left) "missing addition point a"
    let b ← needed (state.point right) "missing addition point b"
    let result ← pointRequest sidecar (Json.mkObj [
      ("op", toJson "add"), ("ax", toJson (nativeHex a.1)),
      ("ay", toJson (nativeHex a.2)), ("bx", toJson (nativeHex b.1)),
      ("by", toJson (nativeHex b.2))])
    verifiedPoint sidecar result
    return { trace with valid := result :: trace.valid, sums :=
      ((a, b), result) :: trace.sums }
  | .persistentHash alignment inputs _ =>
    let values ← needed (readMany state.scalar inputs) "missing hash operand"
    let preimage ← needed (preimage alignment values) "invalid hash preimage"
    let response ← request sidecar (Json.mkObj [
      ("op", toJson "hash"), ("bytes", toJson (hex preimage))])
    let digest ← IO.ofExcept (bytes (← IO.ofExcept (response.getObjVal? "bytes")))
    unless digest.length == 32 do throw (IO.userError "wrong hash width")
    return { trace with hashes := (preimage, digest) :: trace.hashes }
  | _ => return trace

private def skip (json : Json) : Except String (Option Nat) :=
  if json == Json.null then pure none else some <$> json.getNat?

def skips (json : Json) : Except String (List (Option Nat)) := do
  let array ← json.getArr?
  array.toList.mapM skip

def groups (json : Json) : Except String (List (List Scalar)) := do
  let array ← json.getArr?
  array.toList.mapM fields

private def paddedGroups (active : List (List Scalar))
    (schedule : List (Option Nat)) : Except String (List (List Scalar)) := do
  let mut remaining := active
  let mut result := []
  for marker in schedule do
    match marker with
    | none =>
      let first :: rest := remaining | throw "missing active Impact group"
      result := first :: result
      remaining := rest
    | some width => result := List.replicate width zero :: result
  unless remaining.isEmpty do throw "extra active Impact group"
  return result.reverse

private def argumentNames : List String :=
  ["%input_recipient_call_chunk_0", "%input_recipient_call_chunk_1", "%input_value"]

private def startCase (recipientHi recipientLo amount : Scalar)
    (publicTape privateTape activeTape : List Scalar) : TypedState := {
  scalar := {
    memory := fun name =>
      if name == "%input_recipient_call_chunk_0" then some recipientHi
      else if name == "%input_recipient_call_chunk_1" then some recipientLo
      else if name == "%input_value" then some amount else none
    publicTape, privateTape, activeTape, groups := [], skips := [] }
  exponent := fun _ => none, point := fun _ => none, digest := fun _ => none }

private theorem startCaseAdmission (program : MintProgram)
    (recipientHi recipientLo amount : Scalar)
    (publicTape privateTape activeTape : List Scalar)
    (names : program.arguments = argumentNames) :
    Admission program (startCase recipientHi recipientLo amount publicTape privateTape activeTape)
      [recipientHi, recipientLo, amount] ⟨publicTape, privateTape⟩ activeTape := by
  constructor
  · intro name hMember
    rw [names] at hMember
    simp only [argumentNames, List.mem_cons, List.not_mem_nil, or_false] at hMember
    rcases hMember with first | second | third
    · subst name
      exact ⟨recipientHi, by simp [startCase]⟩
    · subst name
      exact ⟨recipientLo, by simp [startCase]⟩
    · subst name
      exact ⟨amount, by simp [startCase]⟩
  · simp [names, argumentNames, observe, startCase]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private def requireRejected {α : Type} (label : String) (candidate : Option α) : IO Unit := do
  unless candidate.isNone do throw (IO.userError s!"accepted {label} mutation")

private def finished (ctx : EvalContext) (initial : TypedState) (rows : List Row) :
    IO { final : TypedState // runFinished ctx initial rows = some final } := do
  if widths : rows.all ConfidentialTokenMintBitProcessor.supported = _root_.Bool.true then
    match result : ConfidentialTokenMintRustScalar.fieldFinished .checked ctx initial rows with
    | some final =>
      return ⟨final, (ConfidentialTokenMintRustScalar.checked_finished_eq ctx initial rows widths).symm.trans result⟩
    | none => throw (IO.userError "scalar mint processor run rejected")
  else throw (IO.userError "unsupported bit width in mint processor")

private def runCaseChecked (sidecar : String) (program : MintProgram)
    (json : Json) (names : program.arguments = argumentNames) : IO Unit := do
  let header ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "headerInputs")))
  let [recipientHi, recipientLo, amount] := header
    | throw (IO.userError "expected three header inputs")
  let publicTape ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "publicTape")))
  let privateTape ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "privateTape")))
  let activeTape ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "activeTape")))
  let initial := startCase recipientHi recipientLo amount publicTape privateTape activeTape
  let _admitted : Admission program initial [recipientHi, recipientLo, amount]
      ⟨publicTape, privateTape⟩ activeTape :=
    startCaseAdmission program recipientHi recipientLo amount publicTape privateTape activeTape names
  let mut state := initial
  let mut trace : Trace := {}
  for row in program.rows do
    trace ← extend sidecar trace state row
    state ← needed (ConfidentialTokenMintRustScalar.fieldStep .insert (context trace) state row)
      "mint scalar map step rejected"
  let acceptedRun ← finished (context trace) initial program.rows
  let final := acceptedRun.val
  have _consumed := runFinished_observes acceptedRun.property
  let proofFields ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "proofPublicFields")))
  let proofSkips ← IO.ofExcept (skips (← IO.ofExcept (json.getObjVal? "proofSkips")))
  let activeGroups ← IO.ofExcept (groups (← IO.ofExcept (json.getObjVal? "activeGroups")))
  let expectedGroups ← IO.ofExcept (paddedGroups activeGroups proofSkips)
  unless final.scalar.groups == expectedGroups do throw (IO.userError "Impact groups differ")
  unless final.scalar.skips == proofSkips do throw (IO.userError "Impact skips differ")
  let binding ← IO.ofExcept (field (← IO.ofExcept (json.getObjVal? "bindingInput")))
  let commitment ← IO.ofExcept (field (← IO.ofExcept (json.getObjVal? "communicationsCommitment")))
  unless [binding, commitment] ++ final.scalar.groups.flatten == proofFields do
    throw (IO.userError "processor fields differ from Rust prove fields")
  unless final.scalar.publicTape.isEmpty && final.scalar.privateTape.isEmpty &&
      final.scalar.activeTape.isEmpty do throw (IO.userError "unconsumed processor tape")
  let (generator, _) :: otherGenerators := trace.generators
    | throw (IO.userError "mint trace lacks generator oracle call")
  let alteredOracle := { trace with generators := (generator, (0, 0)) :: otherGenerators }
  requireRejected "oracle response"
    (runFinished (context alteredOracle) initial program.rows)
  let publicHead :: publicRest := publicTape | throw (IO.userError "empty public tape")
  let privateHead :: privateRest := privateTape | throw (IO.userError "empty private tape")
  let activeHead :: activeRest := activeTape | throw (IO.userError "empty active tape")
  let replay := ConfidentialTokenMintInputCursors.replayTranscripts initial final program.rows
    [binding, commitment]
  let some checked := replay publicTape privateTape activeTape
    | throw (IO.userError "three-cursor replay rejected")
  unless checked.pis == proofFields && checked.piSkips == proofSkips do
    throw (IO.userError "three-cursor replay differs from Rust proof")
  for (label, head, rest, tryTape) in [
      ("public", publicHead, publicRest, fun tape => replay tape privateTape activeTape),
      ("private", privateHead, privateRest, fun tape => replay publicTape tape activeTape),
      ("active", activeHead, activeRest, replay publicTape privateTape)] do
    requireRejected (label ++ " cursor value") (tryTape (scalar (head.val + 1) :: rest))
    requireRejected (label ++ " cursor shortage") (tryTape rest)
    requireRejected (label ++ " cursor surplus") (tryTape (head :: rest ++ [head]))
  let replacePublic (tape : List Scalar) : TypedState :=
    { initial with scalar := { initial.scalar with publicTape := tape } }
  let replacePrivate (tape : List Scalar) : TypedState :=
    { initial with scalar := { initial.scalar with privateTape := tape } }
  let replaceActive (tape : List Scalar) : TypedState :=
    { initial with scalar := { initial.scalar with activeTape := tape } }
  let ctx := context trace
  requireRejected "changed active field"
    (runFinished ctx (replaceActive (scalar (activeHead.val + 1) :: activeRest)) program.rows)
  requireRejected "missing public input" (runFinished ctx (replacePublic publicRest) program.rows)
  requireRejected "extra public input" (runFinished ctx (replacePublic (publicTape ++ [publicHead])) program.rows)
  requireRejected "missing private input" (runFinished ctx (replacePrivate privateRest) program.rows)
  requireRejected "extra private input" (runFinished ctx (replacePrivate (privateTape ++ [privateHead])) program.rows)
  requireRejected "missing active input" (runFinished ctx (replaceActive activeRest) program.rows)
  requireRejected "extra active input" (runFinished ctx (replaceActive (activeTape ++ [activeHead])) program.rows)
  IO.println s!"Lean/Rust mint case: 317 rows, {proofFields.length} fields, {proofSkips.length} skips"

def runCase (sidecar : String) (program : MintProgram) (json : Json) : IO Unit :=
  if names : program.arguments = argumentNames then
    runCaseChecked sidecar program json names
  else throw (IO.userError "mint argument names differ from pinned header")

def run (sidecar : String) (zkirPath : System.FilePath)
    (casePaths : List System.FilePath) : IO Unit := do
  let artifact := (← IO.FS.readBinFile zkirPath).data.toList
  unless checkCoverage artifact do throw (IO.userError "mint artifact coverage failed")
  let program ← IO.ofExcept (ConfidentialTokenMintRelation.decode (ArtifactBytes.tree artifact))
  unless casePaths.length == 4 do throw (IO.userError "expected four mint history cases")
  ConfidentialTokenMintBitProcessor.controls (context {}) (startCase zero zero zero [] [] [])
  for path in casePaths do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    runCase sidecar program json

end OpenZeppelinPort.ConfidentialTokenMintProcessorAgreement
