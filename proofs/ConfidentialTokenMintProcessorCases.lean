import proofs.ConfidentialTokenMintInputCursors
import proofs.ConfidentialTokenMintOracleStep
import proofs.ConfidentialTokenMintVMReverse

/-! Concrete replay of the pinned mint processor with crypto results requested
from the native sidecar. This is an executable comparison, not a Rust VM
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

/-- Check the finite response table, including results not subsequently
consumed by another row. Missing requests still return errors. -/
private def qualified (t : Trace) : _root_.Bool :=
  t.valid.all (fun p => lookup t.coordinates p == some p) &&
  t.generators.all (fun e => validPoint (context t) e.2) &&
  t.products.all (fun e => validPoint (context t) e.2) &&
  t.sums.all (fun e => validPoint (context t) e.2) &&
  t.hashes.all (fun e => validDigest e.2)

private theorem result_checked [BEq α] {entries : List (α × β)}
    {key : α} {value : β} {msg : String} {test : β → _root_.Bool}
    (checked : entries.all (fun pair => test pair.2) = _root_.Bool.true)
    (found : (optionExcept (lookup entries key) msg).toOption = some value) :
    test value = _root_.Bool.true := by
  cases h : lookup entries key with
  | none => simp [h, optionExcept, Except.toOption] at found
  | some v =>
    have same : v = value := by simpa [h, optionExcept, Except.toOption] using found
    obtain ⟨pair, search, result⟩ := Option.map_eq_some_iff.mp h
    rw [← same, ← result]
    exact List.all_eq_true.mp checked pair (List.mem_of_find?_eq_some search)

/-- These laws describe the responses in this finite context. They do
not certify the implementation of any cryptographic primitive. -/
theorem qualified_laws {t : Trace} (ok : qualified t = _root_.Bool.true) :
    ConfidentialTokenMintVMReverse.OracleLaws (context t) := by
  simp only [qualified, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨coords, gens⟩, products⟩, sums⟩, hashes⟩ := ok
  constructor
  · intro x y admitted
    change (if t.valid.contains (x.val, y.val) then Except.ok ()
      else Except.error "unknown point").isOk = _ at admitted
    split at admitted <;> try contradiction
    rename_i mem
    have answer := eq_of_beq (List.all_eq_true.mp coords _ (List.contains_iff_mem.mp mem))
    change (optionExcept (lookup t.coordinates (x.val, y.val))
      "unknown coordinate request").toOption = _
    rw [answer]
    rfl
  · exact fun _ _ found => result_checked gens found
  · exact fun _ _ _ _ found => result_checked products found
  · exact fun _ _ _ _ _ found => result_checked sums found
  · exact fun _ _ found => result_checked hashes found

/-- Ask the pinned constructor to read the coordinates back. The previous
validity query called the same constructor but discarded its output. -/
private def recordPoint (sidecar : String) (trace : Trace) (p : Nat × Nat) : IO Trace := do
  let answer ← pointRequest sidecar (Json.mkObj [
    ("op", toJson "fromCoordinates"), ("x", toJson (nativeHex p.1)),
    ("y", toJson (nativeHex p.2))])
  unless answer == p do throw (IO.userError "coordinate sidecar changed inputs")
  return { trace with valid := p :: trace.valid, coordinates := (p, answer) :: trace.coordinates }

def needed (value : Option α) (message : String) : IO α :=
  IO.ofExcept (optionExcept value message)

private def extend (sidecar : String) (trace : Trace) (state : TypedState)
    (row : Row) : IO Trace := do
  match row with
  | .fromCoordinates x y _ =>
    let a ← needed (readOperand state.scalar x) "missing coordinate x"
    let b ← needed (readOperand state.scalar y) "missing coordinate y"
    recordPoint sidecar trace (a.val, b.val)
  | .mulGenerator source _ =>
    let exponent ← needed (state.exponent source) "missing generator exponent"
    let p ← pointRequest sidecar (Json.mkObj [
      ("op", toJson "mulGenerator"), ("scalar", toJson (nativeHex exponent.val))])
    let checked ← recordPoint sidecar trace p
    return { checked with generators :=
      (exponent.val, p) :: trace.generators }
  | .pointMul source exponentName _ =>
    let p ← needed (state.point source) "missing multiplication point"
    let exponent ← needed (state.exponent exponentName) "missing multiplication exponent"
    let result ← pointRequest sidecar (Json.mkObj [
      ("op", toJson "mul"), ("x", toJson (nativeHex p.1)),
      ("y", toJson (nativeHex p.2)), ("scalar", toJson (nativeHex exponent.val))])
    let checked ← recordPoint sidecar trace result
    return { checked with products :=
      ((p, exponent.val), result) :: trace.products }
  | .pointAdd left right _ =>
    let a ← needed (state.point left) "missing addition point a"
    let b ← needed (state.point right) "missing addition point b"
    let result ← pointRequest sidecar (Json.mkObj [
      ("op", toJson "add"), ("ax", toJson (nativeHex a.1)),
      ("ay", toJson (nativeHex a.2)), ("bx", toJson (nativeHex b.1)),
      ("by", toJson (nativeHex b.2))])
    let checked ← recordPoint sidecar trace result
    return { checked with sums :=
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

open ConfidentialTokenMintOracleStep ConfidentialTokenMintRustScalar

private def retains [BEq α] [BEq β] (before after : List (α × β)) : _root_.Bool :=
  before.all fun pair => lookup after pair.1 == some pair.2

private def consistent (before after : Trace) : _root_.Bool :=
  before.valid.all after.valid.contains &&
    retains before.coordinates after.coordinates &&
    retains before.generators after.generators &&
    retains before.products after.products &&
    retains before.sums after.sums &&
    retains before.hashes after.hashes

private theorem retain_lookup [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {before after : List (α × β)} {key : α} {value : β} {message : String}
    (kept : retains before after = _root_.Bool.true)
    (ok : (optionExcept (lookup before key) message).toOption = some value) :
    (optionExcept (lookup after key) message).toOption = some value := by
  cases found : lookup before key with
  | none => simp [found, optionExcept, Except.toOption] at ok
  | some v =>
    have eq : v = value := by simpa [found, optionExcept, Except.toOption] using ok
    obtain ⟨pair, search, pairValue⟩ := Option.map_eq_some_iff.mp found
    have same := List.find?_some search
    have pairKey : pair.1 = key := eq_of_beq same
    have stored : lookup after pair.1 = some pair.2 :=
      eq_of_beq (List.all_eq_true.mp kept pair (List.mem_of_find?_eq_some search))
    rw [pairKey, pairValue, eq] at stored
    rw [stored]
    rfl

theorem consistent_extends {before after : Trace}
    (ok : consistent before after = _root_.Bool.true) :
    Extends (context before) (context after) := by
  simp only [consistent, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨valid, coords⟩, gens⟩, products⟩, sums⟩, hashes⟩ := ok
  constructor
  · intro p h
    have prior : before.valid.contains p = _root_.Bool.true := by
      change (if before.valid.contains p then Except.ok () else Except.error "unknown point").isOk = _ at h
      split at h
      · assumption
      · contradiction
    have now := List.all_eq_true.mp valid p (List.contains_iff_mem.mp prior)
    change (if after.valid.contains p then Except.ok () else Except.error "unknown point").isOk = _
    rw [ite_eq_left now]
    rfl
  · exact fun _ _ _ h => retain_lookup coords h
  · exact fun _ _ h => retain_lookup gens h
  · exact fun _ _ _ h => retain_lookup products h
  · exact fun _ _ _ h => retain_lookup sums h
  · exact fun _ _ h => retain_lookup hashes h

private theorem trans {a b c : EvalContext} (ab : Extends a b) (bc : Extends b c) :
    Extends a c where
  valid p h := bc.valid p (ab.valid p h)
  coordinates x y p h := bc.coordinates x y p (ab.coordinates x y p h)
  generator n p h := bc.generator n p (ab.generator n p h)
  mul p n r h := bc.mul p n r (ab.mul p n r h)
  add p q r h := bc.add p q r (ab.add p q r h)
  hash bytes digest h := bc.hash bytes digest (ab.hash bytes digest h)

/-- A successful sidecar collection also supplies a replay in its final
context. An inconsistent repeated answer aborts before the next instruction. -/
private structure Collected (start : Trace) (initial : TypedState) (rows : List Row) where
  trace : Trace
  state : TypedState
  grows : Extends (context start) (context trace)
  ran : fieldRun .insert (context trace) initial rows = some state

private def collect (sidecar : String) (start : Trace) (s : TypedState) :
    (rows : List Row) → IO (Collected start s rows)
  | [] => pure ⟨start, s, by constructor <;> intros <;> assumption, rfl⟩
  | row :: rows => do
    let next ← extend sidecar start s row
    if kept : consistent start next = _root_.Bool.true then
      match stepOk : fieldStep .insert (context next) s row with
      | none => throw (IO.userError "mint scalar map step rejected")
      | some middle =>
        let tail ← collect sidecar next middle rows
        return ⟨tail.trace, tail.state, trans (consistent_extends kept) tail.grows,
          Option.bind_eq_some_iff.mpr
            ⟨middle, fieldStep_extends tail.grows stepOk, tail.ran⟩⟩
    else throw (IO.userError "inconsistent mint oracle response")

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

theorem initialMemory (program : MintProgram) (names : program.arguments = argumentNames)
    (hi lo amount : Scalar) (pub priv active : List Scalar) :
    let initial := startCase hi lo amount pub priv active
    Admission program initial [hi, lo, amount] ⟨pub, priv⟩ active ∧
    (∀ k, ConfidentialTokenMintTaggedMemory.emptyAux initial k) ∧
    ConfidentialTokenMintWireStep.Bound initial program.arguments := by
  refine ⟨startCaseAdmission program hi lo amount pub priv active names,
    fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
  intro k outside
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [names, argumentNames] at outside
  simp [startCase, outside.1, outside.2.1, outside.2.2]

def checkInitialMemory (bytes : ArtifactBytes.Bytes) : Except String Unit := do
  let program ← ConfidentialTokenMintRelation.decode (← ArtifactBytes.parse bytes)
  unless program.arguments == argumentNames do throw "wrong mint processor arguments"
  let values := [scalar 3, scalar 5, scalar 7]
  let initial := startCase (scalar 3) (scalar 5) (scalar 7) [] [] []
  unless program.arguments.mapM initial.scalar.memory == some values do
    throw "wrong stored mint arguments"
  for name in program.arguments do
    unless (initial.exponent name).isNone && (initial.point name).isNone &&
        (initial.digest name).isNone do throw "nonempty initial auxiliary lane"

private def requireRejected {α : Type} (label : String) (candidate : Option α) : IO Unit := do
  unless candidate.isNone do throw (IO.userError s!"accepted {label} mutation")

/-- The state used to collect the oracle responses agrees with the
independent checked replay, including every memory lane and all tapes. -/
theorem collected_state_eq {ctx : EvalContext} {initial collected final : TypedState}
    {rows : List Row} (widths : rows.all ConfidentialTokenMintBitProcessor.supported = _root_.Bool.true)
    (ran : fieldRun .insert ctx initial rows = some collected)
    (accepted : runFinished ctx initial rows = some final) : collected = final := by
  have same := ConfidentialTokenMintRustWrites.finished_ok widths accepted
  rw [ConfidentialTokenMintRustWrites.run_ok (ConfidentialTokenMintRustPoint.accepted_run ran)] at same
  exact (finishTyped_exact_tapes same).1.symm

private def oracleControls : IO Unit := do
  let original : Trace := { generators := [(7, (1, 2))], hashes := [([3], [4])] }
  let repeated := { original with generators := (7, (1, 2)) :: original.generators }
  let changed := { original with generators := (7, (2, 1)) :: original.generators }
  let digest := { original with hashes := ([3], [5]) :: original.hashes }
  let p := (1, 2)
  let q := (3, 4)
  let sample : Trace := {
    valid := [p], coordinates := [(p, p)], generators := [(7, p)],
    products := [((p, 7), p)], sums := [((p, p), p)], hashes := [([3], List.replicate 32 0)] }
  unless qualified sample &&
      !qualified { sample with coordinates := [] } &&
      !qualified { sample with coordinates := [(p, q)] } &&
      !qualified { sample with generators := [(7, q)] } &&
      !qualified { sample with products := [((p, 7), q)] } &&
      !qualified { sample with sums := [((p, p), q)] } &&
      !qualified { sample with hashes := [([3], [4])] } &&
      !qualified { sample with hashes := [([3], List.replicate 32 256)] } do
    throw (IO.userError "mint oracle law controls failed")
  unless consistent original repeated && !consistent original changed &&
      !consistent original digest && !consistent original {} do
    throw (IO.userError "mint oracle consistency controls failed")

open ConfidentialTokenMintTaggedMemory in
private def finished {initial : TypedState} {program : MintProgram} {artifact : Json}
    (decoded : ConfidentialTokenMintRelation.decode artifact = .ok program)
    (collected : Collected {} initial program.rows)
    (empty : ∀ k, emptyAux initial k)
    (start : Separate initial) (bound : ConfidentialTokenMintWireStep.Bound initial program.arguments) :
    IO { final : TypedState // runFinished (context collected.trace) initial program.rows = some final ∧
      collected.state = final ∧
      ConfidentialTokenMintVMReverse.OracleLaws (context collected.trace) ∧
      ConfidentialTokenMintVMReverse.finished (context collected.trace) initial program.rows = some final } := do
  let ctx := context collected.trace
  let rows := program.rows
  have widths := (ConfidentialTokenMintDecoderSSA.decoded_valid decoded).2
  match result : ConfidentialTokenMintRustScalar.fieldFinished .checked ctx initial rows with
  | some final =>
    have accepted := (checked_finished_eq ctx initial rows widths).symm.trans result
    if checked : qualified collected.trace = _root_.Bool.true then
      have laws := qualified_laws checked
      have same := ConfidentialTokenMintVMReverse.agreement decoded laws
        (ConfidentialTokenMintVMValues.initial empty) start bound
      return ⟨final, accepted, collected_state_eq widths collected.ran accepted, laws,
        same.trans accepted⟩
    else throw (IO.userError "mint oracle response table failed qualification")
  | none => throw (IO.userError "scalar mint processor run rejected")

private def runCaseChecked (sidecar : String) (program : MintProgram)
    {artifact : Json} (decoded : ConfidentialTokenMintRelation.decode artifact = .ok program)
    (json : Json) (names : program.arguments = argumentNames) : IO Unit := do
  let header ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "headerInputs")))
  let [recipientHi, recipientLo, amount] := header
    | throw (IO.userError "expected three header inputs")
  let publicTape ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "publicTape")))
  let privateTape ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "privateTape")))
  let activeTape ← IO.ofExcept (fields (← IO.ofExcept (json.getObjVal? "activeTape")))
  let initial := startCase recipientHi recipientLo amount publicTape privateTape activeTape
  obtain ⟨_admitted, empty, bound⟩ :=
    initialMemory program names recipientHi recipientLo amount publicTape privateTape activeTape
  let collected ← collect sidecar {} initial program.rows
  let trace := collected.trace
  have start : ConfidentialTokenMintTaggedMemory.Separate initial := by
    intro k
    have aux : ConfidentialTokenMintTaggedMemory.emptyAux initial k := ⟨rfl, rfl, rfl⟩
    cases h : initial.scalar.memory k <;>
      simp [ConfidentialTokenMintTaggedMemory.count, h, aux.1, aux.2.1, aux.2.2]
  let acceptedRun ← finished decoded collected empty start bound
  let final := acceptedRun.val
  have _consumed := runFinished_observes acceptedRun.property.1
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

def runCase (sidecar : String) (program : MintProgram) {artifact : Json}
    (decoded : ConfidentialTokenMintRelation.decode artifact = .ok program) (json : Json) : IO Unit :=
  if names : program.arguments = argumentNames then
    runCaseChecked sidecar program decoded json names
  else throw (IO.userError "mint argument names differ from pinned header")

def run (sidecar : String) (zkirPath : System.FilePath)
    (casePaths : List System.FilePath) : IO Unit := do
  let artifact := (← IO.FS.readBinFile zkirPath).data.toList
  unless checkCoverage artifact do throw (IO.userError "mint artifact coverage failed")
  match decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree artifact) with
  | .error reason => throw (IO.userError reason)
  | .ok program =>
    unless casePaths.length == 4 do throw (IO.userError "expected four mint history cases")
    oracleControls
    ConfidentialTokenMintBitProcessor.controls (context {}) (startCase zero zero zero [] [] [])
    for path in casePaths do
      let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
      runCase sidecar program decoded json

end OpenZeppelinPort.ConfidentialTokenMintProcessorAgreement
