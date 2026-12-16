import tests.OpaqueByteWitnessCell
import Noctium.Verification.SourceEffects

namespace OpaqueByteWitnessDisclosure

open Noctium Noctium.Verification
open OpaqueByteWitnessCell (discloseBytes)

def root := OpaqueByteWitnessCell.OpaqueByteWitnessCell
def publish : Entrypoint := root.entrypoints[0]'(by decide)
def readBytes : Entrypoint := root.entrypoints[1]'(by decide)

private def site (line : Nat) (column : Nat := 1) : SourceSpan :=
  ⟨"tests/OpaqueByteWitnessCell.lean", line, column⟩

private def disclosed : Expr .opaqueBytes :=
  .letE "$helper3" (.ref "$helper2" : Expr .opaqueBytes)
    (.disclose (site 12 42) (.ref "$helper3"))

private def expected : Circuit := {
  name := "OpaqueByteWitnessCell.discloseBytes"
  inputs := [⟨"caseId", .uint 255, .public, site 10 3⟩,
    ⟨"$helper2", .opaqueBytes, .private, site 11 3⟩]
  outputs := [⟨"disclosedBytes", .opaqueBytes, disclosed, site 9⟩]
  span := site 9
  privateOrigins := [("$helper2", .provider)]
}

/-- The actual private input originates at one typed provider call.
The witness result enters the sole output through an explicit disclosure. -/
theorem elaborated :
    discloseBytes.__program.witnesses.map (fun w => (w.name, w.operation, w.result)) =
      [("OpaqueByteWitnessCell.readPrivateBytes",
        "noctium.witness.OpaqueByteWitnessCell.readPrivateBytes.v1", .scalar .opaqueBytes)] ∧
    discloseBytes.__program.declarations.map (·.body) =
      [[.bind "payload" (.scalar .opaqueBytes)
          (.at (site 11 3) (.witnessCall "OpaqueByteWitnessCell.discloseBytes.call.s1.0"
            "OpaqueByteWitnessCell.readPrivateBytes" [.ref "caseId"])),
        .return (some (.at (site 12 3) (.disclose (site 12 42) (.ref "payload"))))]] ∧
    publish.circuit = expected ∧ Disclosure.entrypoint publish = .ok () := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩

theorem schedule :
    root.state.map (fun s => (s.name, s.kind)) = [("bytes", .cell .opaqueBytes)] ∧
    publish.name = "publish" ∧
    publish.effects = [.writeCell "bytes" .opaqueBytes (.ref "disclosedBytes")] ∧
    publish.effectGuards = [none] ∧ publish.returns = [] ∧
    readBytes.name = "readBytes" ∧
    readBytes.effects = [.readCell "bytes" "stored" .opaqueBytes] ∧
    readBytes.effectGuards = [none] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


def Canonical (ctx : EvalContext) (bs : List Nat) : Prop :=
  SourceEffects.canonicalValue ctx .opaqueBytes bs = Bool.true

def inputs (id : Nat) (raw : Value) : EvalEnv :=
  [("caseId", .uint 255 id), ("$helper2", raw)]

private def cleared (state : LedgerState) : LedgerState :=
  {state with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}

def written (state : LedgerState) (bs : List Nat) : LedgerState :=
  {cleared state with cells := updateAssoc "bytes" (.opaqueBytes bs) state.cells}

variable {ctx : EvalContext} {id : Nat} {bs : List Nat}

private theorem unpack (valid : Canonical ctx bs) :
    (Value.opaqueBytes bs).as .opaqueBytes = some bs := by
  change (if SourceEffects.canonicalValue ctx .opaqueBytes bs then some bs else none) = _
  exact ite_eq_left valid

private theorem ref_ok {env : EvalEnv} {name : String} (valid : Canonical ctx bs)
    (find : env.lookup name = some (.opaqueBytes bs)) :
    (Expr.ref name : Expr .opaqueBytes).eval ctx env = .ok bs := by
  rw [Expr.eval, find]
  simp only [unpack valid, canonical_eq]
  unfold Canonical SourceEffects.canonicalValue at valid
  simp only [valid]
  rfl

private theorem released (id : Nat) (valid : Canonical ctx bs) :
    disclosed.eval ctx (inputs id (.opaqueBytes bs)) = .ok bs := by
  unfold disclosed
  rw [Expr.eval.eq_73, ref_ok valid (show (inputs id (.opaqueBytes bs)).lookup "$helper2" =
    some (.opaqueBytes bs) from rfl)]
  simp only [Bind.bind, Except.bind, disclose_evaluation]
  exact ref_ok valid rfl

private theorem circuit_run (modulus : ctx.modulus = Field.modulus) (caseOk : id ≤ 255)
    (raw : Value) :
    publish.circuit.run ctx (inputs id raw) =
      (do
        let some value := raw.as .opaqueBytes | throw "input type mismatch for '$helper2'"
        if !(SourceEffects.canonicalValue ctx .opaqueBytes value) then
          throw "noncanonical input '$helper2'"
        let payload ← disclosed.eval ctx (inputs id raw)
        pure [("disclosedBytes", Value.opaqueBytes payload)]) := by
  have validated : publish.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [modulus]
    with_unfolding_all rfl
  have bound : id < Field.modulus := Nat.lt_of_le_of_lt caseOk (by decide)
  have unique : uniqueNames ((inputs id raw).map Prod.fst) = Bool.true := by rfl
  have a : (inputs id raw).lookup "caseId" = some (.uint 255 id) := rfl
  have b : (inputs id raw).lookup "$helper2" = some raw := rfl
  have decls : publish.circuit.inputs = expected.inputs := rfl
  unfold Circuit.run
  rw [validated, decls, elaborated.2.2.1]
  simp only [SourceEffects.canonicalValue, expected, unique, List.forIn_cons, List.forIn_nil, a, b,
    show (Value.uint 255 id).as (.uint 255) = some id by rfl,
    canonical_eq, modulus, caseOk, bound, show 255 ≤ ScalarPolicy.maxUint by decide,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Bool.true_and, Bool.not_true,
    Bool.false_eq_true, decide_true, ↓reduceIte]
  cases h : raw.as .opaqueBytes with
  | none => rfl
  | some value =>
    cases canonical : SourceEffects.canonicalValue ctx .opaqueBytes value <;>
      unfold SourceEffects.canonicalValue at canonical <;>
      simp only [canonical] <;> try rfl
    change (do
      let payload ← disclosed.eval ctx (inputs id raw)
      pure ("disclosedBytes", Value.opaqueBytes payload)) >>= _ = _
    cases disclosed.eval ctx (inputs id raw) <;> rfl

private theorem singleWrite (context : EvalContext) {e : Effect}
    {input result : EvalEnv} {state next : LedgerState} (name : String)
    (target : e.writeTarget = some name)
    (noLegacy : context.pagedBindings = []) (noV2 : context.pagedBindingsV2 = [])
    (ok : runEffectWithEnv context e input state = .ok (result, next)) :
    runEffectsWithGuardsAndEnv context [e] [none] input state = .ok (result, next) := by
  calc
    runEffectsWithGuardsAndEnv context [e] [none] input state =
        runEffectsWithEnv context [e] input state := rfl
    _ = runEffectWithEnv context e input state :=
      runEffectsWithEnv_singleton_unbound_writeTarget context e input state name target
        (by
          intro binding hmem
          simp [noLegacy] at hmem)
        (by
          intro binding hmem
          simp [noV2] at hmem)
    _ = .ok (result, next) := ok

private theorem singleRead (context : EvalContext) {e : Effect}
    {input result : EvalEnv} {state next : LedgerState}
    (noTarget : e.writeTarget = none)
    (ok : runEffectWithEnv context e input state = .ok (result, next)) :
    runEffectsWithGuardsAndEnv context [e] [none] input state = .ok (result, next) := by
  change runEffectsWithEnv context [e] input state = .ok (result, next)
  rw [runEffectsWithEnv_singleton_no_writeTarget context e input state noTarget]
  exact ok

theorem published (modulus : ctx.modulus = Field.modulus) (caseOk : id ≤ 255)
    (valid : Canonical ctx bs) {state : LedgerState} {old : List Nat}
    (present : state.cells.lookup "bytes" = some (.opaqueBytes old))
    (oldValid : Canonical ctx old) :
    publish.run ctx (inputs id (.opaqueBytes bs)) state =
      .ok ([("disclosedBytes", .opaqueBytes bs)], written state bs) := by
  have outputs : publish.circuit.run ctx (inputs id (.opaqueBytes bs)) =
      .ok [("disclosedBytes", .opaqueBytes bs)] := by
    rw [circuit_run modulus caseOk, unpack valid]
    unfold Canonical at valid
    simp only [valid, released id valid]
    rfl
  let effectCtx := {ctx with pagedBindings := publish.pagedBindings, pagedBindingsV2 := publish.pagedBindingsV2}
  have noLegacy : effectCtx.pagedBindings = [] := rfl
  have noV2 : effectCtx.pagedBindingsV2 = [] := rfl
  have validEffect : Canonical effectCtx bs := by
    simpa [Canonical, SourceEffects.canonicalValue, effectCtx] using valid
  have oldValidEffect : Canonical effectCtx old := by
    simpa [Canonical, SourceEffects.canonicalValue, effectCtx] using oldValid
  have effect : runEffectWithEnv effectCtx (.writeCell "bytes" .opaqueBytes (.ref "disclosedBytes"))
      (("disclosedBytes", .opaqueBytes bs) :: inputs id (.opaqueBytes bs)) (cleared state) =
      .ok (("disclosedBytes", .opaqueBytes bs) :: inputs id (.opaqueBytes bs), written state bs) := by
    have found : (cleared state).cells.lookup "bytes" = some (.opaqueBytes old) := present
    have eval : (Expr.ref "disclosedBytes" : Expr .opaqueBytes).eval effectCtx
        (("disclosedBytes", .opaqueBytes bs) :: inputs id (.opaqueBytes bs)) = .ok bs :=
      ref_ok validEffect rfl
    simp [runEffectWithEnv, effectCtx, found, unpack oldValidEffect, eval]
    rfl
  unfold Entrypoint.run
  rw [elaborated.2.2.2, outputs]
  change (do
    let (_, next) ← runEffectsWithGuardsAndEnv effectCtx publish.effects publish.effectGuards
      (("disclosedBytes", Value.opaqueBytes bs) :: inputs id (.opaqueBytes bs)) (cleared state)
    pure ([("disclosedBytes", Value.opaqueBytes bs)] ++ [], next)) = _
  rw [schedule.2.2.1, schedule.2.2.2.1]
  rw [singleWrite effectCtx "bytes" rfl noLegacy noV2 effect]
  rfl

theorem readback (modulus : ctx.modulus = Field.modulus) (valid : Canonical ctx bs)
    (state : LedgerState) :
    readBytes.run ctx [] (written state bs) =
      .ok ([("payload", .opaqueBytes bs)], written state bs) := by
  have noInputs : readBytes.circuit.run ctx [] = .ok [] := by
    have validated : readBytes.circuit.validate (evaluationCapabilities ctx) = .ok () := by
      unfold evaluationCapabilities
      rw [modulus]
      with_unfolding_all rfl
    unfold Circuit.run
    rw [validated]
    rfl
  let effectCtx := {ctx with pagedBindings := readBytes.pagedBindings, pagedBindingsV2 := readBytes.pagedBindingsV2}
  have noLegacy : effectCtx.pagedBindings = [] := rfl
  have noV2 : effectCtx.pagedBindingsV2 = [] := rfl
  have validEffect : Canonical effectCtx bs := by
    simpa [Canonical, SourceEffects.canonicalValue, effectCtx] using valid
  have readBindings : readBytes.pagedBindings = [] ∧ readBytes.pagedBindingsV2 = [] := ⟨rfl, rfl⟩
  have validParts : bs.length ≤ maxOpaqueBytesLength ∧ ∀ x ∈ bs, x ≤ 255 := by
    simpa [Canonical, SourceEffects.canonicalValue, List.all_eq_true] using validEffect
  have notInvalid : ¬(maxOpaqueBytesLength < bs.length ∨ ∃ x, x ∈ bs ∧ 255 < x) := by
    intro invalid
    rcases invalid with lengthInvalid | ⟨x, inBytes, byteInvalid⟩
    · omega
    · have byteValid := validParts.2 x inBytes
      omega
  have readEffect : runEffectWithEnv effectCtx (.readCell "bytes" "stored" .opaqueBytes)
      [] (written state bs) = .ok ([("stored", .opaqueBytes bs)], written state bs) := by
    have found : (written state bs).cells.lookup "bytes" = some (.opaqueBytes bs) := rfl
    simp [runEffectWithEnv, effectCtx, readBindings.1, readBindings.2, found,
      unpack validEffect, canonical_eq, notInvalid]
    rfl
  have returned : readBytes.evalReturns effectCtx [("stored", .opaqueBytes bs)] =
      .ok [("payload", .opaqueBytes bs)] := by
    have eval : (Expr.ref "stored" : Expr .opaqueBytes).eval effectCtx [("stored", .opaqueBytes bs)] =
        .ok bs := ref_ok validEffect rfl
    unfold Entrypoint.evalReturns
    have shape : readBytes.returns = [⟨"payload", .opaqueBytes,
        .disclose (site 25 37) (.ref "stored"), site 25 5⟩] := rfl
    rw [shape]
    simp only [List.mapM_cons, disclose_evaluation, eval, Bind.bind, Except.bind, canonical_eq]
    unfold Canonical SourceEffects.canonicalValue at validEffect
    simp only [validEffect]
    rfl
  unfold Entrypoint.run
  rw [noInputs, show Disclosure.entrypoint readBytes = .ok () by with_unfolding_all rfl]
  change (do
    let (env, next) ← runEffectsWithGuardsAndEnv effectCtx readBytes.effects readBytes.effectGuards
      [] (written state bs)
    let outputs ← readBytes.evalReturns effectCtx env
    pure ([] ++ outputs, next)) = _
  rw [schedule.2.2.2.2.2.2.1, schedule.2.2.2.2.2.2.2]
  rw [singleRead effectCtx rfl readEffect]
  simp only [Bind.bind, Except.bind, returned]
  rfl

/-- A direct use of the same provider input in the write bypasses disclose. -/
def unauthorized : Entrypoint :=
  {publish with effects := [.writeCell "bytes" .opaqueBytes (.ref "$helper2")]}

theorem unauthorized_rejected (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    unauthorized.run ctx env state = .error
      ("undisclosed private provider result '$helper2' at tests/OpaqueByteWitnessCell.lean:11:3" ++
       " reaches public cell write 'bytes'; use disclose(...) for the released value") := by
  with_unfolding_all rfl

theorem malformed_rejected (modulus : ctx.modulus = Field.modulus) (caseOk : id ≤ 255)
    {raw : Value} (bad : raw.as .opaqueBytes = none) (state : LedgerState) :
    publish.run ctx (inputs id raw) state = .error "input type mismatch for '$helper2'" := by
  unfold Entrypoint.run
  rw [elaborated.2.2.2, circuit_run modulus caseOk, bad]
  rfl

theorem wrong_kind (modulus : ctx.modulus = Field.modulus) (caseOk : id ≤ 255)
    (text : String) (state : LedgerState) :
    publish.run ctx (inputs id (.opaqueString text)) state =
      .error "input type mismatch for '$helper2'" :=
  malformed_rejected modulus caseOk rfl state

theorem trailing_zero_envelope :
    encodeOpaqueBytes [0, 255, 0] = [0, 255, 0, 1] ∧
    decodeOpaqueBytes [0, 255, 0, 1] = some [0, 255, 0] ∧
    decodeOpaqueBytes [0, 255, 0] = none ∧
    decodeOpaqueBytes [1] = none := by
  decide

theorem trailing_zero (modulus : ctx.modulus = Field.modulus) (caseOk : id ≤ 255)
    {state : LedgerState} {old : List Nat}
    (present : state.cells.lookup "bytes" = some (.opaqueBytes old))
    (oldValid : Canonical ctx old) :
    Canonical ctx [0, 255, 0] ∧
    publish.run ctx (inputs id (.opaqueBytes [0, 255, 0])) state =
      .ok ([("disclosedBytes", .opaqueBytes [0, 255, 0])], written state [0, 255, 0]) ∧
    readBytes.run ctx [] (written state [0, 255, 0]) =
      .ok ([("payload", .opaqueBytes [0, 255, 0])], written state [0, 255, 0]) := by
  have valid : Canonical ctx [0, 255, 0] := by rfl
  exact ⟨valid, published modulus caseOk valid present oldValid,
    readback modulus valid state⟩

theorem empty (modulus : ctx.modulus = Field.modulus) (caseOk : id ≤ 255)
    {state : LedgerState} {old : List Nat}
    (present : state.cells.lookup "bytes" = some (.opaqueBytes old))
    (oldValid : Canonical ctx old) :
    publish.run ctx (inputs id (.opaqueBytes [])) state =
      .ok ([("disclosedBytes", .opaqueBytes [])], written state []) :=
  published (bs := []) modulus caseOk (by rfl) present oldValid

/-- The schedule has one unconditional public write. For an admitted public
case identifier and a well-typed initial Cell the authorized release is the
entire canonical provider reply, including its length. Rejection yields no
chain observation. The policy trusts the host to bind the requested case to
its typed reply. Provider traffic, host errors, logs, timing, fees and proof
metadata lie outside this source observer. -/
def release (raw : Value) : Option (List Nat) := raw.as .opaqueBytes

structure ChainObservation where
  caseId : Nat
  outputs : EvalEnv
  rootValue : Option Value

def observe (id : Nat) : Except String (EvalEnv × LedgerState) → Option ChainObservation
  | .error _ => none
  | .ok (outputs, next) => some ⟨id, outputs, next.cells.lookup "bytes"⟩

def allowed (id : Nat) (bs : List Nat) : ChainObservation :=
  ⟨id, [("disclosedBytes", .opaqueBytes bs)], some (.opaqueBytes bs)⟩

theorem authorized (modulus : ctx.modulus = Field.modulus) (caseOk : id ≤ 255)
    {state : LedgerState} {old : List Nat}
    (present : state.cells.lookup "bytes" = some (.opaqueBytes old))
    (oldValid : Canonical ctx old) (raw : Value) :
    observe id (publish.run ctx (inputs id raw) state) = (release raw).map (allowed id) := by
  cases h : release raw with
  | none => rw [malformed_rejected modulus caseOk h]; rfl
  | some bs =>
    have typed : raw = .opaqueBytes bs ∧ Canonical ctx bs := by
      unfold release at h
      cases raw <;> try contradiction
      next bytes =>
        change (if SourceEffects.canonicalValue ctx .opaqueBytes bytes then some bytes
          else none) = some bs at h
        split at h <;> try contradiction
        cases h
        exact ⟨rfl, by assumption⟩
    rw [typed.1, published modulus caseOk typed.2 present oldValid]
    rfl

theorem two_run (modulus : ctx.modulus = Field.modulus) (caseOk : id ≤ 255)
    {left right : LedgerState} {l r : List Nat}
    (leftPresent : left.cells.lookup "bytes" = some (.opaqueBytes l)) (leftValid : Canonical ctx l)
    (rightPresent : right.cells.lookup "bytes" = some (.opaqueBytes r)) (rightValid : Canonical ctx r)
    {a b : Value} (same : release a = release b) :
    observe id (publish.run ctx (inputs id a) left) =
      observe id (publish.run ctx (inputs id b) right) := by
  rw [authorized modulus caseOk leftPresent leftValid,
    authorized modulus caseOk rightPresent rightValid, same]

theorem altered_binding (modulus : ctx.modulus = Field.modulus) (caseOk : id ≤ 255)
    (valid : Canonical ctx bs) {state : LedgerState} {old other : List Nat}
    (present : state.cells.lookup "bytes" = some (.opaqueBytes old))
    (oldValid : Canonical ctx old) (different : bs ≠ other) :
    observe id (publish.run ctx (inputs id (.opaqueBytes bs)) state) ≠ some (allowed id other) := by
  rw [authorized modulus caseOk present oldValid, release, unpack valid]
  intro h
  exact different (by simpa [allowed] using h)

end OpaqueByteWitnessDisclosure
