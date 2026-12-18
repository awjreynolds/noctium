import proofs.EligibilityEscrow
import Noctium.Verification.ArtifactBytes
import Noctium.Verification.NativeRelationJson
import Noctium.Verification.NativeState
import Noctium.Verification.ImpactScheduleComparison

namespace Noctium.EligibilityEscrowArtifact

open Lean Verification NativeRelation NativeState

private def ref := Operand.reference
private def lit (n : Nat) := Operand.immediate (scalar n)
private def impact (fields : List Operand) := Instruction.impact (.immediate one) fields

private def pushRow (storage : _root_.Bool) (value : Operand) : Instruction :=
  impact [lit (if storage then 17 else 16), lit 1, lit 1, lit (Field.modulus - 2), value]

private def popRow (value : Operand) : Instruction :=
  impact [lit 12, lit 1, lit (Field.modulus - 2), value]

private def readRows (slot : Nat) (name : String) : List Instruction :=
  [impact [lit 48], impact [lit 80, lit 1, lit (Field.modulus - 2), lit slot], popRow (ref name)]

private def writeRows (slot : Nat) (value : Operand) : List Instruction :=
  [pushRow Bool.false (lit slot), pushRow Bool.true value, impact [lit 145]]

def program : Program :=
  ⟨[.input .public "%input_beneficiary", .input .public "%input_tag",
    .input .private "%input_credential",
    .hash [lit 17, ref "%input_credential", ref "%input_beneficiary"] "%v0",
    .testEq (ref "%v0") (ref "%input_tag") "%v1", .assert (ref "%v1"),
    .input .public "%input_registered", .input .public "%input_funded",
    .bits (ref "%input_funded") 64, .input .public "%input_previousCredit",
    .bits (ref "%input_previousCredit") 64,
    .testEq (ref "%input_registered") (ref "%input_tag") "%v2", .assert (ref "%v2"),
    .testEq (ref "%input_funded") (.immediate zero) "%v3",
    .testEq (ref "%v3") (.immediate zero) "%v4", .assert (ref "%v4"),
    .testEq (ref "%input_previousCredit") (.immediate zero) "%v5", .assert (ref "%v5"),
    pushRow Bool.false (ref "%input_beneficiary"), popRow (ref "%input_beneficiary"),
    pushRow Bool.false (ref "%input_tag"), popRow (ref "%input_tag")] ++
    readRows 0 "%input_registered" ++ readRows 1 "%input_funded" ++
    readRows 2 "%input_previousCredit" ++ writeRows 1 (.immediate zero) ++
    writeRows 2 (ref "%input_funded") ++ writeRows 3 (ref "%input_beneficiary") ++ [.output []],
    0, Bool.true⟩

private def readCell (slot : Nat) (value : Scalar) : List Op :=
  [.dup, .index slot Bool.false, .popeq (field value)]

private def writeCell (slot : Nat) (value : Scalar) : List Op :=
  [.push (field (scalar slot)) Bool.false, .push (field value) Bool.true, .insert 1]

def operations (beneficiary tag registered locked prior : Scalar) : List Op :=
  [.push (field beneficiary) Bool.false, .popeq (field beneficiary),
   .push (field tag) Bool.false, .popeq (field tag)] ++
  readCell 0 registered ++ readCell 1 locked ++ readCell 2 prior ++
  writeCell 1 zero ++ writeCell 2 locked ++ writeCell 3 beneficiary

def streams (beneficiary tag credential registered locked prior : Scalar) : InputStreams :=
  ⟨[beneficiary, tag, registered, locked, prior], [credential]⟩

private def isAuthorized (hash : Hash) (beneficiary tag credential registered locked prior : Scalar) : Prop :=
  hash [scalar 17, credential, beneficiary] = tag ∧ registered = tag ∧
  locked.val < 2 ^ 64 ∧ locked ≠ zero ∧ prior = zero

set_option maxHeartbeats 1000000 in
theorem circuit_sound (hash : Hash) (beneficiary tag credential registered locked prior : Scalar)
    (w : Assignment) (rows : List (List Scalar))
    (sat : CircuitSatisfies hash program (streams beneficiary tag credential registered locked prior) w rows) :
    isAuthorized hash beneficiary tag credential registered locked prior ∧
    rows = NativeState.groups (operations beneficiary tag registered locked prior) := by
  have publicAt : [w "%input_beneficiary", w "%input_tag", w "%input_registered",
    w "%input_funded", w "%input_previousCredit"] = [beneficiary, tag, registered, locked, prior] :=
    sat.publicInputs
  have privateAt : w "%input_credential" = credential := List.cons.inj sat.privateInputs |>.1
  simp only [List.cons.injEq, and_true] at publicAt
  obtain ⟨beneficiaryAt, tagAt, registeredAt, fundedAt, priorAt⟩ := publicAt
  have constraints := sat.instructions
  simp [program, readRows, writeRows, pushRow, popRow, impact, Instruction.Holds,
    ref, Operand.read, lit, privateAt, beneficiaryAt, tagAt, registeredAt, fundedAt, priorAt] at constraints
  obtain ⟨hashed, hashTest, hashPass, width, _priorWidth, registrationTest, registrationPass,
    fundingZero, fundingTest, fundingPass, priorTest, priorPass⟩ := constraints
  have hashEq := test_eq_assert_sound _ _ _ hashTest hashPass
  rw [hashed] at hashEq
  have fundingNonzero : locked ≠ zero := by
    intro empty
    have expected := test_eq_assert_sound _ _ _ fundingTest fundingPass
    simp [empty, bit] at fundingZero
    exact zero_ne_one (expected.symm.trans fundingZero)
  refine ⟨⟨hashEq, test_eq_assert_sound _ _ _ registrationTest registrationPass, width,
    fundingNonzero, test_eq_assert_sound _ _ _ priorTest priorPass⟩, ?_⟩
  rw [← sat.groups]
  simp only [program, pushRow, popRow, readRows, writeRows, impact, Program.groups,
    List.cons_append, List.nil_append, List.filterMap_cons, List.filterMap_nil, ref, Operand.read,
    List.map_cons, List.map_nil, beneficiaryAt, tagAt, registeredAt, fundedAt, priorAt]
  rfl

private def releaseWitness (beneficiary tag credential registered funded prior : Scalar) : Assignment
  | "%input_beneficiary" => beneficiary
  | "%input_tag" | "%v0" => tag
  | "%input_credential" => credential
  | "%input_registered" => registered
  | "%input_funded" => funded
  | "%input_previousCredit" => prior
  | "%v1" | "%v2" | "%v4" | "%v5" => one
  | _ => zero

set_option maxHeartbeats 1000000 in
theorem circuit_complete (hash : Hash) (beneficiary tag credential registered locked prior : Scalar)
    (authorized : isAuthorized hash beneficiary tag credential registered locked prior) :
    ∃ w, CircuitSatisfies hash program (streams beneficiary tag credential registered locked prior) w
      (NativeState.groups (operations beneficiary tag registered locked prior)) := by
  obtain ⟨eligible, registration, fundedWidth, nonempty, priorZero⟩ := authorized
  let w := releaseWitness beneficiary tag credential registered locked prior
  have sat : CircuitSatisfies hash program (streams beneficiary tag credential registered locked prior) w
      (program.groups w) := by
    refine ⟨?_, rfl, rfl, rfl⟩
    simp [program, readRows, writeRows, pushRow, popRow, impact, Instruction.Holds, ref,
      Operand.read, lit, w, releaseWitness, bit, eligible, registration, fundedWidth, nonempty,
      priorZero, zero_ne_one.symm]
    decide
  exact ⟨w, (circuit_sound hash beneficiary tag credential registered locked prior w _ sat).2 ▸ sat⟩

def decodeCircuit (bytes : ArtifactBytes.Bytes) :=
  (ArtifactBytes.parse bytes).bind NativeRelationJson.decode


def entering (registered locked prior payee : Scalar) : Machine :=
  ⟨[.vector [.cell (field registered), .cell (field locked), .cell (field prior), .cell (field payee)]], []⟩

def paid (beneficiary tag registered locked prior : Scalar) : Machine :=
  {entering registered zero locked beneficiary with
    reads := [beneficiary, tag, registered, locked, prior].map field}

set_option maxHeartbeats 1000000 in
/-- Transaction acceptance requires authenticating all three stored reads.
The four call-preamble rows contribute two observations and leave the stack intact. -/
theorem impact_execution (beneficiary tag registered locked prior seenRegistered seenLocked seenPrior payee : Scalar) :
    run (operations beneficiary tag seenRegistered seenLocked seenPrior)
      (entering registered locked prior payee) =
    if seenRegistered = registered ∧ seenLocked = locked ∧ seenPrior = prior then
      some (paid beneficiary tag registered locked prior)
    else none := by
  unfold operations readCell writeCell entering
  simp only [List.cons_append, List.nil_append]
  rw [run_push, run_popeq, ite_eq_left rfl, run_push, run_popeq, ite_eq_left rfl]
  change run (.dup :: .index 0 Bool.false :: .popeq (field seenRegistered) :: _) _ = _
  rw [run_dup, run_index_vector _ _ _ (.cell (field registered)) _ _ _ rfl,
        ite_eq_right (by decide : Bool.false ≠ Bool.true)]
  change run (.popeq (field seenRegistered) :: _) ⟨.cell (field registered) :: _, _⟩ = _
  rw [run_popeq]
  by_cases registryEq : seenRegistered = registered
  · subst seenRegistered
    rw [ite_eq_left rfl]
    change run (.dup :: .index 1 Bool.false :: .popeq (field seenLocked) :: _) _ = _
    rw [run_dup, run_index_vector _ _ _ (.cell (field locked)) _ _ _ rfl,
        ite_eq_right (by decide : Bool.false ≠ Bool.true)]
    change run (.popeq (field seenLocked) :: _) ⟨.cell (field locked) :: _, _⟩ = _
    rw [run_popeq]
    by_cases fundingEq : seenLocked = locked
    · subst seenLocked
      rw [ite_eq_left rfl]
      change run (.dup :: .index 2 Bool.false :: .popeq (field seenPrior) :: _) _ = _
      rw [run_dup, run_index_vector _ _ _ (.cell (field prior)) _ _ _ rfl,
        ite_eq_right (by decide : Bool.false ≠ Bool.true)]
      change run (.popeq (field seenPrior) :: _) ⟨.cell (field prior) :: _, _⟩ = _
      rw [run_popeq]
      by_cases creditEq : seenPrior = prior
      · subst seenPrior
        rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl, rfl⟩]
        rfl
      · simp [Ne.symm creditEq, creditEq]
    · simp [Ne.symm fundingEq, fundingEq]
  · simp [Ne.symm registryEq, registryEq]

set_option maxHeartbeats 1000000 in
/-- Link the artifact relation and its Impact transcript to the actual source
release. The proof assumes the supplied source and native hash functions agree. -/
theorem circuit_ledger_refines_source (bytes : ArtifactBytes.Bytes) (hash : Hash)
    (ctx : EvalContext) (hashes : HashAgreement ctx hash)
    (beneficiary tag credential registered locked prior seenRegistered seenLocked seenPrior oldPayee : Scalar)
    (w : Assignment) (rows : List (List Scalar)) (after : Machine)
    (decoded : decodeCircuit bytes = .ok program)
    (p : Program) (parsed : decodeCircuit bytes = .ok p)
    (sat : CircuitSatisfies hash p (streams beneficiary tag credential seenRegistered seenLocked seenPrior) w rows)
    (ran : run (operations beneficiary tag seenRegistered seenLocked seenPrior)
      (entering registered locked prior oldPayee) = some after) :
    rows = NativeState.groups (operations beneficiary tag registered locked prior) ∧
    after = paid beneficiary tag registered locked prior ∧
    EligibilityEscrowProof.release.run ctx
      (EligibilityEscrowProof.inputs beneficiary.val tag.val credential.val)
      (EligibilityEscrowProof.escrow registered.val locked.val prior.val oldPayee.val) =
      .ok ([], EligibilityEscrowProof.escrow registered.val 0 locked.val beneficiary.val) := by
  have sameProgram : p = program := Except.ok.inj (parsed.symm.trans decoded)
  subst p
  have relation := circuit_sound hash beneficiary tag credential seenRegistered seenLocked
    seenPrior w rows sat
  rw [impact_execution] at ran
  split at ran
  · rename_i observed
    obtain ⟨sameRegistered, sameLocked, samePrior⟩ := observed
    subst seenRegistered seenLocked seenPrior
    obtain ⟨⟨eligible, registration, fundingWidth, positive, unspent⟩, transcript⟩ := relation
    have canonical : EligibilityEscrowProof.Canonical ctx beneficiary.val tag.val credential.val :=
      ⟨hashes.modulus, by simpa only [hashes.modulus] using beneficiary.isLt,
        by simpa only [hashes.modulus] using tag.isLt,
        by simpa only [hashes.modulus] using credential.isLt⟩
    have registeredOk : registered.val < ctx.modulus := by simpa only [hashes.modulus] using registered.isLt
    have width : locked.val ≤ EligibilityEscrowProof.maxAmount := by
      unfold EligibilityEscrowProof.maxAmount
      omega
    have creditWidth : prior.val ≤ EligibilityEscrowProof.maxAmount := by
      rw [unspent]
      decide
    have verified := hashes.calls (scalar 17) credential beneficiary
    rw [eligible] at verified
    have nonzero : locked.val ≠ 0 := fun h => positive (Fin.ext h)
    refine ⟨transcript, (Option.some.inj ran).symm, ?_⟩
    apply (EligibilityEscrowProof.release_iff canonical registeredOk width creditWidth oldPayee.val
      [] (EligibilityEscrowProof.escrow registered.val 0 locked.val beneficiary.val)).mpr
    exact ⟨verified, congrArg Fin.val registration, nonzero, congrArg Fin.val unspent, rfl, rfl⟩
  · contradiction


namespace Impact

open ImpactWireDecoder ImpactScheduledAgreement ImpactOperationAgreement ImpactExpressionEvaluation

def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

def environment (beneficiary tag registered funded previous : Scalar) : EvalEnv :=
  [("funded", .uint (2 ^ 64 - 1) funded.val),
   ("previousCredit", .uint (2 ^ 64 - 1) previous.val),
   ("beneficiary", .native beneficiary.val),
   ("tag", .native tag.val), ("registered", .native registered.val)]

private def reference (name : String) : Json :=
  Json.mkObj [("name", .str name), ("tag", .str "reference")]

private def asNative (value : Json) : Json :=
  Json.mkObj [("tag", .str "cast"), ("type", .str "Native"), ("value", value)]

private def uintZero : Json :=
  Json.mkObj [("maximum", .str (toString (2 ^ 64 - 1 : Nat))), ("tag", .str "uint"),
    ("value", .str (toString (0 : Nat)))]

private def constant (value : Nat) : Json :=
  Json.mkObj [("tag", .str "constant"), ("value", .str (toString value))]

private def index (slot : Nat) : Json :=
  Json.mkObj [("op", .str "index"), ("pushPath", .bool Bool.false), ("slot", toJson slot)]

private def popeq (expr : Json) : Json :=
  Json.mkObj [("alignment", .str "field"), ("expression", expr), ("op", .str "popeq")]

private def push (expr : Json) (storage : _root_.Bool) : Json :=
  Json.mkObj [("alignment", .str "field"), ("expression", expr),
    ("op", .str "push"), ("storage", .bool storage)]

private def insertOne : Json :=
  Json.mkObj [("n", toJson (1 : Nat)), ("op", .str "insert")]


private def readJson (slot : Nat) (expression : Json) : List Json :=
  [Json.mkObj [("op", .str "dup")], index slot, popeq expression]

private def writeJson (slot : Nat) (expression : Json) : List Json :=
  [push (constant slot) Bool.false, push expression Bool.true, insertOne]

def referencePlan : Json :=
  Json.mkObj [("operations", toJson (
    [push (reference "beneficiary") Bool.false, popeq (reference "beneficiary"),
     push (reference "tag") Bool.false, popeq (reference "tag")] ++
    readJson 0 (reference "registered") ++
    readJson 1 (asNative (reference "funded")) ++
    readJson 2 (asNative (reference "previousCredit")) ++
    writeJson 1 (asNative uintZero) ++ writeJson 2 (asNative (reference "funded")) ++
    writeJson 3 (reference "beneficiary")))]

private def schedule : List ScheduledOperation :=
  [⟨none, .push Bool.false "field" (reference "beneficiary")⟩,
   ⟨none, .popeq "field" (reference "beneficiary")⟩,
   ⟨none, .push Bool.false "field" (reference "tag")⟩, ⟨none, .popeq "field" (reference "tag")⟩,
   ⟨none, .dup⟩, ⟨none, .index 0 Bool.false none⟩,
   ⟨none, .popeq "field" (reference "registered")⟩,
   ⟨none, .dup⟩, ⟨none, .index 1 Bool.false none⟩,
   ⟨none, .popeq "field" (asNative (reference "funded"))⟩,
   ⟨none, .dup⟩, ⟨none, .index 2 Bool.false none⟩,
   ⟨none, .popeq "field" (asNative (reference "previousCredit"))⟩,
   ⟨none, .push Bool.false "field" (constant 1)⟩,
   ⟨none, .push Bool.true "field" (asNative uintZero)⟩, ⟨none, .insert 1⟩,
   ⟨none, .push Bool.false "field" (constant 2)⟩,
   ⟨none, .push Bool.true "field" (asNative (reference "funded"))⟩, ⟨none, .insert 1⟩,
   ⟨none, .push Bool.false "field" (constant 3)⟩,
   ⟨none, .push Bool.true "field" (reference "beneficiary")⟩, ⟨none, .insert 1⟩]

private theorem decoded : decodePlanOperations referencePlan = .ok schedule := by
  with_unfolding_all rfl

private theorem nativeRead (name : String) (env : EvalEnv) (value : Scalar)
    (lookup : env.lookup name = some (.native value.val)) :
    evaluateAligned 2 context env "field" (reference name) = some (field value) := by
  have decodedName : ImpactExpressionNode.decode (reference name) =
      .ok (.reference name) := by with_unfolding_all rfl
  have found : ImpactExpressionEvaluation.evaluate 2 context env (reference name) =
      some (.native value.val) := by
    rw [evaluate_decoded 1 context env decodedName]
    simp [evaluateNode, evaluateReference, lookup, ImpactScalarPrimitives.canonical,
      context, value.isLt]
  have canonical : scalar value.val = value := Fin.ext (scalar_no_wrap _ value.isLt)
  unfold evaluateAligned
  rw [found]
  change some (field (scalar value.val)) = _
  rw [canonical]

private theorem amountRead (name : String) (env : EvalEnv) (value : Scalar)
    (lookup : env.lookup name = some (.uint (2 ^ 64 - 1) value.val))
    (width : value.val < 2 ^ 64) :
    evaluateAligned 2 context env "field" (asNative (reference name)) = some (field value) := by
  have decodedCast : ImpactExpressionNode.decode (asNative (reference name)) =
      .ok (.cast "Native" (reference name)) := by with_unfolding_all rfl
  have decodedName : ImpactExpressionNode.decode (reference name) =
      .ok (.reference name) := by with_unfolding_all rfl
  have limit : 2 ^ 64 - 1 ≤ ScalarPolicy.maxUint := by decide
  have bounded : value.val ≤ 2 ^ 64 - 1 := by omega
  have canonical : ImpactScalarPrimitives.canonical context.modulus
      (.uint (2 ^ 64 - 1) value.val) = Bool.true := by
    simp only [ImpactScalarPrimitives.canonical, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨limit, bounded⟩, value.isLt⟩
  have found : ImpactExpressionEvaluation.evaluate 1 context env (reference name) =
      some (.uint (2 ^ 64 - 1) value.val) := by
    rw [evaluate_decoded 0 context env decodedName]
    simp [evaluateNode, evaluateReference, lookup, canonical]
  have cast : ImpactExpressionEvaluation.evaluate 2 context env (asNative (reference name)) =
      some (.native value.val) := by
    rw [evaluate_decoded 1 context env decodedCast]
    simp only [evaluateNode, found]
    change ImpactScalarPrimitives.cast context.modulus .native (.uint (2 ^ 64 - 1) value.val) = _
    simp [ImpactScalarPrimitives.cast, canonical, ImpactScalarPrimitives.scalarNumber?,
      ImpactScalarPrimitives.nativeLiteral, show value.val < context.modulus from value.isLt]
    rfl
  unfold evaluateAligned
  rw [cast]
  change some (field (scalar value.val)) = _
  rw [show scalar value.val = value from Fin.ext (scalar_no_wrap _ value.isLt)]

private theorem slotOperand (env : EvalEnv) (slot : Nat) (bound : slot < context.modulus) :
    evaluateAligned 2 context env "field" (constant slot) = some (field (scalar slot)) := by
  have decodedLiteral : ImpactExpressionNode.decode (constant slot) =
      .ok (.native (toString slot)) := by with_unfolding_all rfl
  unfold evaluateAligned
  rw [evaluate_decoded 1 context env decodedLiteral]
  simp only [evaluateNode, ImpactDecimal.parseCanonical_toString, Bind.bind, Option.bind_some,
    ImpactScalarPrimitives.nativeLiteral, ite_eq_left bound]
  rfl

private theorem cleared (env : EvalEnv) :
    evaluateAligned 2 context env "field" (asNative uintZero) = some (field zero) := by
  have decodedCast : ImpactExpressionNode.decode (asNative uintZero) =
      .ok (.cast "Native" uintZero) := by with_unfolding_all rfl
  have decodedZero : ImpactExpressionNode.decode uintZero =
      .ok (.uint (toString (2 ^ 64 - 1 : Nat)) (toString (0 : Nat))) := by with_unfolding_all rfl
  unfold evaluateAligned
  rw [evaluate_decoded 1 context env decodedCast]
  simp only [evaluateNode, evaluate_decoded 0 context env decodedZero,
    ImpactDecimal.parseCanonical_toString]
  rfl


set_option maxHeartbeats 1000000 in
theorem evaluate (raw : Json) (matched : ImpactScheduleComparison.«matches» 4 raw referencePlan = Bool.true)
    (beneficiary tag registered funded previous : Scalar)
    (fundedWidth : funded.val < 2 ^ 64) (previousWidth : previous.val < 2 ^ 64) :
    ImpactPlanAgreement.evaluatePlan 2 context (environment beneficiary tag registered funded previous) raw =
      some (operations beneficiary tag registered funded previous) := by
  let env := environment beneficiary tag registered funded previous
  have funds := amountRead "funded" env funded (by rfl) fundedWidth
  have prior := amountRead "previousCredit" env previous (by rfl) previousWidth
  have payee := nativeRead "beneficiary" env beneficiary (by rfl)
  have digest := nativeRead "tag" env tag (by rfl)
  have saved := nativeRead "registered" env registered (by rfl)
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched 2 context env (fun _ => none)).1]
  unfold ImpactPlanAgreement.evaluatePlan
  rw [decoded]
  change (schedule.mapM (evaluateScheduledOperation 2 context env)).map List.flatten = _
  simp only [schedule, List.mapM_cons, List.mapM_nil, evaluateScheduledOperation,
    evaluateActivityGuard, Option.getD_none, ite_true, evaluateOperation,
    funds, prior, payee, digest, saved, slotOperand env 1 (by decide), slotOperand env 2 (by decide),
    slotOperand env 3 (by decide), cleared]
  rfl

def decodePlan (bytes : ArtifactBytes.Bytes) := ArtifactBytes.parse bytes

private def sameHeader (raw : Json) : _root_.Bool :=
  let amount := toJson "UIntRange<18446744073709551616>"
  let header := json% {
    "schemaVersion":1, "target":"midnight-ledger-9-zkir-3.2.1",
    "targetProfile":$(toJson TargetProfile.selected321),
    "contractName":"EligibilityEscrow","entrypoint":"release",
    "nativeCircuitFile":"EligibilityEscrow.release.zkir",
    "circuit":{"name":"proveEligibility","inputs":[
      {"name":"beneficiary","type":"Native","visibility":"public"},
      {"name":"tag","type":"Native","visibility":"public"},
      {"name":"credential","type":"Native","visibility":"private"}],
      "outputs":[],"constraints":[{"tag":"eq","left":{"tag":"poseidon2","domain":"17",
        "left":$(reference "credential"),"right":$(reference "beneficiary")},
        "right":$(reference "tag")}]},
    "guards":[{"tag":"eq","left":$(reference "registered"),"right":$(reference "tag")},
      {"tag":"eq","left":{"tag":"eq","left":$(asNative (reference "funded")),
        "right":$(constant 0)},"right":{"tag":"bool","value":false}},
      {"tag":"eq","left":$(asNative (reference "previousCredit")),"right":$(constant 0)}],
    "state":[{"kind":{"cell":"Native"},"name":"eligibilityTag"},
      {"kind":{"cell":$(amount)},"name":"locked"},
      {"kind":{"cell":$(amount)},"name":"credited"},
      {"kind":{"cell":"Native"},"name":"payee"}],
    "reads":[{"name":"beneficiary","type":"Native"},{"name":"tag","type":"Native"},
      {"name":"registered","type":"Native"},
      {"name":"funded","type":$(amount)},{"name":"previousCredit","type":$(amount)}]}
  match header.getObj? with
  | .ok fields => fields.toList.all fun (key, value) =>
      ((raw.getObjVal? key).toOption.map Json.compress) == some value.compress
    |>.and (match raw.getObj? with
      | .ok rawFields => rawFields.toList.length == fields.toList.length + 1
      | .error _ => Bool.false)
  | .error _ => Bool.false

def matchesPlan (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  match decodePlan bytes with
  | .error _ => Bool.false
  | .ok raw => sameHeader raw && ImpactScheduleComparison.«matches» 4 raw referencePlan

theorem run_bytes (bytes : ArtifactBytes.Bytes) (checked : matchesPlan bytes = Bool.true)
    (beneficiary tag registered funded previous : Scalar)
    (fundedWidth : funded.val < 2 ^ 64) (previousWidth : previous.val < 2 ^ 64)
    (initial : Machine) :
    ImpactPlanAgreement.runPlanBytes 2 context (environment beneficiary tag registered funded previous)
      bytes initial = run (operations beneficiary tag registered funded previous) initial := by
  unfold matchesPlan decodePlan at checked
  split at checked
  · contradiction
  · rename_i raw parsed
    have matched := (Bool.and_eq_true_iff.mp checked).2
    have evaluated := evaluate raw matched beneficiary tag registered funded previous fundedWidth previousWidth
    simp only [ImpactPlanAgreement.runPlanBytes, parsed, Except.toOption, Bind.bind, Option.bind, evaluated]

end Impact


/-- The circuit supplies the validated read widths. The actual Impact bytes
supply the schedule whose accepted execution determines the source successor. -/
theorem artifacts_refine_source (planBytes callBytes : ArtifactBytes.Bytes)
    (hash : Hash) (ctx : EvalContext) (hashes : HashAgreement ctx hash)
    (beneficiary tag credential registered locked prior seenRegistered seenLocked seenPrior oldPayee : Scalar)
    (programFromBytes : Program) (w : Assignment) (rows : List (List Scalar)) (after : Machine)
    (planMatches : Impact.matchesPlan planBytes = Bool.true)
    (callMatches : decodeCircuit callBytes = .ok program)
    (callDecoded : decodeCircuit callBytes = .ok programFromBytes)
    (sat : CircuitSatisfies hash programFromBytes
      (streams beneficiary tag credential seenRegistered seenLocked seenPrior) w rows)
    (ran : ImpactPlanAgreement.runPlanBytes 2 Impact.context
      (Impact.environment beneficiary tag seenRegistered seenLocked seenPrior) planBytes
      (entering registered locked prior oldPayee) = some after) :
    rows = NativeState.groups (operations beneficiary tag registered locked prior) ∧
    after = paid beneficiary tag registered locked prior ∧
    EligibilityEscrowProof.release.run ctx
      (EligibilityEscrowProof.inputs beneficiary.val tag.val credential.val)
      (EligibilityEscrowProof.escrow registered.val locked.val prior.val oldPayee.val) =
      .ok ([], EligibilityEscrowProof.escrow registered.val 0 locked.val beneficiary.val) := by
  have sameProgram : programFromBytes = program := Except.ok.inj (callDecoded.symm.trans callMatches)
  subst programFromBytes
  have facts := (circuit_sound hash beneficiary tag credential seenRegistered seenLocked seenPrior w rows sat).1
  have priorWidth : seenPrior.val < 2 ^ 64 := by
    rw [facts.2.2.2.2]
    decide
  rw [Impact.run_bytes planBytes planMatches beneficiary tag seenRegistered seenLocked seenPrior
    facts.2.2.1 priorWidth] at ran
  exact circuit_ledger_refines_source callBytes hash ctx hashes beneficiary tag credential registered locked prior
    seenRegistered seenLocked seenPrior oldPayee w rows after callMatches program callMatches sat ran

def checkCircuit (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  decide ((decodeCircuit bytes).toOption = some program)

theorem checkedCircuit_decodes {bytes : ArtifactBytes.Bytes}
    (checked : checkCircuit bytes = Bool.true) :
    decodeCircuit bytes = .ok program := by
  unfold checkCircuit at checked
  cases found : decodeCircuit bytes <;> simp_all [Except.toOption]


/-- A successful canonical source call supplies the inputs and ledger reads for
both decoded artifacts. The source result fixes the exact resulting state. -/
theorem source_executes_artifacts (planBytes callBytes : ArtifactBytes.Bytes)
    (hash : Hash) (ctx : EvalContext) (hashes : HashAgreement ctx hash)
    (beneficiary tag credential registered locked prior oldPayee : Scalar)
    (outputs : EvalEnv) (after : LedgerState)
    (fundedWidth : locked.val < 2 ^ 64) (priorWidth : prior.val < 2 ^ 64)
    (planMatches : Impact.matchesPlan planBytes = Bool.true)
    (callMatches : checkCircuit callBytes = Bool.true)
    (sourceOk : EligibilityEscrowProof.release.run ctx
      (EligibilityEscrowProof.inputs beneficiary.val tag.val credential.val)
      (EligibilityEscrowProof.escrow registered.val locked.val prior.val oldPayee.val) =
      .ok (outputs, after)) :
    ∃ p w,
      decodeCircuit callBytes = .ok p ∧
      CircuitSatisfies hash p (streams beneficiary tag credential registered locked prior) w
        (NativeState.groups (operations beneficiary tag registered locked prior)) ∧
      ImpactPlanAgreement.runPlanBytes 2 Impact.context
        (Impact.environment beneficiary tag registered locked prior) planBytes
        (entering registered locked prior oldPayee) = some (paid beneficiary tag registered locked prior) ∧
      outputs = [] ∧ after = EligibilityEscrowProof.escrow registered.val 0 locked.val beneficiary.val := by
  have canonical : EligibilityEscrowProof.Canonical ctx beneficiary.val tag.val credential.val :=
    ⟨hashes.modulus, by simpa only [hashes.modulus] using beneficiary.isLt,
      by simpa only [hashes.modulus] using tag.isLt,
      by simpa only [hashes.modulus] using credential.isLt⟩
  have registeredOk : registered.val < ctx.modulus := by simpa only [hashes.modulus] using registered.isLt
  have funds : locked.val ≤ EligibilityEscrowProof.maxAmount := by
    unfold EligibilityEscrowProof.maxAmount
    omega
  have previous : prior.val ≤ EligibilityEscrowProof.maxAmount := by
    unfold EligibilityEscrowProof.maxAmount
    omega
  obtain ⟨sourceHash, registration, positive, unspent, noOutputs, afterEq⟩ :=
    (EligibilityEscrowProof.release_iff canonical registeredOk funds previous oldPayee.val outputs after).mp sourceOk
  have modeledHash := hashes.calls (scalar 17) credential beneficiary
  change ctx.poseidon2 17 credential.val beneficiary.val =
    .ok (hash [scalar 17, credential, beneficiary]).val at modeledHash
  have eligible : hash [scalar 17, credential, beneficiary] = tag :=
    Fin.ext (Except.ok.inj (modeledHash.symm.trans sourceHash))
  have authorized : isAuthorized hash beneficiary tag credential registered locked prior :=
    ⟨eligible, Fin.ext registration, fundedWidth,
      fun exhausted => positive (congrArg Fin.val exhausted), Fin.ext unspent⟩
  obtain ⟨w, sat⟩ := circuit_complete hash beneficiary tag credential registered locked prior authorized
  refine ⟨program, w, checkedCircuit_decodes callMatches, sat, ?_, noOutputs, afterEq⟩
  rw [Impact.run_bytes planBytes planMatches beneficiary tag registered locked prior fundedWidth priorWidth,
    impact_execution, ite_eq_left ⟨rfl, rfl, rfl⟩]

end Noctium.EligibilityEscrowArtifact
