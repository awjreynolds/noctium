import proofs.EligibilityEscrowPair

open Lean Noctium Noctium.Verification NativeRelation NativeState
open EligibilityEscrowPair (Artifacts Request)
open EligibilityEscrowAuthenticated (Child childFromCall)

/-! Fixed synthetic scalar replay of the checked emitted artifacts. The two
source-independent machines execute emitted Impact. The decoded ZKIR checks
concrete assignments using a sum oracle. Child admission and the atomic install
of both staged machines model the host boundary. -/

private def fixtureHash : Hash := fun words => scalar ((words.map Fin.val).sum)

private def request : Request := ⟨scalar 11, scalar 7, scalar 33, scalar 9⟩

private def registryAddress : EscrowVaultAddress.Address :=
  ⟨2 :: List.replicate 31 0, by decide, by decide⟩

private structure Owners where
  registry : Machine
  vault : Machine

private def funded : Owners :=
  ⟨EligibilityRegistryImpact.initial request.beneficiary request.tag Bool.false,
   EscrowVaultPayout.initial (.cell (field zero)) (scalar 42) zero zero⟩

private def slot (machine : Machine) (index : Nat) (stored : Scalar → Cell := field) :
    Except String Scalar := do
  let [.vector slots] := machine.stack | throw "expected one public state vector"
  let some (.cell held) := slots[index]? | throw s!"missing cell at slot {index}"
  unless held == stored held.value do throw s!"wrong alignment at slot {index}"
  return held.value

private def spent (owners : Owners) : Except String _root_.Bool := do
  let used ← slot owners.registry 2 (sized 1)
  if used == zero then return Bool.false
  if used == one then return Bool.true
  throw "invalid registry flag"

private def instructionHolds (assignment : Assignment) (instruction : Instruction) : _root_.Bool :=
  @decide (instruction.Holds fixtureHash assignment) (by
    cases instruction <;> unfold Instruction.Holds <;> infer_instance)

private def registryAssignment (registered registeredTag : Scalar) (used : _root_.Bool) : Assignment
  | "%input_credential" => request.credential
  | "%input_beneficiary" => request.beneficiary
  | "%input_tag" => request.tag
  | "%input_registeredBeneficiary" => registered
  | "%input_registeredTag" => registeredTag
  | "%input_spent" => bit used
  | "%v0" => fixtureHash [scalar 17, request.credential, request.beneficiary]
  | "%v1" => bit (fixtureHash [scalar 17, request.credential, request.beneficiary] == request.tag)
  | "%v2" => bit (registered == request.beneficiary)
  | "%v3" => bit (registeredTag == request.tag)
  | "%v4" => bit (!used)
  | "%v5" => one
  | _ => zero

private def compareGroups (program : Program) (assignment : Assignment) (streams : InputStreams)
    (groups : List (List Scalar)) : Except String Unit := do
  unless program.inputValues .«public» assignment == streams.publicValues &&
      program.inputValues .private assignment == streams.privateValues &&
      program.groups assignment == groups && (program.skips assignment).all Option.isNone do
    throw "decoded streams, Impact groups or skip entries changed"

private def execute (ops : List Op) (machine : Machine) : Except String Machine := do
  let some result := NativeState.run ops {machine with reads := []}
    | throw "emitted Impact operations failed"
  return result

private def attempt (registryPlan : Json) (vaultPlan : ArtifactBytes.Bytes)
    (registry vault : Program) (owners : Owners) (child : Child) :
    Except String (_root_.Bool × Owners) := do
  let registered ← slot owners.registry 0
  let registeredTag ← slot owners.registry 1
  let used ← spent owners
  let registryWires := registryAssignment registered registeredTag used
  unless registry.instructions.all (instructionHolds registryWires) do
    return (Bool.false, owners)
  let env := EligibilityRegistryImpact.environment registered registeredTag used
  let some registryOps :=
      ImpactPlanAgreement.evaluatePlan 2 EligibilityRegistryImpact.context env registryPlan
    | throw "emitted registry Impact evaluation failed"
  compareGroups registry registryWires
    (EligibilityRegistryRelation.streams request.credential registered registeredTag used)
    (NativeState.groups registryOps)
  let registryAfter ← execute registryOps owners.registry

  let locked ← slot owners.vault 1 EscrowVaultPayout.amount
  let credited ← slot owners.vault 2 EscrowVaultPayout.amount
  let hi := EscrowVaultAddress.high registryAddress
  let lo := EscrowVaultAddress.low registryAddress
  let vaultWires := EscrowVaultRelation.assignment fixtureHash request.opening request.beneficiary
    request.tag hi lo locked credited
  unless vault.instructions.all (instructionHolds vaultWires) do
    return (Bool.false, owners)
  let selector := vaultWires "%v62"
  let digest := vaultWires "%v63"
  let some vaultOps := EscrowVaultOperation.evaluate vaultPlan locked credited request.beneficiary
    | throw "emitted vault payout Impact evaluation failed"
  compareGroups vault vaultWires
    (EscrowVaultGuards.streams request.opening request.beneficiary request.tag hi lo locked credited)
    (EscrowVaultExecution.prefixGroups hi lo selector digest ++ NativeState.groups vaultOps)
  let claim := EscrowVaultAddress.observedClaim registryAddress selector digest
  let expected : Child := ⟨claim.target, claim.selector, claim.commitment,
    request.beneficiary.val, request.tag.val⟩
  if child ≠ expected then return (Bool.false, owners)
  let vaultAfter ← execute vaultOps owners.vault
  return (Bool.true, ⟨registryAfter, vaultAfter⟩)

private def row (accepted : _root_.Bool) (owners : Owners) : Except String Json := do
  let used ← spent owners
  let locked ← slot owners.vault 1 EscrowVaultPayout.amount
  let credited ← slot owners.vault 2 EscrowVaultPayout.amount
  let payee ← slot owners.vault 3
  return Json.mkObj [("accepted", toJson accepted), ("used", toJson used),
    ("locked", toJson locked.val), ("credited", toJson credited.val), ("payee", toJson payee.val)]

private def runSequence (artifacts : Artifacts) (reduced : _root_.Bool) : Except String Json := do
  let registry ← EligibilityRegistryIdentity.decode artifacts.registryCall
  let vault ← EligibilityRegistryIdentity.decode artifacts.vaultCall
  unless registry.arguments == ["%input_beneficiary", "%input_tag"] && vault.arguments.isEmpty do
    throw "decoded call arguments changed"
  let registryPlan ← ArtifactBytes.parse artifacts.registryPlan
  let attemptWith := attempt registryPlan artifacts.vaultPlan registry.body vault.body
  let trials := if reduced then [51, 51] else [52, 51, 51]
  let mut owners := funded
  let mut rows := #[]
  for commitment in trials do
    let child := childFromCall registryAddress.bytes request.beneficiary.val request.tag.val commitment
    let (result, updated) ← attemptWith owners child
    rows := rows.push (← row result updated)
    owners := updated
  return .arr rows

private def artifactBytes (directory : System.FilePath) (name : String) : IO ArtifactBytes.Bytes :=
  return (← IO.FS.readBinFile (directory / name)).data.toList

def main (arguments : List String) : IO Unit := do
  let (directory, reduced) ← match arguments with
    | [directory] => pure (directory, Bool.false)
    | [directory, "--reduced"] => pure (directory, Bool.true)
    | _ => throw (IO.userError "expected ARTIFACT_DIR [--reduced]")
  let registryPlan ← artifactBytes directory "EligibilityRegistry.authorize.impact.json"
  let registryCall ← artifactBytes directory "EligibilityRegistry.authorize.zkir"
  let vaultPlan ← artifactBytes directory "EscrowVault.release.impact.json"
  let vaultCall ← artifactBytes directory "EscrowVault.release.zkir"
  if registryChecked : EligibilityRegistryOperation.checked registryPlan registryCall = Bool.true then
    if vaultChecked :
        EscrowVaultIdentity.check EscrowVaultSchedule.referencePlan vaultPlan vaultCall = Bool.true then
      let artifacts : Artifacts :=
        ⟨registryPlan, registryCall, vaultPlan, vaultCall, registryChecked, vaultChecked⟩
      let rows ← IO.ofExcept (runSequence artifacts reduced)
      IO.println rows.compress
    else throw (IO.userError "vault artifact check failed")
  else throw (IO.userError "registry artifact check failed")
