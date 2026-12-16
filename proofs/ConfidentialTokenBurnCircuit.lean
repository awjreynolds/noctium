import proofs.ConfidentialTokenBurnReadCircuit
import proofs.ConfidentialTokenBurnFromNativeDerivation

namespace OpenZeppelinPort.ConfidentialTokenBurn.Circuit

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness inputNames isImpact impactFields impactSkip)
open ConfidentialTokenBurnFrom.FullCircuit (pick lift outputs impacts)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step sharedRows)
open ConfidentialTokenBurnFrom.NativeBytes (Block)
open ConfidentialTokenMintImpactGroups (concreteGroups)

def caller := ["%input__noctium_bytes32_accountId_high", "%input__noctium_bytes32_accountId_low31"]
def decode := ConfidentialTokenBurnFrom.Relation.decodeFor 516 caller

def decodeBytes (bytes : ArtifactBytes.Bytes) : Except String (List Step) :=
  (ArtifactBytes.parseWithLimit (96 * 1024) bytes).bind decode

def publicNames := caller ++ ["%input_balanceC1X", "%input_balanceC1Y", "%input_balanceC2X",
  "%input_balanceC2Y", "%input_isInitialized", "%input_registered", "%input_senderKey_x",
  "%input_senderKey_y", "%input_oldBalance_c1x", "%input_oldBalance_c1y",
  "%input_oldBalance_c2x", "%input_oldBalance_c2y", "%input_oldSupply"]

def identity : Block := ⟨6, 9, 10, 216⟩
def secret : Block := ⟨8, 72, 74, 278⟩
def seed : Block := ⟨10, 141, 138, 347⟩
def privateNames := ["%input_value"] ++
  [identity, secret, seed].flatMap (fun b => (List.range 32).map b.byteName) ++ ["%input_$helper14"]

def combined : Program :=
  ⟨ReadCircuit.fragment.instructions ++ Settlement.fragment.instructions, 2, Bool.true⟩

def readIndices := List.range 4 ++ List.range' 6 4 ++ List.range' 450 10 ++ List.range' 462 41
def settlementIndices := [4, 5, 342, 460, 461] ++ List.range' 503 12

abbrev Layout (steps : List Step) : Prop :=
  outputs steps = [caller.map Operand.reference] ∧
  inputNames (sharedRows steps) .public = publicNames ∧
  inputNames (sharedRows steps) .private = privateNames ∧
  (sharedRows steps).filter isImpact = impacts combined ∧
  pick steps readIndices = ReadCircuit.fragment.instructions.map lift ∧
  pick steps settlementIndices = Settlement.fragment.instructions.map lift

variable {ctx : EvalContext} {hash : Hash} {w : Witness}
  {steps : List Step} {streams : InputStreams}

def privateTape (cost : Nat) (owner key entropy : List Nat) (balance : Nat) :=
  [cost] ++ owner ++ key ++ entropy ++ [balance]

theorem ordered (layout : Layout steps)
    (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams) :
    streams.privateValues.map Fin.val =
      privateTape (w.native "%input_value").val (identity.bytes w) (secret.bytes w)
        (seed.bytes w) (w.native "%input_$helper14").val := by
  rw [sat.privateInputs, layout.2.2.1]
  with_unfolding_all rfl

def tape (p : Program) (a : Assignment) : InputStreams :=
  ⟨p.inputValues .public a, p.inputValues .private a⟩

theorem projections (layout : Layout steps)
    (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams) :
    CircuitSatisfies hash ReadCircuit.fragment (tape ReadCircuit.fragment w.native) w.native
      (ReadCircuit.fragment.groups w.native) ∧
    CircuitSatisfies hash Settlement.fragment (tape Settlement.fragment w.native) w.native
      (Settlement.fragment.groups w.native) := by
  obtain ⟨_, _, _, _, reads, writes⟩ := layout
  exact ⟨⟨(ConfidentialTokenBurnFrom.FullCircuit.projected_checks
    (p := ReadCircuit.fragment) sat reads).rows, rfl, rfl, rfl⟩,
    ⟨(ConfidentialTokenBurnFrom.FullCircuit.projected_checks
    (p := Settlement.fragment) sat writes).rows, rfl, rfl, rfl⟩⟩

def operations (a : Assignment) (account : List Nat) :=
  ReadCircuit.operations a account ++ Settlement.ops (a "%input_oldSupply")
    (scalar ((a "%input_oldSupply").val - (a "%input_value").val))
    account (ReadCircuit.successor a)

theorem transcript (layout : Layout steps)
    (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams)
    {account : List Nat} (key : ConfidentialTokenBurnFrom.NativeEscrow.KeyAgreement
      w.native "accountId" account) :
    (sharedRows steps).filterMap (impactFields w.native) =
      (operations w.native account).flatMap concreteGroups ∧
    (sharedRows steps).filterMap (impactSkip w.native) = List.replicate 34 none ∧
    streams.publicValues = ReadCircuit.publicTape account (ReadCircuit.supplied w.native)
      (w.native "%input_oldSupply") ∧
    streams.privateValues = privateNames.map w.native ∧
    (outputs steps).flatMap (fun args => args.map (·.read w.native)) = caller.map w.native := by
  obtain ⟨reads, writes⟩ := projections layout sat
  obtain ⟨fields, skips⟩ := ConfidentialTokenBurnFrom.FullCircuit.filter_observations
    (sharedRows steps) w.native
  obtain ⟨groups, guards⟩ := ConfidentialTokenBurnFrom.FullCircuit.program_observations combined w.native
  rw [fields, skips, layout.2.2.2.1, groups, guards, layout.1, sat.publicInputs, sat.privateInputs,
    layout.2.1, layout.2.2.1]
  refine ⟨?_, rfl, ?_, rfl, rfl⟩
  · unfold operations
    rw [ReadCircuit.transcript reads writes key]
    exact List.filterMap_append
  · rw [← ReadCircuit.public_inputs reads writes key]
    rfl

end OpenZeppelinPort.ConfidentialTokenBurn.Circuit
