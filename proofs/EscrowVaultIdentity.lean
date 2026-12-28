import proofs.EscrowVaultExecution

namespace Noctium.EscrowVaultIdentity

open Lean Verification ArtifactBytes EscrowVaultRelation
open EligibilityRegistryIdentity (fileBytes)
open EligibilityEscrowCompositionProof (vault selector)

def planJson (plan : Backend.Impact.Plan) : Json :=
  Compiler.nativePlanJson TargetProfile.current `EscrowVault EscrowVault.state
    EscrowVault.constructor (Passes.pruneEntrypoint vault) plan Bool.false []

private def ref (name : String) : Json := json% {"tag":"reference","name":$(toJson name)}

private def claim : Json :=
  let args := ["opening", "beneficiary", "tag"]
  let names := ["_noctium_call_0_0", "_noctium_call_1_0", "_noctium_call_2_0"]
  let bindings := names.zip (args.map ref)
  json% {"op":"claimcontractcall", "address":$(ref "target"),
    "entryPointHash":{"tag":"bytes32Literal","values":$(toJson selector)},
    "commitment":{"tag":"lets","bindings":$(toJson bindings),
      "body":{"tag":"transientHash","values":$(toJson (names.map ref))}}}

def route : List Json :=
  [json% {"op":"dup"}, json% {"op":"index","pushPath":false,"slot":0},
   json% {"op":"popeq","alignment":"bytes32","expression":$(ref "target")}, claim]

def rows (j : Json) := ((j.getObjValAs? (List Json) "operations").toOption.getD [])

def suffix (raw : Json) : Json := json% {"operations":$(toJson ((rows raw).drop 4))}

private def zeroTest (name : String) : Json :=
  json% {"tag":"eq","left":$(ref name),
         "right":{"tag":"uint","maximum":"18446744073709551615","value":"0"}}

def reference (tailPlan : Json) : Json :=
  let input := fun (name : String) => json% {"name":$(toJson name),"type":"Native","visibility":"private"}
  let inputs := ["opening","beneficiary","tag"].map input
  let amount := toJson "UIntRange<18446744073709551616>"
  let limb := toJson ("UIntRange<" ++ toString (2^248 : Nat) ++ ">")
  json% {
    "schemaVersion":2,"target":"midnight-ledger-10-zkir-4.0.0-rc.2",
    "targetProfile":$(toJson TargetProfile.current),
    "contractName":"EscrowVault","entrypoint":"release","nativeCircuitFile":"EscrowVault.release.zkir",
    "stateLayout":$(NativeRelationJson.checkedLayout),
    "constructor":{"parameters":[
      {"name":"registry","type":"Bytes<32>"},
      {"name":"locked","type":"UIntRange<18446744073709551616>"}],
      "initializers":[
      {"state":"registry","type":"Bytes<32>",
       "value":{"kind":"scalarExpression","expression":$(ref "registry")}},
      {"state":"locked","type":"UIntRange<18446744073709551616>",
       "value":{"kind":"scalarExpression","expression":$(ref "locked")}}]},
    "state":[{"kind":{"cell":"Bytes<32>"},"name":"registry"},
      {"kind":{"cell":$(amount)},"name":"locked"},{"kind":{"cell":$(amount)},"name":"credited"},
      {"kind":{"cell":"Native"},"name":"payee"}],
    "circuit":{"sharedBindings":[],"name":"escrowClaimInputs","inputs":$(toJson inputs),"outputs":[],"constraints":[]},
    "guards":[{"tag":"eq","left":$(zeroTest "funded"),"right":{"tag":"bool","value":false}},
      $(zeroTest "previousCredit")],
    "reads":[{"name":"target","type":"Bytes<32>","projections":[
      {"name":"_noctium_bytes_target_0","type":"UIntRange<256>"},
      {"name":"_noctium_bytes_target_1","type":$(limb)}]},
      {"name":"funded","type":$(amount)},{"name":"previousCredit","type":$(amount)}],
    "operations":$(toJson (route ++ rows tailPlan))}

def matchesPlan (tailPlan raw : Json) : _root_.Bool :=
  ((rows raw).take 4).map Json.compress == route.map Json.compress &&
  ImpactScheduleComparison.«matches» 4 (suffix raw) tailPlan

def check (tailPlan : Json) (plan call : ArtifactBytes.Bytes) : _root_.Bool :=
  checked call && (plan == fileBytes (reference tailPlan).compress) &&
  matchesPlan tailPlan (ArtifactBytes.tree plan) &&
  match lowering with
  | .error _ => Bool.false
  | .ok (p, z) => plan == fileBytes (planJson p).compress && call == fileBytes z.pretty

theorem certified {tailPlan : Json} {plan call : ArtifactBytes.Bytes} (ok : check tailPlan plan call = Bool.true) :
    checked call = Bool.true ∧ plan = fileBytes (reference tailPlan).compress ∧
    ((rows (ArtifactBytes.tree plan)).take 4).map Json.compress = route.map Json.compress ∧
    ImpactScheduleComparison.«matches» 4 (suffix (ArtifactBytes.tree plan)) tailPlan = Bool.true ∧
    ∃ p z, lowering = .ok (p, z) ∧ plan = fileBytes (planJson p).compress ∧
      call = fileBytes z.pretty := by
  simp only [check, matchesPlan, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨c, same⟩, head, tail⟩, emitted⟩ := ok
  refine ⟨c, same, head, tail, ?_⟩
  split at emitted
  · contradiction
  · rename_i p z eq
    exact ⟨p, z, eq, by simpa only [Bool.and_eq_true, beq_iff_eq] using emitted⟩

end Noctium.EscrowVaultIdentity
