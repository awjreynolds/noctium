import Noctium.Claim

open Noctium

private def caps : Capabilities := {poseidon2 := true, stateMaps := true}

#guard match Claim.contract {} with
  | .ok c => match c.validate caps with | .ok _ => true | _ => false
  | _ => false
#guard match Claim.relation {depth := 4} with
  | .ok c => c.inputs.length == 4 + 4 * 2
  | _ => false
#guard match Claim.relation {depth := 0} with | .error message => message == "claim Merkle depth must be positive" | _ => false
#guard match Claim.relation {depth := 9} with | .error message => message == "claim Merkle depth exceeds compiler profile bound" | _ => false
#guard match ({leaf := 1, node := 1, nullifier := 3} : Claim.Domains).validate with
  | .error message => message == "claim hash domains must be distinct" | _ => false
#guard match ({leaf := Field.modulus} : Claim.Domains).validate with
  | .error message => message == "noncanonical Native field value" | _ => false
#guard match Claim.initialState Field.modulus 1 with | .error message => message == "noncanonical Native field value" | _ => false

-- Policy-only tests deliberately omit cryptography. They exercise state guards,
-- not eligibility or proof validity. The cryptographic relation fails without
-- an independently qualified Poseidon implementation.
private def ctx : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "no qualified hash oracle in policy test"
}
private def env : EvalEnv := [("root", .native 7), ("campaign", .native 8), ("nullifier", .native 9)]
private def policy : Except String (List Effect) := do
  let c ← Claim.contract {}
  match c.entrypoints with
  | [e] => pure e.effects
  | _ => throw "invalid claim builder"

#guard match policy, Claim.initialState 7 8 with
  | .ok effects, .ok state => match runEffects ctx effects env state with
    | .ok next => match runEffects ctx effects env next with | .error message => message == "state map key already present" | _ => false
    | _ => false
  | _, _ => false
#guard match policy, Claim.initialState 6 8 with
  | .ok effects, .ok state => match runEffects ctx effects env state with
    | .error message => message == "state transition guard failed" | _ => false
  | _, _ => false
#guard match policy, Claim.initialState 7 6 with
  | .ok effects, .ok state => match runEffects ctx effects env state with
    | .error message => message == "state transition guard failed" | _ => false
  | _, _ => false
#guard match Claim.relation {} with
  | .ok c => match c.run ctx [
      ("root", .native 7), ("campaign", .native 8), ("suppliedNullifier", .native 9),
      ("secret", .native 10), ("sibling0", .native 11), ("sibling1", .native 12),
      ("direction0", .bool false), ("direction1", .bool true)] with
    | .error "no qualified hash oracle in policy test" => true
    | _ => false
  | _ => false

private def domainError (domains : Claim.Domains) : Option String :=
  match domains.validate with
  | .error message => some message
  | .ok _ => none

#guard domainError {node := Field.modulus} == some "noncanonical Native field value"
#guard domainError {nullifier := Field.modulus} == some "noncanonical Native field value"
#guard domainError {nullifier := 1} == some "claim hash domains must be distinct"
#guard domainError {nullifier := 2} == some "claim hash domains must be distinct"
#guard (Claim.Config.validate {depth := 8}).isOk
#guard match Claim.initialState 1 Field.modulus with
  | .error message => message == "noncanonical Native field value"
  | _ => false

#guard match Claim.relation {depth := 1} with
  | .ok c =>
    c.inputs.filterMap (fun i => if i.visibility == .«private» then some i.name else none) ==
      ["secret", "sibling0", "direction0"] &&
    match c.constraints, c.outputs with
    | [_, .eq (.poseidon2 3 (.ref "secret") (.ref "campaign")) (.ref "suppliedNullifier")],
      [⟨"nullifier", .native, .ref "suppliedNullifier", _⟩] => true
    | _, _ => false
  | _ => false

#guard match policy, Claim.initialState 7 8 with
  | .ok effects, .ok state => match runEffects ctx effects env state with
    | .ok next => next.maps.lookup "spent" == some [(.native 9, .bool true)]
    | _ => false
  | _, _ => false
