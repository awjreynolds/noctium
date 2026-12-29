import Lean

/-! The source syntax understood by the two Foundation fixture checks. -/
namespace FoundationSourceSyntax

open Lean

inductive TypeSyntax where
  | native | bool | uint (bits : Nat) | uintRange (exclusive : Nat)
  deriving BEq, Repr

inductive Expression where
  | reference (name : Name)
  | number (value : Nat)
  | trueLiteral
  | add (left right : Expression)
  | equal (left right : Expression)
  | select (condition yes no : Expression)
  | poseidon (domain : Nat) (left right : Expression)
  deriving BEq, Repr

inductive CircuitStatement where
  | input (isPublic : Bool) (name : Name) (type : TypeSyntax)
  | binding (name : Name) (type : TypeSyntax) (value : Expression)
  | assertion (condition : Expression)
  | result (name : Name) (type : TypeSyntax) (value : Expression)
  deriving BEq, Repr

inductive StateField where
  | cell (name : Name) (type : TypeSyntax)
  | map (name : Name) (key value : TypeSyntax)
  | claimConstructor
  deriving BEq, Repr

inductive LedgerEffect where
  | read (field destination : Name)
  | require (condition : Expression)
  | write (field : Name) (value : Expression)
  | absent (field : Name) (key : Expression)
  | insert (field : Name) (key value : Expression)
  deriving BEq, Repr

structure Program where
  circuitName : Name
  statements : List CircuitStatement
  contractName : Name
  fields : List StateField
  entryName : Name
  entryCircuit : Name
  effects : List LedgerEffect
  deriving BEq, Repr

private def ref := Expression.reference

def boundedScalars : Program := {
  circuitName := `boundedRelation
  statements := [
    .input true `expected (.uintRange 511),
    .input false `left (.uint 8),
    .input false `right (.uint 8),
    .binding `sum (.uintRange 511) (.add (ref `left) (ref `right)),
    .assertion (.equal (ref `sum) (ref `expected)),
    .result `result (.uintRange 511) (ref `expected)]
  contractName := `BoundedScalars
  fields := [.cell `total (.uintRange 511)]
  entryName := `apply
  entryCircuit := `boundedRelation
  effects := [.read `total `old, .require (.equal (ref `old) (.number 0)), .write `total (ref `result)]
}

def privateClaim : Program := {
  circuitName := `claimRelation
  statements := [
    .input true `root .native,
    .input true `campaign .native,
    .input true `suppliedNullifier .native,
    .input false `secret .native,
    .input false `sibling0 .native,
    .input false `sibling1 .native,
    .input false `direction0 .bool,
    .input false `direction1 .bool,
    .binding `leaf .native (.poseidon 1 (ref `secret) (ref `campaign)),
    .binding `left0 .native (.select (ref `direction0) (ref `sibling0) (ref `leaf)),
    .binding `right0 .native (.select (ref `direction0) (ref `leaf) (ref `sibling0)),
    .binding `node0 .native (.poseidon 2 (ref `left0) (ref `right0)),
    .binding `left1 .native (.select (ref `direction1) (ref `sibling1) (ref `node0)),
    .binding `right1 .native (.select (ref `direction1) (ref `node0) (ref `sibling1)),
    .binding `computedRoot .native (.poseidon 2 (ref `left1) (ref `right1)),
    .binding `computedNullifier .native (.poseidon 3 (ref `secret) (ref `campaign)),
    .assertion (.equal (ref `computedRoot) (ref `root)),
    .assertion (.equal (ref `computedNullifier) (ref `suppliedNullifier)),
    .result `nullifier .native (ref `suppliedNullifier)]
  contractName := `PrivateClaim
  fields := [.cell `acceptedRoot .native, .cell `campaignId .native, .map `spent .native .bool,
    .claimConstructor]
  entryName := `claim
  entryCircuit := `claimRelation
  effects := [.read `acceptedRoot `storedRoot, .require (.equal (ref `storedRoot) (ref `root)),
    .read `campaignId `storedCampaign, .require (.equal (ref `storedCampaign) (ref `campaign)),
    .absent `spent (ref `nullifier), .insert `spent (ref `nullifier) .trueLiteral]
}

end FoundationSourceSyntax
