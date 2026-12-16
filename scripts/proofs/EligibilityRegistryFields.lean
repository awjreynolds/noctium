import proofs.EligibilityRegistryOperation
import proofs.EscrowVaultAddress

open Lean Noctium Noctium.Verification NativeRelation

private def readFields (path : String) : IO (Scalar × List (List String)) := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let (raw, actual) ← IO.ofExcept (fromJson? (α := String × List (List String)) json)
  let some n := raw.toNat? | throw (IO.userError "expected a decimal field")
  unless toString n == raw && n < Field.modulus do
    throw (IO.userError "noncanonical field")
  return (scalar n, actual)

/-- Compare both verified transcripts, preserving group boundaries. -/
def main (args : List String) : IO Unit := do
  let [registry, vault] := args | throw (IO.userError "expected registry and vault transcripts")
  let (tag, actual) ← readFields registry
  let groups := EligibilityRegistryRelation.groups (scalar 7) tag Bool.false
  let ops := EligibilityRegistryImpact.operations (scalar 7) tag Bool.false
  unless groups == NativeState.groups ops && groups.length == 12 && groups.flatten.length == 38 do
    throw (IO.userError "registry transcript mismatch")
  unless actual == groups.map (fun g => g.map fun x => toString x.val) do
    throw (IO.userError "verified registry fields differ from Lean")
  IO.println "Verified registry transcript matches Lean (12 groups, 38 fields)"
  let (commitment, payout) ← readFields vault
  -- Distinct bytes make both byte order and limb order observable.
  let addr : EscrowVaultAddress.Address :=
    ⟨List.range 32, by simp, by intro b hb; simp at hb; omega⟩
  let expected := EscrowVaultGroups.groups (EscrowVaultAddress.high addr)
    (EscrowVaultAddress.low addr) EscrowVaultSelector.low
    commitment (scalar 42) zero (scalar 7)
  unless payout == expected.map (fun g => g.map fun x => toString x.val) do
    throw (IO.userError "verified vault fields differ from Lean")
  IO.println "Verified vault transcript matches Lean (27 groups, 85 fields)"
