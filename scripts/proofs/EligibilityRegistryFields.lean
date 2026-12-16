import proofs.EligibilityRegistryOperation

open Lean Noctium Noctium.Verification NativeRelation

/-- Compare the public transcript from the verified fixture, preserving group boundaries. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected registry transcript path")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let (raw, actual) ← IO.ofExcept (fromJson? (α := String × List (List String)) json)
  let some n := raw.toNat? | throw (IO.userError "expected a decimal tag")
  unless toString n == raw && n < Field.modulus do
    throw (IO.userError "noncanonical tag")
  let groups := EligibilityRegistryRelation.groups (scalar 7) (scalar n) Bool.false
  let ops := EligibilityRegistryImpact.operations (scalar 7) (scalar n) Bool.false
  unless groups == NativeState.groups ops && groups.length == 12 && groups.flatten.length == 38 do
    throw (IO.userError "registry transcript mismatch")
  unless actual == groups.map (fun g => g.map fun x => toString x.val) do
    throw (IO.userError "verified registry fields differ from Lean")
  IO.println "Verified registry transcript matches Lean (12 groups, 38 fields)"
