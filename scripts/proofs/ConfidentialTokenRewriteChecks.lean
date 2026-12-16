import proofs.BoundedScalarsProcessorReuse

/-! Check the hypotheses of lowerings_preserve on each token operation.
This does not execute unsupported rows or assert upstream VM correspondence. -/
open Noctium Noctium.Backend Noctium.Backend.RangeDedup
open Noctium.BoundedScalarsProcessorReuse
open OpenZeppelinPort ConfidentialTokenMintProcessorComparison

private def instructions (ep : Entrypoint) (mode : Zkir.Rewrites) : IO (Array Lean.Json) := do
  let .ok j := Zkir.lowerEntrypoint ConfidentialToken.state ep mode
    | throw (IO.userError s!"lowering rejected {ep.name}")
  let .ok rows := Native.arrayField j "instructions"
    | throw (IO.userError s!"missing instructions for {ep.name}")
  return rows

def main : IO Unit := do
  let operations := ConfidentialToken.entrypoints
  unless operations.length == 16 && (operations.map (·.name)).eraseDups.length == 16 do
    throw (IO.userError "expected sixteen distinct token entrypoints")
  let mut total := 0
  let mut saved := 0
  for ep in operations do
    let rows ← instructions ep .disabled
    unless rows.toList.all (checkReads scalarRow) && checkComparisons rows.toList do
      throw (IO.userError s!"rewrite decoding check failed for {ep.name}")
    let ranged := run rows
    let normal ← instructions ep .rangeAndAssertions
    let optimized ← instructions ep .includingComparisons
    unless normal == removeDuplicateAssertions ranged &&
        optimized == removeDuplicateAssertions (reuseComparisons ranged) do
      throw (IO.userError s!"production rewrite mismatch for {ep.name}")
    total := total + rows.size
    saved := saved + (rows.size - ranged.size)
    IO.println s!"{ep.name}: {rows.size} raw, {ranged.size} after ranges, {normal.size} default, {optimized.size} opt-in"
  IO.println s!"Verified rewrite premises for {operations.length} operations, {total} original rows, {saved} range checks removed"
