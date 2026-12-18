import proofs.SDKDeploymentReceipt
import Lean

open Lean Noctium.SDKDeploymentReceipt

run_cmd do
  let env ← getEnv
  for root in [``published_projection, ``attempt_erased, ``audit_iff, ``accepted_pair,
      ``after_start, ``inclusion_fixed, ``head_fixed_at_height, ``reassignment_iff,
      ``crossed_node_rejected, ``distinct_runs, ``duplicate_rejected, ``relabelling_invisible,
      ``corpus_permutation_iff] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing SDK deployment receipt theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- Symbols stand for decoded public hashes. All four isolated ledgers share
-- the same contract address and heights, so neither distinguishes the host.
private def sample (tag : String) : Pair :=
  ⟨⟨⟨"Deploy", tag ++ "d", "address", ⟨2, tag ++ "2", deployedState⟩, tag ++ "dx", 3⟩,
      ⟨3, tag ++ "3"⟩⟩,
    ⟨⟨"Call", tag ++ "c", "address", ⟨5, tag ++ "5", calledState⟩, tag ++ "cx", 1⟩,
      ⟨6, tag ++ "6"⟩⟩⟩

private def ledger (tag : String) : Node :=
  let pair := sample tag
  { tip := 7
    block := fun h => if h ≤ 7 then some (tag ++ toString h) else none
    verified := fun tx =>
      if tx = tag ++ "d" then some pair.deployment.included
      else if tx = tag ++ "c" then some pair.call.included
      else none
    cold := fun address hash =>
      if address ≠ "address" then none
      else if hash ∈ [tag ++ "2", tag ++ "3", tag ++ "4"] then some (1482, deployedState)
      else if hash ∈ [tag ++ "5", tag ++ "6", tag ++ "7"] then some (1482, calledState)
      else none }

private def verify : Except String Unit := do
  let tags := ["a", "b", "c", "d"]
  for tag in tags do
    for other in tags do
      unless audit (ledger tag) (sample other) == (tag == other) do
        throw "crossed worker or mode escaped its ledger"
  let p := sample "a"
  let q := sample "b"
  let d := p.deployment
  let c := p.call
  let n := ledger "a"
  let rest := [sample "c", sample "d"]
  let heads := (p :: q :: rest).map heights
  unless decide (Corpus (p :: q :: rest) heads) && decide (Corpus (q :: p :: rest) heads) do
    throw "host labels inferred from equal-height reports"
  let later := { q.call.included.snapshot with height := 6, blockHash := "b6" }
  for changed in [{ q.call with included := { q.call.included with snapshot := later } },
      { q.call with head := ⟨7, "b7"⟩ }] do
    let shifted := { q with call := changed }
    let slots := (p :: shifted :: rest).map heights
    unless decide (Corpus (p :: shifted :: rest) slots) &&
        !(decide (Corpus (shifted :: p :: rest) slots)) do
      throw "crossed reports with different heights escaped"
  for i in [{ q.call.included with transaction := d.included.transaction },
            { q.call.included with extrinsicHash := c.included.extrinsicHash }] do
    let changed := { q with call := { q.call with included := i } }
    unless decide (Local changed) && !(decide (Unique (p :: changed :: rest))) do
      throw "a reused transaction or extrinsic escaped the corpus check"
  if decide (Unique [p, q, sample "c", p]) then throw "repeated run escaped"
  -- A matching historical head need not be the tip or even the head used
  -- by this particular worker. Both alternatives are canonical here.
  for candidate in [⟨{ d with head := ⟨2, "a2"⟩ }, c⟩, ⟨{ d with head := ⟨4, "a4"⟩ }, c⟩,
      ⟨d, { c with head := ⟨7, "a7"⟩ }⟩] do
    unless audit n candidate do throw "valid canonical replacement head rejected"
  for i in [{ c.included with event := "Deploy" },
      { c.included with transaction := d.included.transaction },
      { c.included with extrinsicHash := d.included.extrinsicHash },
      { c.included with address := "other" },
      { c.included with snapshot := { c.included.snapshot with stateHash := deployedState } },
      { c.included with snapshot := { c.included.snapshot with height := 0 } },
      { c.included with snapshot := { c.included.snapshot with height := 3 } },
      { c.included with snapshot := { c.included.snapshot with height := 7 } },
      { c.included with snapshot := { c.included.snapshot with blockHash := d.head.blockHash } }] do
    if decide (Local ⟨d, { c with included := i }⟩) then throw "invalid pair shape escaped"
  for candidate in ([⟨c, d⟩, ⟨d, { c with head := ⟨5, "a6"⟩ }⟩,
      ⟨d, { c with head := ⟨6, "a5"⟩ }⟩, ⟨d, { c with head := ⟨6, "a2"⟩ }⟩] : List Pair) do
    if decide (Local candidate) then throw "invalid event or block relationship escaped"
  for i in [{ c.included with transaction := q.call.included.transaction },
      { c.included with extrinsicHash := q.call.included.extrinsicHash },
      { c.included with extrinsicIndex := 2 },
      { c.included with snapshot := { c.included.snapshot with blockHash := "b5" } },
      { c.included with snapshot := { c.included.snapshot with height := 4 } }] do
    let changed : Pair := ⟨d, { c with included := i }⟩
    unless decide (Local changed) && !(audit n changed) do
      throw "mixed inclusion did not require independent authentication"
  for candidate in ([⟨d, q.call⟩, ⟨q.deployment, c⟩, ⟨d, { c with head := ⟨6, "b6"⟩ }⟩] : List Pair) do
    unless decide (Local candidate) && !(audit n candidate) do
      throw "crossed public fields escaped their node"
  if audit { n with tip := 5 } p then throw "unfinalized head accepted"
  for atHash in ["a2", "a3", "a5", "a6"] do
    for replacement in [none, some (1482, "other"), some (1481, deployedState),
        some (1481, calledState)] do
      let wrong := { n with cold := fun a h => if h == atHash then replacement else n.cold a h }
      if audit wrong p then throw "missing, truncated or incorrect cold state accepted"

def main : IO Unit := do
  IO.ofExcept verify
  IO.println "SDK deployment receipts checked 13 theorems, four isolated runs, crossed reports, mixed fields and cold states."
