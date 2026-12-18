import proofs.SDKPersistence
import Lean

open Lean Noctium.SDKPersistence

run_cmd do
  let env ← getEnv
  for root in [``first_write_iff, ``predecessor_iff, ``retry_iff, ``first_retry, ``zero_refused,
      ``stale_changed_refused, ``advance_iff, ``lost_ack_retry, ``written_in_range,
      ``exhausted_refused, ``submitted_race] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing SDK journal persistence theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- Compare exact decoded record bytes, including a change in trailing whitespace.
private def verify : Except String Unit := do
  let bytes : Bytes := [123, 125]
  let changed := bytes ++ [32]
  let first : Entry := ⟨1, bytes⟩
  let next : Entry := ⟨2, changed⟩
  let last : Entry := ⟨maxRevision, bytes⟩
  let before : Entry := ⟨maxRevision - 1, changed⟩
  for (actual, wanted) in [
      (persistSubmitted true first (some 1) changed, Decision.written next),
      (persistSubmitted true next (some 2) changed, .retained 2),
      (persist true none none bytes, Decision.written first),
      (persist true (some first) none bytes, .retained 1),
      (persist true (some first) (some 1) bytes, .retained 1),
      (persist true (some first) (some 1) changed, .written next),
      (persist true (some next) (some 1) changed, .retained 2),
      (persist true (some before) (some before.revision) bytes, .written last),
      (persist true (some last) (some before.revision) bytes, .retained maxRevision),
      (persist true (some last) (some maxRevision) bytes, .retained maxRevision)] do
    unless decide (actual = wanted) do
      throw "incorrect journal revision after write or retry"
  for actual in [
      persistSubmitted true next (some 1) changed,
      persistSubmitted true first none bytes,
      persist false none none bytes,
      persist false (some first) none bytes,
      persist true none (some 0) bytes,
      persist true (some first) (some 0) bytes,
      persist true (some first) none changed,
      persist true (some first) (some 2) bytes,
      persist true (some next) none changed,
      persist true (some next) (some 1) bytes,
      persist true (some last) (some (maxRevision - 2)) bytes,
      persist true (some last) (some maxRevision) changed] do
    unless decide (actual = .refused) do
      throw "invalid journal request escaped refusal"

def main : IO Unit := do
  IO.ofExcept verify
  IO.println "SDK journal persistence checked 11 theorems, 10 writes or retries and 12 refusals."
