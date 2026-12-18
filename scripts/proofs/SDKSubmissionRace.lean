import proofs.SDKSubmissionRace

open Noctium.SDKPersistence Noctium.SDKPersistence.Driver Noctium.SDKPersistence.SubmissionRace

-- The first client wins the storage race. Both later clients present revision 1.
-- Give the losing clients every reply class, including a spurious success.
def main : IO Unit := do
  let mut count := 0
  for retry in [false, true] do
    for reply in [Reply.ok, .missing, .crossed, .digest, .zero, .future, .stale] do
      for later in [Reply.ok, .missing, .crossed, .digest, .zero, .future, .stale] do
        let (store, traces) := compete 1 [2] ⟨1, [1]⟩ [⟨retry, reply⟩, ⟨false, later⟩, ⟨true, later⟩]
        let expected : Stop := if reply = .ok then .handoff else .submittedError
        unless store = ⟨2, [2]⟩ ∧ traces.map Trace.stop = [expected, .submittedError, .submittedError] ∧
            traces.map Trace.retry = [if retry then .automatic else .none, .none, .automatic] do
          throw (IO.userError "unexpected trace")
        count := count + 1
  unless count = 98 do throw (IO.userError "incomplete submission schedules")
  IO.println s!"{count} three-client schedules passed"
