import ObserverEvidence
import proofs.ConfidentialTokenMintRelease
import proofs.ConfidentialTokenMintRefusalObserver

open Lean OpenZeppelinPort

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

run_cmd ObserverEvidence.emit [
  ("mint.membership-guard", [
    ``ConfidentialTokenMintRelease.changed_guard_rejected,
    ``ConfidentialTokenMintRelease.wrong_recipient_rejected]),
  ("mint.refusal-diagnostic", [
    ``ConfidentialTokenMintRefusalObserver.same_frame,
    ``ConfidentialTokenMintRefusalObserver.refusal_view,
    ``ConfidentialTokenMintRefusalObserver.recipient_diagnostics,
    ``ConfidentialTokenMintRefusalObserver.hidden_refusals])]
