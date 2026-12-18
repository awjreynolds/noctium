import ObserverEvidence
import proofs.ConfidentialTokenMintRelease

open Lean OpenZeppelinPort

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

run_cmd ObserverEvidence.emit [
  ("mint.membership-guard", [
    ``ConfidentialTokenMintRelease.changed_guard_rejected,
    ``ConfidentialTokenMintRelease.wrong_recipient_rejected])]
