import ObserverEvidence
import proofs.ConfidentialTokenMintCommittedReleasePrivacy

open Lean OpenZeppelinPort

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

run_cmd ObserverEvidence.emit [
  ("mint.committed-release", [
    ``ConfidentialTokenMintCommittedRelease.source_view_exact,
    ``ConfidentialTokenMintCommittedRelease.refused,
    ``ConfidentialTokenMintCommittedRelease.crossed_recipient_refused,
    ``ConfidentialTokenMintCommittedRelease.two_run_iff])]
