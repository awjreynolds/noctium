import ObserverEvidence
import proofs.ConfidentialTokenMintDustObserver

open Lean Noctium OpenZeppelinPort

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

run_cmd ObserverEvidence.emit [
  ("mint.funded-dust", [
    ``ConfidentialTokenMintDustObserver.projected_report_bounds,
    ``ConfidentialTokenMintDustObserver.committed_observation,
    ``ConfidentialTokenMintDustObserver.refused,
    ``ConfidentialTokenMintDustObserver.crossed_transaction_refused,
    ``ConfidentialTokenMintDustObserver.observed_spend_covers_required,
    ``ConfidentialTokenMintDustObserver.committed_two_run_iff,
    ``ConfidentialTokenMintDustObserver.same_pair_different_spend_count,
    ``ConfidentialTokenMintDustObserver.development_spend_boundary])]
