import ObserverEvidence
import proofs.ConfidentialTokenMintActivityPrivacy
import proofs.ConfidentialTokenMintChainTokenEffects

open Lean Noctium OpenZeppelinPort

set_option pp.fullNames true
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.universes true
set_option pp.maxSteps 1000000

run_cmd ObserverEvidence.emit (ObserverEvidence.historical ++ [
  ("pair.token-frame", [``ConfidentialTokenMintChainObserver.committed_source_token_frame]),
  ("mint.processor-activity", [
    ``ConfidentialTokenMintActivityPrivacy.accepted_schedule,
    ``ConfidentialTokenMintActivityPrivacy.schedule_two_run_iff,
    ``ConfidentialTokenMintActivityPrivacy.linked_schedule_redundant,
    ``ConfidentialTokenMintActivityPrivacy.publishing_schedule_on_refusal])])
