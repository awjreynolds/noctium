import proofs.EitherKeyRules

namespace EitherKeyAddedAfterFreeze

open EitherKeyRules
open Noctium.Verification

def ViewDependsOnStateForEachHash (circuit : ArtifactBytes.Bytes) : Prop :=
  ∀ H, ∃ view : Switch → View, ∀ hash s run, Runs circuit H hash s run → run.view = view s

theorem frozen_implies_each {circuit : ArtifactBytes.Bytes}
    (rule : ViewDependsOnStateAlone circuit) : ViewDependsOnStateForEachHash circuit :=
  let ⟨view, fixed⟩ := rule
  fun H => ⟨view, fixed H⟩

end EitherKeyAddedAfterFreeze
