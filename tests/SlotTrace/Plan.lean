import examples.EitherKey.Contract
import proofs.SlotTrace

namespace SlotTraceTest

def read (name : String) (ty : Noctium.Ty) : Noctium.Entrypoint :=
  { EitherKey.entrypoints[0]'(by decide) with effects := [.readCell name "value" ty] }

example : SlotTrace.cellReads EitherKey.state (read "renamed" (.bytes 32)) =
    .error "renamed" := rfl

example : SlotTrace.cellReads EitherKey.state (read "A" (.bytes 20)) = .error "A" := rfl

example : SlotTrace.cellReads EitherKey.state (read "A" .native) = .error "A" := rfl

example : SlotTrace.cellReads EitherKey.state (read "B" (.uint 255)) = .error "B" := rfl

end SlotTraceTest
