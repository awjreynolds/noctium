import tests.BinderInScope
import proofs.EffectCallExact

/-! The certificate for state effects refuses a binder whose name is already in scope, in a circuit
output and in a state write. The bytes come from the same program with another name. -/

open Noctium BinderInScope

private def covered (program : String → Entrypoint) (name : String) : _root_.Bool :=
  EffectCall.check Store.state (program name) (bytes (program "m"))

#guard [inCircuit, inEffect].all (covered · "m")
#guard [inCircuit, inEffect].all (!covered · "n")
