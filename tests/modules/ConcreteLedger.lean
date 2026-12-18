import Noctium.Verification

/- The generated ModuleLedger calls the partial module specializer. Its length
does not reduce in the kernel, so a Fin index cannot be justified by reduction.
Keep this explicit source model separate. The runner compares the elaborated
declarations and all emitted ledger files. Neither check proves elaboration. -/
namespace ModuleLedgerFixture
open Noctium

def shared := "nlm_10050450035032114194_state_0"
def other := "nlm_725578888040161805_state_0"

def identityCircuit (name : String) (ty : Ty) : Circuit := {
  name
  inputs := [{name := "value", ty, visibility := .public}]
  outputs := [{
    name := "result"
    ty
    value := .letE "$helper0" (.ref (ty := ty) "value") (.ref "$helper0")}]
}

def reader : Entrypoint := {
  name := "againRead"
  circuit := identityCircuit "nlm_6651428669748636745_circuit_0" .native
  effects := [.readCell shared "observed" .native,
    .require (.eq (.ref (ty := .native) "observed") (.ref "value"))]
  effectSpans := [{}, {}]
}

def update (name : String) : Entrypoint := {
  name
  circuit := identityCircuit "nlm_10050450035032114194_circuit_1" .native
  effects := [.writeCell shared .native (.ref "result")]
  effectSpans := [{}]
}

def different : Entrypoint := {
  name := "differentUpdate"
  circuit := identityCircuit "nlm_725578888040161805_circuit_1" (.uint 255)
  effects := [.writeCell other (.uint 255) (.ref "result")]
  effectSpans := [{}]
}

def concrete : Contract := {
  name := "ModuleLedger"
  state := [{name := shared, kind := .cell .native}, {name := other, kind := .cell (.uint 255)}]
  entrypoints := [reader, update "againUpdate", different, update "firstUpdate"]
}
end ModuleLedgerFixture
