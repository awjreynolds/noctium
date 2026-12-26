import Noctium.Frontend
import Noctium.Verification.CallCertificate
import Noctium.Verification.ShippedGuardedCertificate

/-! The typed program may not bind a name that is already in scope. A frontend that loses track of a
name then gives an error, and no certificate covers the program. Each refused program has the same
meaning and the same bytes as an accepted one with other names. -/

open scoped Noctium
open Noctium Noctium.Backend Noctium.Verification

namespace BinderInScope

abbrev byte : Ty := .uint 255

private def refusal (value : Expr byte) : Option String :=
  match Disclosure.origins [("n", [])] value with
  | .ok _ => none
  | .error message => some message

def bind (name : String) (value body : Expr byte) : Expr byte := .letE name value body

#guard refusal (bind "m" (.uint 255 9) (.ref "n")) == none
#guard refusal (bind "n" (.uint 255 9) (.ref "n")) == some "binder 'n' is already in scope"
#guard refusal (bind "m" (.ref "n") (bind "m" (.uint 255 9) (.ref "m"))) ==
  some "binder 'm' is already in scope"
-- A binder ends with its expression, so two operands or a value and its body may use one name.
#guard refusal (.usub (bind "m" (.uint 255 9) (.ref "m")) (bind "m" (.ref "n") (.ref "m"))) == none
#guard refusal (bind "m" (bind "m" (.uint 255 9) (.ref "m")) (.ref "m")) == none

noctium_circuit inputs where
  public n : UInt 8
end

noctium_circuit result where
  public n : UInt 8
  output r : UInt 8 := n
end

noctium_contract Store where
  cell total : UInt 8
  entry circuit uses result where
    write total := r
  end
  entry effect uses inputs where
    write total := n
  end
end

/-- The value 9 under a binder. If the binder is `n`, it hides the input. -/
def under (name : String) : Expr byte := bind name (.uint 255 9) (.ref name)

def source (name : String) : Entrypoint :=
  (Store.entrypoints.find? (·.name == name)).getD {name, circuit := {name}}

/-- The value in a circuit output. -/
def inCircuit (name : String) : Entrypoint :=
  let call := source "circuit"
  {call with circuit := {call.circuit with
    outputs := [⟨"r", byte, under name, {}⟩]}}

/-- The value in a state write. -/
def inEffect (name : String) : Entrypoint :=
  {source "effect" with effects := [.writeCell "total" byte (.disclose {} (under name))]}

def bytes (call : Entrypoint) : ArtifactBytes.Bytes :=
  match Zkir.lowerEntrypoint Store.state call .rangeAndAssertions with
  | .ok json => (json.pretty ++ "\n").toUTF8.data.toList
  | .error _ => []

/-- The two certificates on the bytes of the program with the binder `m`. -/
private def covered (program : String → Entrypoint) (name : String) : List _root_.Bool :=
  [ShippedCertificate.check, ShippedGuardedCertificate.check].map
    (· Store.state (program name) (bytes (program "m")))

#guard [inCircuit, inEffect].all (covered · "m" == List.replicate 2 _root_.Bool.true)
#guard [inCircuit, inEffect].all (covered · "n" == List.replicate 2 _root_.Bool.false)

#guard match Zkir.lowerEntrypoint Store.state (inEffect "n") with
  | .error diagnostic => diagnostic.message == "binder 'n' is already in scope"
  | .ok _ => _root_.Bool.false

/-- Whether the certificate for calls accepts the source entrypoint. -/
private def callSource (call : Entrypoint) : _root_.Bool :=
  CallCertificate.sourceChecks Store.state call

#guard callSource (inEffect "m")
#guard !callSource (inEffect "n")

end BinderInScope
