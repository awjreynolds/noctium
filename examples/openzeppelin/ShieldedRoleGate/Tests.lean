import Contract
import Noctium.Testing
open Noctium.Testing OpenZeppelinPort.ShieldedRoleGate
test_interface ShieldedRoleGate
private def octets (first : Nat) := (List.range 32).map (· + first)
private def proof (salt : List Nat) := ShieldedRoleGate.protectedAction (octets 96) salt (octets 32)
  88 208 140 171 99 134 188 143 169 22 232 27 136 192 126 110 116 213 223 78 119 127 93 224 193 69 55 42 62 127 14 89
  61795097227014194265404484167282283566548153069618789759326111531147211732 0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1

def tests := [
  unit "an unregistered role root refuses the action" do
    let s ← ShieldedRoleGate.deploy (octets 160)
    discard (refuse s "rootMatches must be true" (proof (octets 160)))
]
