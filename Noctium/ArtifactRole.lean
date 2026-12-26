namespace Noctium

inductive ArtifactRole where
  | ledger | standalone | witness | control | specialization | observations | rustBinding | typescriptBinding
  deriving BEq, Repr

namespace ArtifactRole

def label : ArtifactRole → String
  | .ledger => "ledger"
  | .standalone => "standalone"
  | .witness => "witness"
  | .control => "control"
  | .specialization => "specialization"
  | .observations => "observations"
  | .typescriptBinding => "typescriptBinding"
  | .rustBinding => "rustBinding"

/-- The roles that `--emit` accepts. The two binding roles have their own option. -/
def selectable : List ArtifactRole :=
  [.ledger, .standalone, .witness, .control, .specialization, .observations]

def parse : String → Except String ArtifactRole
  | "ledger" => .ok .ledger
  | "standalone" => .ok .standalone
  | "witness" => .ok .witness
  | "control" => .ok .control
  | "specialization" => .ok .specialization
  | "observations" => .ok .observations
  | name => .error s!"unknown artifact role '{name}'"

def validateSelection (roles : List ArtifactRole) (rustBindings : Bool := false) (typescriptBindings : Bool := false) : Except String Unit := do
  if roles.contains .witness && !(roles.contains .ledger || roles.contains .standalone) then
    throw "--emit witness requires --emit ledger or --emit standalone"
  if typescriptBindings && !roles.isEmpty && !roles.contains .ledger then
    throw "--bindings typescript requires ledger artifacts"
  if rustBindings && !roles.isEmpty && !(roles.contains .ledger && roles.contains .witness) then
    throw "--bindings rust requires ledger and witness artifacts"

end ArtifactRole
end Noctium
