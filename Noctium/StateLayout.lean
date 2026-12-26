import Lean.Data.Json

/-! The rule that turns a contract's state declaration into ledger cells, by name and version. -/
namespace Noctium.StateLayout

def name : String := "noctium-ledger-state"

/-- Raise this together with `VERSION` in `runtime/src/state_layout.rs` when the same declaration
becomes other cells, keys or nesting. -/
def version : Nat := 2

/-- The form in `noctium.json` and in every ledger plan. -/
def json : Lean.Json := Lean.Json.mkObj [("name", Lean.toJson name), ("version", Lean.toJson version)]

end Noctium.StateLayout
