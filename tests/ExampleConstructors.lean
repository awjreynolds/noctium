import Noctium.Testing
import examples.AggregateSerialization
import examples.EligibilityEscrow
import examples.EligibilityEscrowComposition
import examples.openzeppelin.ConfidentialTokenComposition

namespace ExampleConstructors

open Noctium

private def fromArguments (args : List (String × Ty)) : Constructor := {
  parameters := args.map fun (name, ty) => ⟨name, .scalar ty⟩
  initializers := args.map fun (name, ty) => ⟨name, .scalar ty, .scalar (.ref (ty := ty) name)⟩
}

theorem exactConstructors :
    OpenZeppelinPort.TokenMinter.constructor = some (fromArguments [("route", .bytes 32)]) ∧
    AggregateSerialization.PaymentCaller.constructor = some (fromArguments [("route", .bytes 32)]) ∧
    EligibilityRegistry.constructor = some (fromArguments
      [("eligibleBeneficiary", .native), ("eligibilityTag", .native)]) ∧
    EscrowVault.constructor = some (fromArguments
      [("registry", .bytes 32), ("locked", .uint (2 ^ 64 - 1))]) ∧
    EligibilityEscrow.constructor = some (fromArguments
      [("eligibilityTag", .native), ("locked", .uint (2 ^ 64 - 1))]) := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def initializes (contract : Contract) (args defaults : EvalEnv) : _root_.Bool := Id.run do
  let ctor := contract.constructor.getD {}
  unless ctor.parameters.map (·.name) == args.map Prod.fst do return Bool.false
  let .ok (snapshot, _) := (Testing.deployContract contract args []).run #[] | return Bool.false
  return (args ++ defaults).all fun (name, value) => snapshot.ledger.cells.lookup name == some value

private def address : Value := .bytes 32 (List.range 32)
private def grant : Value := .uint (2 ^ 64 - 1) 42
private def unpaid : EvalEnv := [("credited", .uint (2 ^ 64 - 1) 0), ("payee", .native 0)]

#guard initializes OpenZeppelinPort.TokenMinter [("route", address)] []
#guard initializes AggregateSerialization.PaymentCaller [("route", address)] []
#guard initializes EligibilityRegistry [("eligibleBeneficiary", .native 7), ("eligibilityTag", .native 11)]
  [("used", .bool Bool.false)]
#guard initializes EscrowVault [("registry", address), ("locked", grant)] unpaid
#guard initializes EligibilityEscrow [("eligibilityTag", .native 11), ("locked", grant)] unpaid

end ExampleConstructors
