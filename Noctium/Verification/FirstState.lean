import Noctium.Semantics

namespace Noctium.Verification

def ParameterValue : ConstructorParameterType → Type
  | .scalar type => type.Denote
  | .opaqueString => String
  | .aggregate _ _ leaves => (leaf : Fin leaves.length) → leaves[leaf].type.Denote

def Arguments : List ConstructorParameter → Type
  | [] => Unit
  | [last] => ParameterValue last.type
  | first :: rest => ParameterValue first.type × Arguments rest

def bindParameter (parameter : ConstructorParameter) (value : ParameterValue parameter.type) :
    EvalEnv :=
  match parameter, value with
  | ⟨name, .scalar type⟩, value => [(name, Value.pack type value)]
  | ⟨name, .opaqueString⟩, value => [(name, .opaqueString value)]
  | ⟨_, .aggregate _ _ leaves⟩, value =>
    (List.finRange leaves.length).map fun leaf => (leaves[leaf].name, Value.pack _ (value leaf))

def bindArguments : (parameters : List ConstructorParameter) → Arguments parameters → EvalEnv
  | [], _ => []
  | [last], value => bindParameter last value
  | first :: _ :: _, (value, others) => bindParameter first value ++ bindArguments _ others

def parametersOf (contract : Contract) : List ConstructorParameter :=
  (contract.constructor.getD {}).parameters

/-- Returns the ledger after the constructor ran on one value for each parameter, or refuses. -/
def deploy (contract : Contract) (ctx : EvalContext) (arguments : Arguments (parametersOf contract)) :
    Except String LedgerState :=
  (contract.constructor.getD {}).run ctx (bindArguments _ arguments) contract.state

structure Deployment where
  allowed : Prop := True
  ledger : LedgerState

/-- States that exactly the allowed arguments, one at least, succeed and leave exactly the given ledger. -/
def FirstState (contract : Contract)
    (deployment : Arguments (parametersOf contract) → Deployment) : Prop :=
  (∃ arguments, (deployment arguments).allowed) ∧
    ∀ ctx, ctx.modulus = Field.modulus → ∀ arguments,
      ((deployment arguments).allowed →
        deploy contract ctx arguments = .ok (deployment arguments).ledger) ∧
      (¬(deployment arguments).allowed → ∃ reason, deploy contract ctx arguments = .error reason)

theorem FirstState.of_success {contract : Contract}
    {deployment : Arguments (parametersOf contract) → Deployment}
    (some : ∃ arguments, (deployment arguments).allowed)
    (accepts : ∀ ctx, ctx.modulus = Field.modulus → ∀ arguments, (deployment arguments).allowed →
      deploy contract ctx arguments = .ok (deployment arguments).ledger)
    (only : ∀ ctx, ctx.modulus = Field.modulus → ∀ arguments ledger,
      deploy contract ctx arguments = .ok ledger → (deployment arguments).allowed) :
    FirstState contract deployment :=
  ⟨some, fun ctx field arguments => ⟨accepts ctx field arguments, fun refused => by
    cases result : deploy contract ctx arguments with
    | error reason => exact ⟨reason, rfl⟩
    | ok ledger => exact absurd (only ctx field arguments ledger result) refused⟩⟩

end Noctium.Verification
