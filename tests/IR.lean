import Noctium.Semantics

open Noctium

private def caps : Capabilities := {stateMaps := true}
private def ctx : EvalContext := {
  modulus := 17
  poseidon2 := fun _ _ _ => .error "unqualified hash"
}
private def publicInput : Input := ⟨"root", .native, .«public», {}⟩
private def secretInput : Input := ⟨"secret", .native, .«private», {}⟩
private def circuit : Circuit := {
  name := "relation"
  inputs := [publicInput, secretInput]
  outputs := [⟨"result", .native, .add (.ref "root") (.native 1), {}⟩]
  constraints := [.bool true]
}
private def entry : Entrypoint := {
  name := "call"
  circuit
  effects := [.requireAbsent "spent" .native (.ref "result"),
    .writeMap "spent" .native .bool (.ref "result") (.bool true)]
}
private def contract : Contract := {
  name := "sample"
  state := [{name := "spent", kind := .map .native .bool}]
  entrypoints := [entry]
}

-- Typed relation and public state effect validation succeeds.
#guard match contract.validate caps with | .ok _ => true | _ => false
-- Wrong reference types are rejected despite well-typed AST constructors.
#guard match (Expr.ref "secret" : Expr .bool).validate caps [("secret", .native)] with
  | .error message => message == "type mismatch for 'secret'" | _ => false
-- Direct private witness access from a state write is forbidden.
private def leakingEntry : Entrypoint := {entry with effects := [
  .writeMap "spent" .native .bool (.ref "secret") (.bool true)]}
#guard match Disclosure.entrypoint leakingEntry with | .error message => message.message == "undisclosed private parameter 'secret' at <typed-ir>:1:1 reaches public map write key 'spent'; the key becomes public. Use a public account key like balances[to]. For a debit, assert eq(persistentHash32(secret), sender) and use balances[sender]." | _ => false
-- Public output binding must not shadow an input.
#guard match ({entry with circuit := {circuit with outputs := [
  ⟨"root", .native, .native 3, {}⟩]}} : Entrypoint).validate caps contract.state with
  | .error message => message.message == "output 'root' shadows a circuit input" | _ => false

private def inputs : EvalEnv := [("root", .native 4), ("secret", .native 9)]
private def emptyState : LedgerState := {maps := [("spent", [])]}
#guard match entry.run ctx inputs emptyState with
  | .ok ([("result", .native 5)], state) =>
    state.maps.lookup "spent" == some [(.native 5, .bool true)]
  | _ => false
-- Replay is rejected by the reference state transition.
#guard match entry.run ctx inputs emptyState with
  | .ok (_, state) => match entry.run ctx inputs state with | .error message => message == "state map key already present" | _ => false
  | _ => false
-- Private-state leakage also fails when bypassing static validation.
#guard match leakingEntry.run ctx inputs emptyState with | .error message => message == "undisclosed private parameter 'secret' at <typed-ir>:1:1 reaches public map write key 'spent'; the key becomes public. Use a public account key like balances[to]. For a debit, assert eq(persistentHash32(secret), sender) and use balances[sender]." | _ => false
-- Noncanonical field constants must not silently alias canonical values.
#guard match (Expr.native 17).eval ctx [] with | .error message => message == "noncanonical native constant" | _ => false
-- Missing hash implementation fails, preventing a fake cryptographic success.
#guard match (Expr.poseidon2 1 (.native 2) (.native 3)).eval ctx [] with
  | .error message => message == "unqualified hash" | _ => false
-- Unused invalid branches still lower to circuit operations and must evaluate.
#guard match (Expr.select (.bool true) (.native 1)
    (.poseidon2 1 (.native 2) (.native 3))).eval ctx [] with
  | .error message => message == "unqualified hash" | _ => false
-- Extra caller values cannot supply undeclared relation references.
#guard match ({circuit with constraints := [.eq (.ref "extra" : Expr .native) (Expr.native 1)]} : Circuit).run
    ctx (inputs ++ [("extra", Value.native 1)]) with
  | .error message => message == "unknown reference 'extra'" | _ => false
#guard match circuit.run ctx (inputs ++ [("extra", Value.native 1)]) with
  | .error message => message == "undeclared input value 'extra'" | _ => false
-- Public evaluator does not create uninitialized cells or maps on writes.
#guard match runEffects ctx [.writeCell "missing" .native (.native 1)] [] {} with
  | .error message => message == "missing state cell 'missing'" | _ => false
#guard match runEffects ctx [.writeMap "missing" .native .bool (.native 1) (.bool true)] [] {} with
  | .error message => message == "missing state map 'missing'" | _ => false

#guard match ((Expr.native 17).validate {caps with nativeModulus := 17} []) with
  | .error message => message == "noncanonical native constant" | _ => false
#guard match ((Expr.boolOr (.bool true) (.ref "root")).validate
  {caps with typedBoolean := true} [("root", .native)]) with
  | .error message => message == "type mismatch for 'root'" | _ => false
#guard ((Expr.uint 255 255).validate caps []).toOption.isSome
#guard match ((Expr.bytesField (.bytesLiteral 1 [0]) 1).validate caps []) with
  | .error message => message == "byte field chunk index is out of range" | _ => false
#guard match ((Expr.bytesAt (.bytesLiteral 1 [0]) 1).validate caps []) with
  | .error message => message == "byte index is out of range" | _ => false
#guard match ((Expr.bytesLiteral 1 []).validate caps []) with
  | .error message => message == "byte literal must contain exactly its declared number of byte values" | _ => false
#guard match ((Expr.bytesLiteral 1 [256]).validate caps []) with
  | .error message => message == "byte literal must contain exactly its declared number of byte values" | _ => false

#guard ([Effect.readMap "spent" "flag" .native .bool (.ref "secret"),
  .readMember "spent" "known" .native .bool (.ref "secret"),
  .requireAbsent "spent" .native (.ref "secret"),
  .readPath "spent" "flag" [.mk .native (.ref "secret")] .bool] : List Effect).all fun effect =>
    match Disclosure.entrypoint {entry with effects := [effect]} with
    | .error diagnostic => diagnostic.message.contains "the key becomes public" &&
        diagnostic.message.contains "balances[to]" && !diagnostic.message.contains "use disclose"
    | _ => false
