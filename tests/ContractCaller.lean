import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers

noctium_circuit protectedInput where
  private amount : Native
end

noctium_contract ProtectedCallee where
  cell permitted : Bytes32
  cell enforce : Bool
  cell balance : Native
  constructor(permitted : Bytes32, enforce : Bool, balance : Native) where
    initialize permitted := permitted
    initialize enforce := enforce
    initialize balance := balance
  end
  entry move uses protectedInput arguments [amount] where
    read permitted as parent
    read enforce as checkCaller
    when checkCaller requireContractCaller(parent)
    read balance as previous
    write balance := disclose(add(previous, amount))
    return result : Native := disclose(add(previous, amount))
  end
end

noctium_interface MoveInterface where
  entry move accepts [amount : Native] yields [result : Native]
end

noctium_implements ProtectedCallee implements MoveInterface

noctium_circuit forwardingInput where
  public target : ContractRef MoveInterface
  public enabled : Bool
  private amount : Native
end

noctium_contract ForwardingCaller where
  cell marker : Native
  entry forward uses forwardingInput where
    if enabled then {
      let moved := call target.move(disclose(amount))
      write marker := disclose(moved)
    } else {
      write marker := 0
    }
    read marker as current
    return result : Native := current
  end
end

private def helperClaimStatement (discloseOperands : _root_.Bool) : Statement :=
  .claimContractCall
    (if discloseOperands then .disclose {} (.ref "target") else .ref "target")
    (if discloseOperands then .disclose {} (.ref "entryHash") else .ref "entryHash")
    (if discloseOperands then
      .disclose {} (.bytes .transientHashNativeVector
        [.ref "opening", .ref "amount", .ref "expected"])
    else .bytes .transientHashNativeVector
      [.ref "opening", .ref "amount", .ref "expected"])

private def helperForwardingProgramWith (discloseGuard discloseOperands declaredPure : _root_.Bool) : Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "claimInner",
      parameters := [
        ⟨"target", .bytes 32⟩, ⟨"entryHash", .bytes 32⟩, ⟨"enabled", .bool⟩,
        ⟨"opening", .native⟩, ⟨"amount", .native⟩, ⟨"expected", .native⟩],
      result := .unit,
      body := [
        .branch (if discloseGuard then .disclose {} (.ref "enabled") else .ref "enabled")
          [helperClaimStatement discloseOperands] [],
        .return none]},
    {id := ⟨0, 1⟩, name := "forward", declaredPure,
      parameters := [
        ⟨"target", .bytes 32⟩, ⟨"entryHash", .bytes 32⟩, ⟨"enabled", .bool⟩,
        ⟨"opening", .native⟩, ⟨"amount", .native⟩, ⟨"expected", .native⟩],
      result := .unit,
      body := [
        .evaluate (.call "claimInner" [
          .ref "target", .ref "entryHash", .ref "enabled",
          .ref "opening", .ref "amount", .ref "expected"]),
        .return none]}],
  exports := [{name := "forward", target := ⟨0, 1⟩, inputs := [
    {name := "target", ty := .bytes 32, visibility := .private},
    {name := "entryHash", ty := .bytes 32, visibility := .private},
    {name := "enabled", ty := .bool, visibility := .private},
    {name := "opening", ty := .native, visibility := .private},
    {name := "amount", ty := .native, visibility := .private},
    {name := "expected", ty := .native, visibility := .private}]}]
}

private def helperForwardingProgram : Program :=
  helperForwardingProgramWith _root_.Bool.true _root_.Bool.true _root_.Bool.false

noctium_contract HelperForwardingCaller where
  cell marker : Native
  entry forward from helperForwardingProgram entry "forward" end
end

private def helperForwardingEntry : Noctium.Entrypoint :=
  match HelperForwardingCaller.entrypoints.find? (·.name == "forward") with
  | some found => found
  | none => {name := "missing", circuit := {name := "missing"}}

#guard helperForwardingEntry.circuit.inputs.map (·.name) ==
  ["target", "entryHash", "enabled", "opening", "amount", "expected"]
#guard helperForwardingEntry.circuit.inputs.all (·.visibility == .private)
#guard (helperForwardingEntry.effects.filterMap fun effect =>
  match effect with
  | .require _ => some "require"
  | .claimContractCall .. => some "claimContractCall"
  | _ => none) == ["require", "require", "claimContractCall"]
#guard helperForwardingEntry.effectGuards.length == helperForwardingEntry.effects.length
#guard helperForwardingEntry.effectGuards.all Option.isSome

private def helperUndisclosedGuard : Program :=
  helperForwardingProgramWith _root_.Bool.false _root_.Bool.true _root_.Bool.false
private def helperUndisclosedClaimOperands : Program :=
  helperForwardingProgramWith _root_.Bool.true _root_.Bool.false _root_.Bool.false
private def helperTransitivePureClaim : Program :=
  helperForwardingProgramWith _root_.Bool.true _root_.Bool.true _root_.Bool.true

#guard match Helpers.compileEntrypointFor helperUndisclosedGuard "forward" [] with
  | .error diagnostic => (diagnostic.message.splitOn "undisclosed private control").length > 1
  | .ok _ => _root_.Bool.false
#guard match Helpers.compileEntrypointFor helperUndisclosedClaimOperands "forward" [] with
  | .error diagnostic => (diagnostic.message.splitOn "undisclosed private").length > 1
  | .ok _ => _root_.Bool.false
#guard match Helpers.analyze helperTransitivePureClaim with
  | .error diagnostic => (diagnostic.message.splitOn "transitive effects").length > 1
  | .ok _ => _root_.Bool.false

private def protectedEntry : Noctium.Entrypoint :=
  match ProtectedCallee.entrypoints with
  | value :: _ => value
  | [] => {name := "missing", circuit := {name := "missing"}}

#guard !(Noctium.Disclosure.entrypoint {protectedEntry with
  circuit := {protectedEntry.circuit with inputs := protectedEntry.circuit.inputs ++
    [{name := "secretAddress", ty := .bytes 32, visibility := .private}]},
  effects := protectedEntry.effects.map fun effect => match effect with
    | .requireContractCaller _ => .requireContractCaller (.ref "secretAddress")
    | _ => effect}).isOk

private def parentAddress : List Nat := List.replicate 32 21
private def otherAddress : List Nat := List.replicate 32 23

-- Exercise the ordinary fold, the active guard, and the skipped guard
-- against the same entrypoint and ledger values as native_composition.
private def checkCaller (caller : Option CallerAddress) (legacy : Option (List Nat))
    (allowed : _root_.Bool) : _root_.Bool :=
  let ctx : EvalContext := {
    modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused",
    caller, contractCaller := legacy
  }
  let check (ep : Noctium.Entrypoint) (enforce accept : _root_.Bool) :=
    let initial : LedgerState := {cells := [
      ("permitted", .bytes 32 parentAddress), ("enforce", .bool enforce), ("balance", .native 10)]}
    match ep.run ctx [("amount", .native 3)] initial with
    | .ok (outputs, state) =>
      accept && outputs == [("result", .native 13)] &&
        state.cells.lookup "balance" == some (.native 13)
    | .error message => !accept && message == "required contract caller mismatch"
  check {protectedEntry with effectGuards := []} Bool.true allowed &&
    check protectedEntry Bool.true allowed &&
    check protectedEntry Bool.false Bool.true

#guard checkCaller (some (.contract parentAddress)) none Bool.true
#guard checkCaller (some (.contract parentAddress)) (some otherAddress) Bool.true
#guard checkCaller (some (.contract otherAddress)) none Bool.false
#guard checkCaller (some (.contract otherAddress)) (some parentAddress) Bool.false
#guard checkCaller (some (.user parentAddress)) none Bool.false
#guard checkCaller (some (.user parentAddress)) (some parentAddress) Bool.false
#guard checkCaller none none Bool.false
#guard checkCaller none (some parentAddress) Bool.true
#guard checkCaller none (some otherAddress) Bool.false

private def generatedForwardingClaim : _root_.Bool := Id.run do
  let [ep] := ForwardingCaller.entrypoints | return Bool.false
  let [site] := ep.continuations | return Bool.false
  let [.claimContractCall (.ref "target") (.bytes32Literal selector)
       (.disclose _ (.transientHash [.ref opening, .disclose _ (.ref "amount"), .ref result])),
       .writeCell "marker" .native (.disclose _ (.ref resumed)), _, _] := ep.effects
    | return Bool.false
  return selector == EntryPointHash.hash "move" && opening == site.opening &&
    site.wires == [result] && result == resumed && site.guard.isSome &&
    site.method == "move" && site.arguments.map (·.name) == ["amount"] &&
    site.results == [("result", .native)] && ep.effectGuards[0]?.join.isSome

#guard generatedForwardingClaim

#guard (ProtectedCallee.constructor.getD {}).initializers.map (·.state) ==
  ["permitted", "enforce", "balance"]
