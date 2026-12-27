import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_interface RunningTotal where
  entry advance accepts [delta : Native] yields [total : Native]
  entry notify accepts [value : Native] yields []
end

noctium_circuit siblingInputs where
  public target : ContractRef RunningTotal
  public enabled : Bool
  public other : Bytes32
end

noctium_contract OrderedCaller where
  cell marker : Native
  entry run uses siblingInputs where
    let first := call target.advance(2)
    write marker := disclose(first)
    if enabled then {
      call target.notify(disclose(first))
    } else {
      call target.notify(0)
    }
    let second := call target.advance(disclose(first))
    write marker := disclose(second)
  end
end

private def orderedClaims : _root_.Bool := Id.run do
  let [ep] := OrderedCaller.entrypoints | return Bool.false
  let [a, b, c, d] := ep.continuations | return Bool.false
  let [.claimContractCall (.ref "target") (.bytes32Literal start)
         (.disclose _ (.transientHash [.ref opening, .native 2, .ref first])),
       .writeCell "marker" .native (.disclose _ (.ref stored)),
       .claimContractCall _ (.bytes32Literal yes)
         (.disclose _ (.transientHash [.ref left, .disclose _ (.ref notified)])),
       .claimContractCall _ (.bytes32Literal no)
         (.disclose _ (.transientHash [.ref right, .native 0])),
       .claimContractCall (.ref "target") (.bytes32Literal finish)
         (.disclose _ (.transientHash [.ref last, .disclose _ (.ref prior), .ref second])),
       .writeCell "marker" .native (.disclose _ (.ref finalValue))] := ep.effects | return Bool.false
  let hidden := ep.circuit.inputs.drop 3
  let names := hidden.map (·.name)
  return ep.continuations.map (·.index) == [0, 2, 3, 4] &&
    ep.continuations.map (·.method) == ["advance", "notify", "notify", "advance"] &&
    ep.continuations.map (·.guard.isSome) == [Bool.false, Bool.true, Bool.true, Bool.false] &&
    ep.effectGuards.map Option.isSome == [Bool.false, Bool.false, Bool.true, Bool.true, Bool.false, Bool.false] &&
    [start, yes, no, finish] == ["advance", "notify", "notify", "advance"].map EntryPointHash.hash &&
    [opening, left, right, last] == [a.opening, b.opening, c.opening, d.opening] &&
    [a.wires, b.wires, c.wires, d.wires] == [[first], [], [], [second]] &&
    first == stored && first == notified && first == prior && second == finalValue &&
    names == [opening, first, left, right, last, second] && names.eraseDups.length == 6 &&
    hidden.all (·.visibility == .private)

#guard orderedClaims

private def loweredSiblings : _root_.Bool := Id.run do
  let [ep] := OrderedCaller.entrypoints | return Bool.false
  let .ok plan := Backend.Impact.lowerLedger OrderedCaller.state ep | return Bool.false
  let ids := plan.operations.zipIdx.filterMap fun (op, i) =>
    match op with
    | .claimContractCall .. => some i
    | _ => none
  let json := Compiler.nativePlanJson .current `OrderedCaller OrderedCaller.state none ep plan
  let .ok sites := (json.getObjVal? "continuations").bind Lean.Json.getArr? | return Bool.false
  return ids.map (fun i => plan.activityGuards[i]?.join.isSome) == [Bool.false, Bool.true, Bool.true, Bool.false] &&
    sites.toList.map (fun site => (site.getObjVal? "id").toOption) ==
      [0, 2, 3, 4].map (some ∘ Lean.toJson) &&
    (Backend.Zkir.lowerEntrypoint OrderedCaller.state ep).isOk

#guard loweredSiblings

/-- error: cannot mix raw claims and typed calls -/
#guard_msgs (substring := true) in
noctium_contract RawBefore where
  entry run uses siblingInputs where
    claimContractCall(other, other, 1)
    call target.notify(0)
  end
end

/-- error: cannot mix raw claims and typed calls -/
#guard_msgs (substring := true) in
noctium_contract RawAfter where
  entry run uses siblingInputs where
    call target.notify(0)
    claimContractCall(other, other, 1)
  end
end

/-- error: call argument count does not match the interface -/
#guard_msgs (substring := true) in
noctium_contract BadSecond where
  entry run uses siblingInputs where
    call target.notify(0)
    call target.notify()
  end
end

private def activeSiblings (enabled : _root_.Bool) : List (Option _root_.Bool) := Id.run do
  let [ep] := OrderedCaller.entrypoints | return []
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  return ep.continuations.map fun site =>
    (site.guard.getD (.bool Bool.true) |>.eval ctx [("enabled", .bool enabled)]).toOption

#guard activeSiblings Bool.true == [Bool.true, Bool.true, Bool.false, Bool.true].map some
#guard activeSiblings Bool.false == [Bool.true, Bool.false, Bool.true, Bool.true].map some

/-- error: unknown Noctium value 'inside' -/
#guard_msgs (substring := true) in
noctium_contract EscapedSibling where
  entry run uses siblingInputs where
    if enabled then {
      let inside := call target.advance(1)
    } else {
      call target.notify(0)
    }
    call target.notify(disclose(inside))
  end
end

private def checkedSiblings : _root_.Bool := Id.run do
  let [ep] := OrderedCaller.entrypoints | return Bool.false
  let [a, b, c, d] := ep.continuations | return Bool.false
  let .ok plan := Backend.Impact.lowerLedger OrderedCaller.state ep | return Bool.false
  let check := fun candidate =>
    Compiler.nativePlanJsonChecked .current `OrderedCaller OrderedCaller.state none candidate plan
  let rejects := fun candidate expected =>
    match check candidate with
    | .error message => message == expected
    | .ok _ => Bool.false
  let mismatch := "typed call does not match its ordered guarded claim"
  let suffix := "typed call inputs must form a private ordered suffix"
  return (check ep).isOk &&
    rejects {ep with continuations := [a, b, d]} "each typed call requires one claim" &&
    rejects {ep with continuations := [d, b, c, a]} mismatch &&
    rejects {ep with continuations := [a, b, c, {d with index := c.index}]} mismatch &&
    rejects {ep with continuations := [a, {b with guard := c.guard}, c, d]} mismatch &&
    rejects {ep with continuations := [a, b, c, {d with method := "notify"}]} mismatch &&
    rejects {ep with continuations := [a, b, c, {d with results := d.results ++ d.results}]}
      "typed call result layout does not match its wires" &&
    rejects {ep with callInputs := [d.opening]} suffix &&
    rejects {ep with circuit := {ep.circuit with inputs := ep.circuit.inputs.reverse}} suffix

#guard checkedSiblings
