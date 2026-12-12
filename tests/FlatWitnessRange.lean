import Noctium.Frontend

open scoped Noctium

noctium_witness visit(index : Native) : Unit

noctium_witness_circuit shortVisits where
  for index in 0 ..< 3 do
    witness visit(index)
  end
  output checked : Native := 0
end

noctium_witness_circuit longVisits where
  for index in 0 ..< 1025 do
    witness visit(index)
  end
  output checked : Native := 0
end

noctium_witness_circuit aliasVisits where
  for index in 0 ..< 1200 do
    let localIndex : Native := index
    witness visit(localIndex)
  end
  output checked : Native := 0
end

-- General expansion accepts calculated aliases. Each generated call has its
-- own ordinal and site, even though all iterations share one source location.
section
open Noctium Noctium.Helpers

private def calculatedVisits : Program := {
  witnesses := [{
    name := "visit", operation := "noctium.visit.v1", capability := "visit",
    parameters := [{name := "index", type := .scalar .native}], result := .unit}]
  declarations := [{
    id := ⟨0, 0⟩, name := "visits", result := .unit,
    body := [.forRange "index" 0 1025 [
      .bind "next" (.scalar .native) (.binary .add (.ref "index") (.native 1)),
      .evaluate (.witnessCall "visit-next" "visit" [.ref "next"])],
      .return none]}]
  exports := [{name := "visits", target := ⟨0, 0⟩}]
}

#guard match compileHostedWitnessWithLimits {} calculatedVisits "visits" with
  | .ok lowered =>
    lowered.calls.length == 1025 && lowered.calls.zipIdx.all fun (call, index) =>
      call.ordinal == index && call.site == s!"noctium.loop.call.{index}"
  | .error _ => Bool.false

-- The host plan for this many calculated calls exceeds the byte budget.
-- Execute the actual generated bindings and replace only the Unit provider
-- with a check on the payload it receives at each site.
private def checkedPayloads : Except String Unit := do
  let expanded ← (prepareProgramWithLimits {} calculatedVisits).mapError (·.message)
  let [declaration] := expanded.declarations | throw "expected one declaration"
  let mut checks := #[]
  for (statement, ordinal) in declaration.body.dropLast.zipIdx do
    let .branch (.bool Bool.true) block [] := statement | throw "iteration block missing"
    let some (.evaluate (.witnessCall site "visit" [argument])) := block.getLast?
      | throw "visit payload missing"
    unless site == s!"noctium.loop.call.{ordinal}" do throw "visit site out of order"
    let check := Statement.assert (.eq argument (.native (ordinal + 1)))
    checks := checks.push (Statement.branch (.bool Bool.true) (block.dropLast ++ [check]) [])
  unless checks.size == 1025 do throw "missing calculated visit"
  let checked := {expanded with declarations :=
    [{declaration with body := checks.toList ++ [.return none]}]}
  let circuit ← (Helpers.compile checked "visits").mapError (·.message)
  discard (circuit.run {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"} [])

#guard checkedPayloads.isOk

end

-- The readable host's separate plan budget still bounds larger call bodies.
/- error: control plan preflight byte limit exceeded -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsCalculatedAliasVisits where
  for index in 0 ..< 1200 do
    let localIndex : Native := add(index, 1)
    witness visit(localIndex)
  end
  output checked : Native := 0
end

noctium_contract FlatWitnessRange where
  entry shortRange uses shortVisits where
    return result : Native := checked
  end
  entry longRange uses longVisits where
    return result : Native := checked
  end
  entry aliasRange uses aliasVisits where
    return result : Native := checked
  end
end
