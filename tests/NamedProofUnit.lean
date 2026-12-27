import Noctium.Frontend

open scoped Noctium
open Noctium.Helpers

private def unitIdentityHelperProgram : Program := {
  declarations := [{
    id := ⟨0, 0⟩
    name := "identityUnit"
    parameters := [{name := "value", ty := .native}]
    compositeParameters := [("value", .unit)]
    result := .unit
    body := [.return (some (.ref "value"))]
  }]
  exports := [{name := "identityUnit", target := ⟨0, 0⟩}]
}

noctium_witness_circuit namedProofUnit where
  public allowed : Bool
  assert allowed, "allowed must hold" as checked
  let unitAlias := checked
end

noctium_witness_circuit nestedUnitAssertion where
  public enabled : Bool
  public allowed : Bool
  public secondAllowed : Bool
  if enabled then
    let checked := assert(allowed, "first gate denied")
    let unitAlias := checked
    let secondChecked := assert(secondAllowed, "second gate denied")
    let secondAlias := secondChecked
  end
  let result : Native := if enabled then 7 else 9
  output value : Native := disclose(result)
end

noctium_witness_circuit conditionalUnitAssertion where
  public choice : Bool
  public first : Bool
  public second : Bool
  let checked := if choice then
    assert(first, "positive arm denied")
  else
    assert(second, "negative arm denied")
  let result : Native := 7
  output value : Native := disclose(result)
end

noctium_witness_circuit unitHelperArgument with unitIdentityHelperProgram where
  public allowed : Bool
  let checked := invoke(identityUnit, [assert(allowed, "helper argument denied")])
  let result : Native := 11
  output value : Native := disclose(result)
end

noctium_witness_circuit nestedUnitTuple where
  public first : Bool
  public second : Bool
  let payload : Native := 7
  let checked := tuple(
    assert(first, "outer tuple denied"),
    tuple(assert(second, "inner tuple denied"), payload)
  )
  let result : Native := elementAt(elementAt(checked, 1), 1)
  output value : Native := disclose(result)
end

noctium_contract NamedProofUnit where
  entry checkGate uses namedProofUnit where
  end
  entry checkNestedGate uses nestedUnitAssertion where
    return result : Native := value
  end
  entry checkConditionalUnit uses conditionalUnitAssertion where
    return result : Native := value
  end
  entry checkUnitHelperArgument uses unitHelperArgument where
    return result : Native := value
  end
  entry checkNestedUnitTuple uses nestedUnitTuple where
    return result : Native := value
  end
end

/-- error: duplicate readable witness value 'allowed' -/
#guard_msgs in
noctium_witness_circuit duplicateProofName where
  public allowed : Bool
  assert allowed, "allowed must hold" as allowed
end
