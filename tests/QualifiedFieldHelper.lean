import Noctium.Frontend

open scoped Noctium
open Noctium Noctium.Helpers

noctium_field_type QualifiedAmount := Field
noctium_field_type OtherQualifiedAmount := Field

private def fieldHelpers : Helpers.Program := {
  declarations := [{
    id := ⟨0, 0⟩
    name := "addUnits"
    parameters := [⟨"units", .uint 255⟩, ⟨"amount", .native⟩]
    nominalFieldParameters := [("amount", "QualifiedAmount")]
    result := .scalar .native
    nominalFieldResult := some "QualifiedAmount"
    declaredPure := Bool.true
    body := [.return (some (.binary .add (.ref "amount")
      (.castNominalField "QualifiedAmount" (.cast .native (.ref "units")))))]
  }]
}

noctium_witness_circuit qualifiedFieldComparison with fieldHelpers where
  private units : UInt 8
  private amount : QualifiedAmount
  output result : QualifiedAmount := disclose(invoke(addUnits, [units, amount]))
end

noctium_contract QualifiedFieldHelper where
  entry compare uses qualifiedFieldComparison arguments [units, amount] where
    return total : QualifiedAmount := cast(QualifiedAmount, result)
  end
end

/-- error: nominal Field helper arguments require the declared alias or an explicit cast -/
#guard_msgs (substring := true) in
noctium_witness_circuit rejectsWrongNominalAmount with fieldHelpers where
  private units : UInt 8
  private amount : OtherQualifiedAmount
  output result : QualifiedAmount := disclose(invoke(addUnits, [units, amount]))
end
