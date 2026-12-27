import Noctium.Frontend

open scoped Noctium
open Noctium Noctium.Helpers

private def selectedHelpers : Helpers.Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "selected", parameters := [⟨"value", .bool⟩],
      result := .scalar .native,
      body := [.return (some (.select (.ref "value") (.native 41) (.native 42)))]},
    {id := ⟨0, 1⟩, name := "selected", parameters := [⟨"value", .uint 255⟩],
      result := .scalar .native,
      body := [.return (some (.binary .add (.cast .native (.ref "value")) (.native 80)))]}]
}

noctium_witness_circuit typedHelperOverloads with selectedHelpers where
  public flag : Bool
  public count : UInt 8
  output selectedBool : Native := disclose(selected(flag))
  output selectedUint : Native := disclose(selected(count))
end

noctium_contract TypedHelperOverloads where
  entry compare uses typedHelperOverloads where
    return first : Native := selectedBool
    return second : Native := selectedUint
  end
end

run_cmd do
  let parse := Lean.Parser.runParserCategory (← Lean.getEnv) `nlexpr
  unless (parse "selected(flag)").isOk do throwError "direct helper call did not parse"
  match parse "invoke(selected, [flag])" with
  | .ok _ => throwError "obsolete helper call parsed"
  | .error message =>
    unless message == "<input>:1:17: expected identifier" do
      throwError "unexpected helper syntax error: {message}"
