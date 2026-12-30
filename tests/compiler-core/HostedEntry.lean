import Noctium.Compile.Witness

open Noctium Noctium.Helpers

private def ledger : List StateDecl := [{name := "balance", kind := .cell .native}]

private def program : Program := {
  ledger
  witnesses := [{
    name := "derive", operation := "noctium.derive.v1", capability := "derive"
    parameters := [{name := "balance", type := .scalar .native}], result := .scalar .native}]
  declarations := [{
    id := ⟨0, 0⟩, name := "advance"
    body := [
      .readCell "balance" "before" .native,
      .bind "delta" (.scalar .native) (.witnessCall "derive-one" "derive" [.ref "before"]),
      .writeCell "balance" .native (.disclose {} (.ref "delta")),
      .bind "last" (.scalar .native) (.witnessCall "derive-two" "derive" [.ref "delta"]),
      .assert (.eq (.ref "last") (.native 1)),
      .assert (.eq (.ref "last") (.native 1)),
      .return none]}]
  exports := [{name := "advance", target := ⟨0, 0⟩}]}

private def calls (compiled : Witness.Compiled) : List (Option String × Option Nat × Option Lean.Json) :=
  match compiled.binding.getObjVal? "ledgerCalls" >>= Lean.Json.getArr? with
  | .error _ => []
  | .ok rows => rows.toList.map fun row =>
    ((row.getObjValAs? String "ordinal").toOption, (row.getObjValAs? Nat "operationEnd").toOption,
      (row.getObjVal? "read").toOption)

private def boundaries (entry : Entrypoint) : List (Option Nat) :=
  match Backend.Impact.lowerWithEffectBoundaries ledger entry with
  | .ok (_, ends) => [ends[0]?, ends[2]?]
  | .error _ => []

private def relation (rewrites : Backend.Zkir.Rewrites) (entry : Entrypoint) : Option Lean.Json :=
  (Backend.Zkir.lowerEntrypoint ledger entry rewrites).toOption

private def compiled (rewrites : Backend.Zkir.Rewrites) : Option (Entrypoint × Witness.Compiled) :=
  match Witness.compileStateEntrypointWithWitness program "advance" ledger "Vault.advance" rewrites with
  | .ok (entry, some witness) => some (entry, witness)
  | _ => none

#guard [.disabled, .rangeAndAssertions].all fun rewrites => match compiled rewrites with
  | none => false
  | some (entry, witness) =>
    entry.circuit.name == "Vault.advance" && witness.circuit.name == "Vault.advance" &&
    (calls witness).map (·.2.1) == boundaries entry &&
    (match entry.effects with
     | .readCell _ destination _ :: _ =>
       (calls witness).map (·.2.2) == [some (.str destination), some .null]
     | _ => false) &&
    (calls witness).map (·.1) == [some "0", some "2"] &&
    (witness.binding.getObjVal? "nativeRelation").toOption == relation rewrites entry &&
    (witness.plan.getObjValAs? String "binding").toOption == some (witness.binding.compress ++ "\n")
#guard (compiled .disabled).map (·.2.binding) != (compiled .rangeAndAssertions).map (·.2.binding)

private def prepared? : Option Witness.PreparedEntrypoint :=
  (Witness.prepareLedger program "advance" ledger).toOption

private def refusal (operations : Nat) (ends : List Nat) : Option String := do
  match Witness.bindLedger (← prepared?) .null operations ends with
  | .ok _ => none
  | .error diagnostic => some diagnostic.message

#guard refusal 2 [1, 1, 2] == none
#guard refusal 2 [1, 1] == some "ledger callback operation boundary is absent"
#guard refusal 2 [0, 0, 2] == some "ledger callback operation boundary is invalid"
#guard refusal 2 [1, 1, 3] == some "ledger callback operation boundary is invalid"

private def site (name : String) (line : Nat) : Compile.OutputSite :=
  {span := {file := "a", line}, holds := (·.name.startsWith name)}
private def output (name : String) (value : Expr .bool) : Output := {name, ty := .bool, value}
private def refused : Expr .bool := .eq (ty := .native) (.native Field.modulus) (.native 0)
private def lineOf (outputs : List Output) (constraints : List (Expr .bool) := [])
    (inputs : List Input := []) (sites := [site "first" 1, site "second" 2]) : Option Nat :=
  match Compile.lowerAtSource
      {name := "sites", inputs, outputs, constraints, span := {file := "a", line := 9}}
      .disabled sites with
  | .ok _ => none
  | .error diagnostic => some diagnostic.span.line

#guard lineOf [output "first" (.bool true), output "second" (.bool true)] == none
#guard lineOf [output "first" (.bool true), output "second" (.bool true)] [refused] == some 9

private def wide : List Input :=
  ["one", "two"].map fun name => {name, ty := .bytes 1024, visibility := .private}
private def beyondLimit : List Input := wide ++ [{name := "three", ty := .native, visibility := .private}]
#guard lineOf [] [] wide == none
#guard lineOf [] [] beyondLimit == some 9
#guard lineOf [output "first" (.bool true)] [] beyondLimit == some 9
#guard lineOf [output "first" (.bool true)] [] beyondLimit [site "first" 1] == some 9
#guard lineOf [output "first" (.bool true), output "second" (.bool true)] [] beyondLimit == some 9

private def many (name : String) : List Output :=
  (List.range 257).map fun index => output s!"{name}{index}" (.bool true)
#guard lineOf (output "first" (.bool true) :: many "unlisted") == some 9
#guard lineOf (output "first" (.bool true) :: many "second") == some 2
#guard lineOf (many "first" ++ many "second") == some 9
