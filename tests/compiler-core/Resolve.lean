import Noctium.Compile.Resolve

open Noctium Noctium.Helpers Noctium.Compile

private def saver : Program := {
  ledger := [{name := "saved", kind := .cell .native}, {name := "marker", kind := .cell .native}]
  declarations := [{
    id := ⟨0, 0⟩, name := "save", parameters := [⟨"value", .native⟩]
    body := [.writeCell "saved" .native (.ref "value"),
      .writeCell "marker" .native (.native 7), .return none]}]
  exports := [{name := "save", target := ⟨0, 0⟩, inputs := [
    {name := "value", ty := .native, visibility := .public}]}]}

private def picker (type : Ty) : Program := {
  witnesses := [{
    name := "choose", operation := "noctium.choose.v1", capability := "choose"
    result := .scalar .native}]
  declarations := [{
    id := ⟨0, 0⟩, name := "pick", parameters := [⟨"first", type⟩, ⟨"second", type⟩]
    result := .scalar .native
    body := [
      .bind "chosen" (.scalar .native) (.witnessCall "pick-value" "choose" []),
      .assert (.eq (.ref "chosen") (.native 1)),
      .assert (.eq (.ref "chosen") (.native 1)),
      .return (some (.disclose {} (.ref "chosen")))]}]
  exports := [{name := "pick", target := ⟨0, 0⟩, inputs := [
    {name := "first", ty := type, visibility := .private},
    {name := "second", ty := type, visibility := .private}]}]}

private def entryCircuit : Circuit := {name := "Vault.put.circuit"}

private def storedVault : Contract := {
  name := "Vault", state := saver.ledger, constructor := some {}
  entrypoints := [{name := "put", circuit := entryCircuit}]}

private def vault : SourceContract := {
  name := `Vault, contract := storedVault
  entries := [{circuit := entryCircuit.name, program := saver, exportName := "save"}]}

private def structured : Source := {
  contracts := #[vault], circuits := #[{name := `Vault.put.circuit, value := .contractEntry}]}

private def plain (circuit : Circuit) (imported : Bool := false) : SourceCircuit :=
  {name := `plain, value := .evaluated circuit, imported}

private def refuses (source : Source) (text : String) : Bool :=
  match resolve source with
  | .ok _ => false
  | .error refusal => refusal.text == text

private def rebuilt (entry : Entrypoint) : Bool :=
  entry.name == "put" && entry.circuit.name == entryCircuit.name &&
    entry.circuit.inputs.map (·.name) == ["value"] &&
    match entry.effects with
    | [.writeCell "saved" .native (.letE binder (.ref "value") (.ref used)),
       .writeCell "marker" .native (.native 7)] => binder == used
    | _ => false

#guard match resolve structured with
  | .ok {contracts := #[(`Vault, contract)], circuits := #[{name := `Vault.put.circuit, circuit, ..}], ..} =>
    contract.entrypoints.map rebuilt == [true] && circuit.inputs.map (·.name) == ["value"]
  | _ => false

#guard refuses {} "source contains no Noctium circuit declarations"
#guard refuses {structured with contracts := #[]}
  "structured ledger circuit has no owning contract: Vault.put.circuit"
#guard refuses {structured with circuits := #[plain {name := "plain"}]}
  "contract entrypoint references imported circuit 'Vault.put.circuit'; \
    include its source declaration in this compilation unit"
#guard refuses {circuits := #[plain {name := "other"} true]}
  "registered circuit identity does not match declaration 'plain'"
#guard (resolve {circuits := #[plain {name := "other"}]}).isOk
private def damaged : SourceCircuit := {plain {name := "plain"} with specialization? := some "{"}
#guard match resolve {circuits := #[damaged]} with
  | .error (.plain text) => text.startsWith "invalid generic specialization signature artifact: "
  | _ => false

private def witness (type : Ty) : SourceWitness :=
  {circuit := `pick, program := picker type, exportName := "pick"}

private def preparedPlan (type : Ty) : String :=
  match Witness.prepare (picker type) "pick" "pick" with
  | .ok prepared => prepared.plan.compress
  | .error _ => ""

private def initialized (source? : Option SourceWitness) (control : String) : Source := {
  contracts := #[{
    name := `Start, constructorWitness? := source?
    contract := {
      name := "Start", state := saver.ledger
      constructor := some {
        witness := some {name := "chosen", type := .native, circuit := "pick", control}}}}]
  circuits := #[plain {name := "plain"}]}

private def boundLike (source : Source) : Bool :=
  match resolve source, Witness.compile (picker .native) "pick" "pick" with
  | .ok resolved, .ok compiled =>
    resolved.contracts.toList.map (fun (_, contract) => do
      return (← (← contract.constructor).witness).control) == [some compiled.plan.compress]
  | _, _ => false

#guard boundLike (initialized (some (witness .native)) (preparedPlan .native))
#guard refuses (initialized none (preparedPlan .native))
  "constructor witness of 'Start' has no registered circuit"
#guard refuses (initialized (some (witness .bool)) (preparedPlan .native))
  "constructor witness of 'Start' does not match its circuit"
#guard refuses (initialized (some {witness .native with circuit := `renamed}) (preparedPlan .native))
  "constructor witness of 'Start' does not match its circuit"
#guard refuses {circuits := #[plain {name := "plain"}], witnesses := #[witness (.bytes 1024)]}
  ":1:1: native producer invariant: native producer resource limit exceeded"
#guard refuses (initialized (some (witness (.bytes 1024))) (preparedPlan (.bytes 1024)))
  ":1:1: native producer invariant: native producer resource limit exceeded"
private def renamed : SourceWitness := {witness .native with circuit := `renamed}
#guard match resolve {circuits := #[plain {name := "plain"}], witnesses := #[renamed]} with
  | .ok {witnesses := #[(_, compiled)], ..} =>
    let relation := (compiled.binding.getObjVal? "nativeRelation").toOption
    let lowered := fun rewrites => (Backend.Zkir.lowerCircuit compiled.circuit rewrites).toOption
    compiled.circuit.name == "renamed" && relation.isSome &&
      relation == lowered .rangeAndAssertions && relation != lowered .disabled
  | _ => false

private def named (name : String) : Source := {circuits := #[plain {name}]}
private def outside : String :=
      "name 'é' has a character outside ASCII; use ASCII letters, digits and '_'"
private def nativeInput : Input := {name := "é", ty := .native, visibility := .public}
private def nativeOutput : Output := {name := "é", ty := .native, value := .native 1}
private def changedVault (change : Contract → Contract) : Source :=
  {structured with
    contracts := #[{vault with entries := [], contract := change {storedVault with
      state := [{name := "saved", kind := .cell .native}]}}]
    circuits := #[{name := `Vault.put.circuit, value := .contractEntry}]}
private def changedEntry (change : Entrypoint → Entrypoint) : Source :=
  changedVault fun contract => {contract with entrypoints := contract.entrypoints.map change}

#guard (resolve (changedVault id)).isOk
#guard refuses {circuits := #[{name := `é, value := .evaluated {name := "plain"}}]} outside
#guard refuses (named "é") outside
#guard refuses {circuits := #[plain {name := "plain", inputs := [nativeInput]}]} outside
#guard refuses {circuits := #[plain {name := "plain", outputs := [nativeOutput]}]} outside
#guard refuses {circuits := #[plain {name := "plain"}], controls := #[(`é, .null)]} outside
#guard refuses {circuits := #[plain {name := "plain"}], witnesses := #[{witness .native with circuit := `é}]}
  outside
private def exportedWitness (name : String) : Source := {
  circuits := #[plain {name := "plain"}]
  witnesses := #[{witness .native with
    exportName := name
    program := {picker .native with exports := (picker .native).exports.map ({· with name})}}]}
#guard (resolve (exportedWitness "e")).isOk
#guard refuses (exportedWitness "é") outside
#guard refuses {structured with contracts := #[{vault with name := `é}]} outside
#guard refuses (changedVault ({· with name := "é"})) outside
#guard refuses (changedVault ({· with state := [{name := "é", kind := .cell .native}]})) outside
#guard refuses (changedEntry ({· with name := "é"})) outside
#guard refuses (changedEntry ({· with effects := [.readCell "saved" "é" .native]})) outside
#guard refuses (changedEntry ({· with returns := [{name := "é", ty := .native, value := .native 1}]}))
  outside

private def unitView : ReturnView := {name := "é", environment := {}, type := .unit, fields := []}
#guard refuses (changedEntry ({· with returnViews := [unitView]})) outside
#guard refuses (changedEntry ({· with callInputViews := [{name := "é", fields := []}]})) outside
#guard refuses {structured with contracts := #[{vault with entries := [{
    circuit := entryCircuit.name, program := {saver with
      exports := saver.exports.map ({· with name := "é"})}, exportName := "é"}]}]} outside

private def step (name cell : String) (next : String := cell) : Migration :=
  {name, prior := [{name := cell, ty := .bool}]
   next := [{name := next, ty := .native, value := .native 1}]}

#guard (resolve {migrations := #[(`Step, step "Step" "count")]}).isOk
#guard refuses {migrations := #[(`é, step "Step" "count")]} outside
#guard refuses {migrations := #[(`Step, step "é" "count")]} outside
#guard refuses {migrations := #[(`Step, step "Step" "é" "count")]} outside
#guard refuses {migrations := #[(`Step, step "Step" "count" "é")]} outside

private def unsafeStem : String := "declaration name is not a safe artifact filename: "
private def slashed : Lean.Name := .str .anonymous "a/b"
private def slashedText : String := unsafeStem ++ slashed.toString

#guard refuses {circuits := #[{name := slashed, value := .evaluated {name := "plain"}}]} slashedText
#guard refuses {circuits := #[plain {name := "plain"}], controls := #[(slashed, .null)]} slashedText
#guard refuses {migrations := #[(slashed, step "Step" "count")]} slashedText
#guard refuses {structured with contracts := #[{vault with name := slashed}]} slashedText
#guard ["a/b", "a\\b", "a..b"].all fun name =>
  refuses (changedEntry ({· with name})) (unsafeStem ++ name)

private def secret : Input := {name := "secret", ty := .native, visibility := .private}
private def leaking : Circuit :=
  {name := "plain", inputs := [secret]
   outputs := [{name := "shown", ty := .native, value := .ref "secret"}]}
private def refusesSource (source : Source) (text : String) : Bool :=
  match resolve source with
  | .error (.located diagnostic) => diagnostic.message == text
  | _ => false

#guard refusesSource {circuits := #[plain {name := "plain", inputs := [secret, secret]}]}
  "duplicate circuit input"
#guard refusesSource {migrations := #[(`Step, {step "Step" "count" with prior := [], next := []})]}
  "a migration needs at least one prior cell"
#guard refusesSource (changedVault fun contract => {contract with state :=
      contract.state ++ contract.state})
  "duplicate state declaration"
#guard refusesSource {circuits := #[plain leaking]}
  "undisclosed private parameter 'secret' at <typed-ir>:1:1 reaches public output 'shown'; \
    use disclose(...) for the released value"
private def leakingEntry (entry : Entrypoint) : Entrypoint :=
  {entry with
    circuit := {entryCircuit with inputs := [secret]}
    effects := [.writeCell "saved" .native (.ref "secret")]}
#guard refusesSource (changedEntry leakingEntry)
  "undisclosed private parameter 'secret' at <typed-ir>:1:1 reaches public cell write 'saved'; \
    use disclose(...) for the released value"
#guard refusesSource {circuits := #[{plain {name := "plain"} with program? := some ({
    declarations := [{
      id := ⟨0, 0⟩, name := "show", parameters := [⟨"secret", .native⟩], result := .scalar .native
      body := [.return (some (.ref "secret"))]}]
    exports := [{name := "show", target := ⟨0, 0⟩, inputs := [secret]}]}, "show")}]}
  "undisclosed private parameter 'secret' at <typed source>:1:1 reaches public output 'result'; \
    source path: helper show; use disclose(...) for the released value"

#guard refuses {circuits := #[{name := .str .anonymous "a b", value := .evaluated {name :=
      "plain"}}]}
  "name '«a b»' has a character outside ASCII; use ASCII letters, digits and '_'"

private def withPlain (source : Source) : Source := {source with circuits := #[plain {name := "plain"}]}
private def controlled (plan : Lean.Json) : Source := withPlain {controls := #[(`alias, plan)]}
private def textual (name : String) : Lean.Json := .mkObj [("steps", .arr #[.mkObj [("name", .str name)]])]
private def spanned (fields : List (String × Lean.Json)) : Lean.Json :=
  .mkObj (("span", .mkObj [("file", .str "é.lean"), ("line", .num 1)]) :: fields)

#guard (resolve (controlled (textual "e"))).isOk
#guard refuses (controlled (textual "é")) outside
#guard refuses (controlled (.mkObj [("é", .null)])) outside
#guard refuses (controlled (.mkObj [("message", .str "é")])) outside
#guard refuses (controlled (.mkObj [("file", .str "é")])) outside
#guard refuses (controlled (.mkObj [("value", .str "é")])) outside
#guard refuses (controlled (.mkObj [("binding", .str "é")])) outside
#guard refuses (controlled (.mkObj [("binding", .str (textual "é").compress)])) outside
#guard (resolve (controlled (.mkObj [("binding", .str (spanned []).compress)]))).isOk
#guard (resolve (controlled (spanned [("message", .str "é")]))).isOk
#guard refuses (controlled (spanned [("name", .str "é")])) outside

private def exporting (name : String) : Source :=
  {circuits := #[{plain {name := "plain"} with program? := some ({
    declarations := [{id := ⟨0, 0⟩, name := "go", body := [.return none]}]
    exports := [{name, target := ⟨0, 0⟩}]}, name)}]}
#guard (resolve (exporting "e")).isOk
#guard refuses (exporting "é") outside

private def outputNamed (outputName : String) : SourceWitness := {witness .native with outputName}
#guard (resolve (withPlain {witnesses := #[outputNamed "e"]})).isOk
#guard refuses (withPlain {witnesses := #[outputNamed "é"]}) outside

private def namedPlan (item : SourceWitness) : String :=
  match Witness.prepare item.program item.exportName "pick" item.outputName with
  | .ok prepared => prepared.plan.compress
  | .error _ => ""
#guard (resolve (initialized (some (outputNamed "e")) (namedPlan (outputNamed "e")))).isOk
#guard refuses (initialized (some (outputNamed "é")) (namedPlan (outputNamed "é"))) outside

private def observed (name : String) : SourceWitness :=
  {witness .native with observation? := some (textual name).compress}
#guard (resolve (withPlain {witnesses := #[observed "e"]})).isOk
#guard refuses (withPlain {witnesses := #[observed "é"]}) outside

private def viewed (name field : String) : Source :=
  {circuits := #[{plain {name := "plain"} with inputViews := [{name, fields := [(field, .native)]}]}]}
#guard (resolve (viewed "e" "e")).isOk
#guard refuses (viewed "é" "e") outside
#guard refuses (viewed "e" "é") outside

private def labelled (value : String) (parameter : String := "seed") : Source :=
  changedVault fun contract => {contract with
    state := contract.state ++ [{name := "label", kind := .cell .opaqueString}]
    constructor := some {
      parameters := [{name := parameter, type := .scalar .native}]
      initializers := [{state := "label", type := .opaqueString, value := .opaqueStringLiteral value}]}}
#guard (resolve (labelled "é")).isOk
#guard refuses (labelled "é" "é") ":1:1: invalid constructor parameter 'é'"

#guard (nonAsciiName? ["\x7f"]).isNone

private def withoutEntries (name : Lean.Name) (state : String) : Source := withPlain {contracts := #[{
  name, contract := {name := "Bare", state := [{name := state, kind := .cell .native}], constructor := some {}}}]}
#guard (resolve (withoutEntries `Bare "e")).isOk
#guard refuses (withoutEntries `Bare "é") outside
#guard refuses (withoutEntries `é "e") outside

private def hosting (name : String) : Source := {structured with contracts := #[{vault with entries := [{
    circuit := entryCircuit.name, exportName := "put", program := {picker .native with
      ledger := saver.ledger
      declarations := [{
        id := ⟨0, 0⟩, name := "put"
        body := [
          .bind name (.scalar .native) (.witnessCall "pick-value" "choose" []),
          .writeCell "saved" .native (.disclose {} (.ref name)), .return none]}]
      exports := [{name := "put", target := ⟨0, 0⟩}]}}]}]}
#guard (resolve (hosting "e")).isOk
#guard refuses (hosting "é") outside

private def specializing (name : String) : Source :=
  let program : Specialization.Program := {
    declarations := [{id := ⟨0, 0⟩, name := "go", body := [.return none]}]
    exports := [{name, target := ⟨0, 0⟩}]}
  let text := match Specialization.specialize program name with
    | .ok result => (Lean.toJson result.signatureArtifact).compress
    | .error _ => ""
  {circuits := #[{plain {name := "plain"} with specialization? := some text}]}
#guard (resolve (specializing "e")).isOk
#guard refuses (specializing "é") outside

private def moduleOwner : SourceContract :=
  {name := `Owner, contract := {name := "Owner"}, circuits := [("pick", "Owner.inner.pick")]}
#guard moduleOwner.declarationOf "pick" == "Owner.inner.pick"
#guard moduleOwner.declarationOf "other" == "other"
#guard ({contracts := #[moduleOwner]} : Source).declarationOf `Owner "pick" == "Owner.inner.pick"
#guard ({contracts := #[moduleOwner]} : Source).declarationOf `Other "pick" == "pick"

private def valued (name : String) (value : Nat) : Circuit :=
  {name := "pick", outputs := [{name, ty := .native, value := .native value}]}
private def beside (circuit : SourceCircuit) (item : SourceWitness := witness .native) : Source :=
  {circuits := #[circuit], witnesses := #[item]}
private def outputsOf (source : Source) : Option (List (List String × Bool)) :=
  (resolve source).toOption.map fun resolved => resolved.circuits.toList.map fun item =>
    (item.circuit.outputs.map (·.name), item.relation?.isSome)

#guard refuses (beside (plain (valued "é" 7))) outside
#guard outputsOf (beside (plain (valued "given" 7))) == some [(["given"], false)]
#guard refuses (beside {name := `pick, value := .evaluated (valued "given" 7)})
  "witness circuit 'pick' does not match its declaration"

private def declaredPick : Circuit :=
  match Witness.prepare (picker .native) "pick" "pick" with
  | .ok prepared => prepared.circuit
  | .error _ => {name := "none"}
#guard outputsOf (beside {name := `pick, value := .evaluated declaredPick}) == some [(["result"], true)]
#guard [{declaredPick with constraints := [.eq (ty := .native) (.native 1) (.native 1)]},
    {declaredPick with inputs := declaredPick.inputs.modifyHead ({· with ty := .bool})}].all
  fun changed => refuses (beside {name := `pick, value := .evaluated changed})
    "witness circuit 'pick' does not match its declaration"
#guard refuses (beside {name := `pick, value := .evaluated {declaredPick with name := "other"}})
  "witness circuit 'pick' does not match its declaration"
#guard outputsOf (beside {name := `inner, value := .evaluated declaredPick}
  {witness .native with declaration := `inner}) == some [(["result"], true)]
