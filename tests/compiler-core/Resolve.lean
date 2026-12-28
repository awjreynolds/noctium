import Noctium.Compile.Resolve

open Noctium Noctium.Helpers Noctium.Compile

private def saver : Program := {
  ledger := [{name := "saved", kind := .cell .native}]
  declarations := [{
    id := ⟨0, 0⟩, name := "save", parameters := [⟨"value", .native⟩]
    body := [.writeCell "saved" .native (.ref "value"), .return none]}]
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
    entry.circuit.inputs.map (·.name) == ["value"] && entry.effects.length == 1

#guard match resolve structured with
  | .ok {contracts := #[(`Vault, contract)], circuits := #[(`Vault.put.circuit, circuit)], ..} =>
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
#guard match resolve {circuits := #[{plain {name := "plain"} with specialization? := some "{"}]} with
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
      constructor := some {witness := some {name := "chosen", type := .native, circuit := "pick", control}}}}]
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
#guard refuses {circuits := #[plain {name := "plain"}], witnesses := #[witness (.bytes 1024)]}
  ":1:1: native producer invariant: native producer resource limit exceeded"
#guard refuses (initialized (some (witness (.bytes 1024))) (preparedPlan (.bytes 1024)))
  ":1:1: native producer invariant: native producer resource limit exceeded"
#guard match resolve {circuits := #[plain {name := "plain"}], witnesses := #[witness .native]} with
  | .ok {witnesses := #[(_, compiled)], ..} =>
    (compiled.binding.getObjVal? "nativeRelation").isOk && (compiled.plan.getObjVal? "binding").isOk
  | _ => false
