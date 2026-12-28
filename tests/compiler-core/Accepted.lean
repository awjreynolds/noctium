import Noctium.Compile.Accepted

open Noctium Noctium.Compile
open Lean (Json)

private def adding : Circuit := {
  name := "adding"
  inputs := [{name := "left", ty := .native, visibility := .public},
    {name := "right", ty := .native, visibility := .private}]
  outputs := [{name := "sum", ty := .native, value := .disclose {} (.add (.ref "left") (.ref "right"))}]
  constraints := [.eq (ty := .native) (.ref "left") (.native 7),
    .eq (ty := .native) (.ref "left") (.ref "right")]}

private def text (circuit : Circuit) : String :=
  match Backend.Zkir.lowerCircuit circuit shippedRewrites with
  | .ok relation => relation.pretty ++ "\n"
  | .error _ => ""

private def bytes (text : String) : List UInt8 := text.toUTF8.toList
private def target : Target := .circuit `adding adding
private def refusal (target : Target) (bytes : List UInt8) : Option String :=
  match checkCircuit target bytes with
  | .ok () => none
  | .error refusal => some refusal.text

private def refused (message : String) : Option String :=
  some ("circuit file 'adding.zkir' is not accepted: " ++ message)

#guard refusal target (bytes (text adding)) == none

private def swapped (byte : UInt8) : UInt8 := if byte == 49 then 50 else 49
private def survivors (source : List UInt8) : List Nat :=
  (List.range source.length).filter fun index =>
    (source[index]?.any fun byte => byte != 32 && byte != 10) &&
      (refusal target (source.modify index swapped)).isNone
#guard survivors (bytes (text adding)) == []

private def withoutRow (index : Nat) : Option String := do
  let tree ← (Json.parse (text adding)).toOption
  let rows ← (tree.getObjValAs? (Array Json) "instructions").toOption
  refusal target (bytes (tree.setObjVal! "instructions" (.arr (rows.eraseIdxIfInBounds index))).compress)
private def rowCount : Nat :=
  ((Json.parse (text adding)).bind (·.getObjValAs? (Array Json) "instructions")).toOption.elim 0 (·.size)
#guard rowCount > 4 && (List.range rowCount).all fun index => (withoutRow index).isSome

#guard (refusal target (bytes (text {adding with constraints := []}))).isSome
#guard refusal target [] == refused "missing JSON value"
#guard refusal target (bytes (text adding ++ "{}")) == refused "trailing JSON artifact bytes"

private def padded (size : Nat) : List UInt8 :=
  let source := bytes (text adding)
  source ++ List.replicate (size - source.length) 32
#guard circuitByteLimit == 4 * 1024 * 1024
#guard refusal target (padded circuitByteLimit) == none
#guard refusal target (padded (circuitByteLimit + 1)) == refused "JSON artifact exceeds qualified byte bound"

private def state : List StateDecl := [{name := "saved", kind := .cell .native}]
private def saving : Entrypoint := {
  name := "save", circuit := {name := "Vault.save", inputs := [
    {name := "amount", ty := .native, visibility := .public}]}
  effects := [.writeCell "saved" .native (.ref "amount")]}
private def callText (entry : Entrypoint) : String :=
  match Backend.Zkir.lowerEntrypoint state entry shippedRewrites with
  | .ok relation => relation.pretty ++ "\n"
  | .error _ => ""
#guard refusal (.call `Vault state saving) (bytes (callText saving)) == none
#guard (refusal (.call `Vault state {saving with effects := []}) (bytes (callText saving))).isSome
#guard (refusal (.circuit `saving saving.circuit) (bytes (callText saving))).isSome

private def withTrue (circuit : Circuit) : Circuit :=
  {circuit with constraints := .bool true :: circuit.constraints}
#guard refusal (.circuit `adding (withTrue adding)) (bytes (text (withTrue adding))) == none
private def savingTrue : Entrypoint := {saving with circuit := withTrue saving.circuit}
#guard refusal (.call `Vault state savingTrue) (bytes (callText savingTrue)) == none

private def step : Migration := {
  name := "Step", prior := [{name := "count", ty := .bool}]
  next := [{name := "count", ty := .native, value := .native 1}]}
private def stepText : String :=
  match step.lower shippedRewrites with
  | .ok (_, relation) => relation.pretty ++ "\n"
  | .error _ => ""
#guard refusal (.migration `Step step) (bytes stepText) == none
#guard (refusal (.migration `Step {step with next := [{name := "count", ty := .native, value := .native 2}]})
  (bytes stepText)).isSome

private def doubling : Circuit := {adding with name := "doubling", constraints := []}
private def both : List Target := [.circuit `adding adding, .circuit `doubling doubling]
private def file (path text : String) : WrittenFile := {path, text}
private def drafted : List WrittenFile :=
  [file "adding.zkir" (text adding), file "doubling.zkir" (text doubling), file "noctium.json" "{}"]
private def verdict (files : List WrittenFile) (targets : List Target := both) : String :=
  match complete targets files with
  | .ok ⟨written, _⟩ => String.intercalate " " (written.map (·.path))
  | .error refusal => refusal.text

#guard verdict drafted == "adding.zkir doubling.zkir noctium.json"
#guard verdict drafted.reverse == "adding.zkir doubling.zkir noctium.json"
#guard match complete both drafted with
  | .ok ⟨written, _⟩ => written.map (·.target?.map (·.path)) ==
      [some "adding.zkir", some "doubling.zkir", none] && written.map (·.text) == drafted.map (·.text)
  | .error _ => false
#guard (List.range 2).all fun index =>
  (verdict (drafted.eraseIdx index)).endsWith "is not accepted: the file is missing"
#guard (verdict [file "adding.zkir" (text doubling), file "doubling.zkir" (text adding)]).startsWith
  "circuit file 'adding.zkir' is not accepted: "
#guard (verdict (drafted.modify 1 fun item => {item with text := item.text ++ "x"})) ==
  "circuit file 'doubling.zkir' is not accepted: trailing JSON artifact bytes"
#guard verdict (drafted ++ [file "stray.zkir" (text adding)]) ==
  "circuit file 'stray.zkir' belongs to no selected circuit"
#guard verdict drafted [.circuit `adding adding] ==
  "circuit file 'doubling.zkir' belongs to no selected circuit"
#guard verdict (drafted ++ [file "Noctium.json" "{}"]) ==
  "two written files have the same name apart from letter case"
#guard verdict (drafted ++ [file "Adding.zkir" (text adding)]) ==
  "circuit file 'Adding.zkir' belongs to no selected circuit"
#guard verdict [file "adding.zkir" (text adding), file "Adding.zkir" (text adding)]
  [.circuit `adding adding, .circuit `Adding adding] ==
  "two written files have the same name apart from letter case"
