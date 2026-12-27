import Noctium.IR
import Noctium.EntryPointHash

namespace Noctium.InnerProofs

structure Key where
  processed : ByteArray
  sha256 : String
  fields : List String
  carriedAccumulators : Nat

structure Request where
  witness : String
  bindings : List (String × String)

structure VerifyProofs where
  key : Key
  requests : List Request

structure PublicField where
  private mk ::
  name : String
  identifier : String

structure Statement where
  witness : String
  operands : List PublicField

structure Checked where
  private mk ::
  key : Key
  first : Statement
  rest : List Statement

private def publicInputCount (bytes : ByteArray) : Except String Nat := do
  let b := bytes.data
  unless b.size ≥ 27 && b.extract 0 5 == #[0, 4, 0, 0, 0] do
    throw "expected a bare KZG MidnightVK with architecture version 4"
  unless (b.extract 5 18).all (· ≤ 1) && b[18]! ≥ 5 && b[19]! > 0 do
    throw "invalid inner key architecture"
  let k ← match b[20]! with
    | 0 => pure 21
    | 1 =>
      if b[21]! > 0 && b[21]! ≤ 63 then pure 22
      else throw "invalid inner key range-check width"
    | _ => throw "invalid inner key range-check option"
  unless b.size > k + 5 && b[k]! > 0 && b[k]! ≤ 32 do
    throw "invalid inner key domain or missing key body"
  return (List.range 4).foldl (fun n i => n + b[k + 1 + i]!.toNat * 256 ^ i) 0

private def checkStatement (entry : Entrypoint) (key : Key) (request : Request) :
    Except String Statement := do
  unless request.bindings.map Prod.fst == key.fields do
    throw "inner statement must bind every key field in declaration order"
  let operands ← request.bindings.mapM fun (_, name) => do
    let some input := entry.circuit.inputs.find? (·.name == name)
      | throw s!"unknown inner statement input '{name}'"
    unless input.visibility == .«public» && input.ty == .native do
      throw s!"inner statement input '{name}' must be a public Native field"
    let [identifier] := input.nativeIdentifiers | throw "expected one Native input slot"
    pure (⟨name, identifier⟩ : PublicField)
  return ⟨request.witness, operands⟩

def check (entry : Entrypoint) (effect : VerifyProofs) : Except String Checked := do
  let key := effect.key
  unless key.carriedAccumulators == 0 do
    throw "inner proofs carrying accumulators are unsupported"
  unless key.fields.length ∈ [1, 2, 3] && key.fields.all (· != "") &&
      key.fields.eraseDups == key.fields do
    throw "declare one to three distinct named Native fields"
  unless EntryPointHash.sha256Hex key.processed == key.sha256 do
    throw "inner key SHA-256 mismatch"
  unless (← publicInputCount key.processed) == key.fields.length do
    throw "inner key public input count disagrees with its declaration"
  let first :: rest := effect.requests | throw "verifyProofs requires at least one proof"
  let names := effect.requests.map Request.witness
  unless names.all (· != "") && names.eraseDups == names do
    throw "inner proof witness names must be nonempty and unique"
  return ⟨key, ← checkStatement entry key first, ← rest.mapM (checkStatement entry key)⟩

end Noctium.InnerProofs
