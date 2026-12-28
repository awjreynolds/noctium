import Noctium.Backend.NativeMeaning

namespace Noctium.Backend.Native

open Lean

def ensure (condition : Bool) (message : String) : Except String Unit :=
  if condition then pure () else throw message

private def objectFields (value : Json) : Except String (List String) := do
  pure ((← value.getObj?).toList.map Prod.fst)

def fields (value : Json) (expected : List String) : Except String Unit := do
  let actual ← objectFields value
  ensure (actual.length == expected.length && actual.eraseDups.length == actual.length &&
    actual.all expected.contains && expected.all actual.contains)
    "missing, unknown or mismatched native instruction fields"

def stringField (value : Json) (name : String) : Except String String := do
  (← value.getObjVal? name).getStr?

def arrayField (value : Json) (name : String) : Except String (Array Json) := do
  (← value.getObjVal? name).getArr?

def natField (value : Json) (name : String) : Except String Nat := do
  let item ← value.getObjVal? name
  let number ← item.getNat?
  ensure (item.compress == toString number) "native integer metadata must use canonical natural JSON numbers"
  pure number

def hexDigit (value : Char) : Option Nat :=
  if '0' ≤ value && value ≤ '9' then some (value.toNat - '0'.toNat)
  else if 'a' ≤ value && value ≤ 'f' then some (value.toNat - 'a'.toNat + 10)
  else none

def hexBytes : List Char → Option (List Nat)
  | [] => some []
  | high :: low :: rest => do
    let high ← hexDigit high
    let low ← hexDigit low
    pure ((high * 16 + low) :: (← hexBytes rest))
  | _ => none

/-- Exactly the canonical little-endian field syntax emitted by this producer. -/
def immediate (text : String) : Except String Nat := do
  ensure (text.startsWith "0x") "native immediate must start with lowercase 0x"
  let some bytes := hexBytes (text.toList.drop 2) | throw "invalid native hexadecimal immediate"
  ensure (!bytes.isEmpty && bytes.length ≤ 32) "native immediate has an invalid byte width"
  ensure (bytes.length == 1 || bytes.getLast? != some 0) "nonminimal native immediate"
  let number := littleEndian bytes
  ensure (number < Field.modulus) "noncanonical native field immediate"
  pure number

theorem nBindOk {ε α β} {first : Except ε α} {next : α → Except ε β}
    {value : β} : (first >>= next) = .ok value ↔
    ∃ intermediate, first = .ok intermediate ∧ next intermediate = .ok value := by
  cases first <;> simp [Bind.bind, Except.bind]

theorem nEnsureOk {condition : Bool} {message : String} :
    ensure condition message = .ok () ↔ condition = true := by
  cases condition <;> simp [ensure] <;> rfl

def width (instruction : Json) : Except String Nat := do
  let bits ← natField instruction "bits"
  ensure (0 < bits && bits ≤ ScalarPolicy.maxBits) "unsupported native bit width"
  pure bits

def nativeType (value : Json) : Except String Unit := do
  ensure ((← value.getStr?) == "Scalar<BLS12-381>") "unsupported native value type/encoding"

end Noctium.Backend.Native
