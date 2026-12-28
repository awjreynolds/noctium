import Noctium.Field

open Lean

namespace Noctium.Verification.NativeRelationJson

def ensure (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

def objectFields (value : Json) : Except String (List String) := do
  pure ((← value.getObj?).toList.map Prod.fst)

def exactFields (value : Json) (expected : List String) : Except String Unit := do
  let actual ← objectFields value
  ensure (actual.length == expected.length && actual.eraseDups.length == actual.length &&
    actual.all expected.contains && expected.all actual.contains)
    "missing, unknown or mismatched native JSON fields"

def hexDigit (value : Char) : Option Nat :=
  if '0' ≤ value && value ≤ '9' then some (value.toNat - '0'.toNat)
  else if 'a' ≤ value && value ≤ 'f' then some (value.toNat - 'a'.toNat + 10)
  else none

def decodeHexBytes : List Char → Except String (List Nat)
  | [] => pure []
  | high :: low :: rest => do
    let some high := hexDigit high | throw "invalid native hexadecimal immediate"
    let some low := hexDigit low | throw "invalid native hexadecimal immediate"
    pure ((high * 16 + low) :: (← decodeHexBytes rest))
  | _ => throw "native immediate must contain complete lowercase hexadecimal bytes"

def littleEndianValue : List Nat → Nat
  | [] => 0
  | byte :: rest => byte + 256 * littleEndianValue rest

def decodeImmediate (text : String) : Except String Nat := do
  ensure (text.startsWith "0x") "native immediate must start with lowercase 0x"
  let bytes ← decodeHexBytes (text.toList.drop 2)
  ensure (!bytes.isEmpty && bytes.length ≤ 32) "native immediate has an invalid byte width"
  ensure (bytes.length == 1 || bytes.getLast? != some 0) "nonminimal native immediate"
  let number := littleEndianValue bytes
  ensure (number < Field.modulus) "noncanonical native field immediate"
  pure number

def validIdentifier (name : String) : Bool :=
  name.startsWith "%" && name.length > 1 && name.utf8ByteSize ≤ 1024

scoped macro "readNativeOperand " value:term:max immediate:term:max reference:term:max : term =>
  `(do
    let text ← ($value).getStr?
    if text.startsWith "0x" then
      return $immediate (← decodeImmediate text)
    ensure (validIdentifier text) "invalid native SSA reference"
    return $reference text)

end Noctium.Verification.NativeRelationJson

namespace Noctium.Zkir

open Verification.NativeRelationJson

inductive OperandValue where
  | immediate (value : Int)
  | reference (name : String)
  deriving DecidableEq, Repr

def parseOperand (text : String) : Except String OperandValue := do
  if text.startsWith "-0x" then
    return .immediate (-Int.ofNat (← decodeImmediate (text.drop 1).toString))
  readNativeOperand (Json.str text) (fun n => OperandValue.immediate n) OperandValue.reference

structure Operand where
  text : String
  value : OperandValue
  decoded : parseOperand text = .ok value
  deriving DecidableEq, Repr

def Operand.read (text : String) : Except String Operand :=
  match h : parseOperand text with
  | .ok value => .ok ⟨text, value, h⟩
  | .error e => .error e

theorem Operand.read_text (x : Operand) : Operand.read x.text = .ok x := by
  unfold Operand.read
  split
  · rename_i value h
    have eq := Except.ok.inj (h.symm.trans x.decoded)
    subst value
    rfl
  · rename_i e h
    rw [x.decoded] at h
    contradiction

structure Immediate where
  text : String
  value : Int
  decoded : parseOperand text = .ok (.immediate value)
  deriving DecidableEq, Repr

def Immediate.read (text : String) : Except String Immediate :=
  match h : parseOperand text with
  | .ok (.immediate value) => .ok ⟨text, value, h⟩
  | .ok (.reference _) => .error "constant encoding requires an immediate"
  | .error e => .error e

theorem Immediate.read_text (x : Immediate) : Immediate.read x.text = .ok x := by
  unfold Immediate.read
  split
  · rename_i value h
    have eq := OperandValue.immediate.inj (Except.ok.inj (h.symm.trans x.decoded))
    subst value
    rfl
  all_goals
    rename_i _ h
    rw [x.decoded] at h
    cases h

end Noctium.Zkir
