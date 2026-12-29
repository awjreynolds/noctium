import Noctium.Field

open Noctium.Field

def failed (result : Except String α) (text : String) : Bool :=
  match result with
  | .error message => message == text
  | .ok _ => false

def main : IO Unit := do
  for n in [0, 1, 255, 256, modulus - 1] do
    let bytes ← IO.ofExcept ((encode n).mapError fun error => s!"encode {n}: {error}")
    unless bytes.size == 32 do throw (IO.userError "incorrect width")
    let decoded ← IO.ofExcept ((decode bytes).mapError fun error => s!"decode {n}: {error}")
    unless decoded == n do throw (IO.userError s!"canonical roundtrip failed for {n}")
  unless failed (encode modulus) "noncanonical Native field value" do
    throw (IO.userError "modulus accepted")
  unless failed (decode ByteArray.empty)
      "Native field encoding must contain exactly 32 bytes" do
    throw (IO.userError "empty encoding accepted")
  unless failed (decode (ByteArray.mk (Array.replicate 32 255)))
      "noncanonical Native field encoding" do
    throw (IO.userError "out-of-field encoding accepted")
  let bytes ← IO.ofExcept (encode 256)
  unless bytes[0]! == 0 && bytes[1]! == 1 do
    throw (IO.userError "encoding is not little-endian")
  unless failed (decode (ByteArray.mk (Array.replicate 33 0)))
      "Native field encoding must contain exactly 32 bytes" do
    throw (IO.userError "overlong encoding accepted")
  let mut boundary ← IO.ofExcept (encode (modulus - 1))
  boundary := boundary.set! 0 (boundary[0]! + 1)
  unless failed (decode boundary) "noncanonical Native field encoding" do
    throw (IO.userError "modulus decoded")
  IO.println "canonical Native encoding checks passed"
