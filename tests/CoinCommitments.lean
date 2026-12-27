import Noctium.Backend.Zkir

open Noctium Noctium.Backend

private abbrev Amount := Ty.uint (2 ^ 128 - 1)

private def hashes (digests : List (Expr (.bytes 32))) : Option Nat := Except.toOption do
  let program ← Zkir.lowerCircuit {
    name := "coins"
    outputs := digests.zipIdx.map fun (value, index) =>
      {name := s!"digest{index}", ty := .bytes 32, value}
    inputs := [
      {name := "nonce", ty := .bytes 32, visibility := .public},
      {name := "color", ty := .bytes 32, visibility := .public},
      {name := "amount", ty := Amount, visibility := .public},
      {name := "self", ty := .bytes 32, visibility := .public},
      {name := "other", ty := .bytes 32, visibility := .public},
      {name := "more", ty := Amount, visibility := .public},
      {name := "isContract", ty := .bool, visibility := .public}]}
  let rows ← (Native.arrayField program "instructions").mapError fun message =>
    {span := {}, message}
  return rows.toList.countP (Native.opcode · == "persistent_hash")

private def nonce : Expr (.bytes 32) := .ref "nonce"
private def color : Expr (.bytes 32) := .ref "color"
private def self : Expr (.bytes 32) := .ref "self"
private def other : Expr (.bytes 32) := .ref "other"
private def amount : Expr Amount := .ref "amount"
private def more : Expr Amount := .ref "more"

private def paid (isContract : Expr .bool) := Wire.shieldedActionDigest (.output isContract)
private def received := Wire.shieldedActionDigest .receive nonce color amount self

#guard hashes [received] == some 1
#guard hashes [paid (.bool true) nonce color amount self, received] == some 1
#guard hashes [paid (.bool false) nonce color amount self,
  paid (.bool false) nonce color amount self] == some 1

#guard hashes [paid (.bool true) other color amount self, received] == some 2
#guard hashes [paid (.bool true) nonce other amount self, received] == some 2
#guard hashes [paid (.bool true) nonce color more self, received] == some 2
#guard hashes [paid (.bool true) nonce color amount other, received] == some 2
#guard hashes [paid (.bool true) color nonce amount self, received] == some 2
#guard hashes [paid (.bool false) nonce color amount self, received] == some 2
#guard hashes [paid (.ref "isContract") nonce color amount self, received] == some 2
#guard hashes [Wire.shieldedActionDigest .input nonce color amount self, received] == some 2

private def pair (left right : Expr (.bytes 32)) : Expr (.bytes 32) :=
  .persistentHashVector32 [left, right]

#guard hashes [pair nonce color, pair nonce color] == some 1
#guard hashes [pair nonce color, pair nonce other] == some 2
#guard hashes [pair nonce color, pair other color] == some 2
#guard hashes [pair nonce color, pair color nonce] == some 2
#guard hashes [pair nonce color, .sha256 (.concatBytes nonce color)] == some 2

private def number (low high : Nat) : Expr (.bytes 32) :=
  .bytesLiteral 32 (low :: List.replicate 30 0 ++ [high])

#guard hashes [pair nonce (number 2 1), pair nonce (number 2 1)] == some 1
#guard hashes [pair nonce (number 2 1), pair nonce (number 3 1)] == some 2
#guard hashes [pair nonce (number 2 1), pair nonce (number 2 3)] == some 2
#guard hashes [pair (number 2 1) nonce, pair (number 3 1) nonce] == some 2
#guard hashes [pair (number 2 1) nonce, pair (number 2 3) nonce] == some 2
#guard hashes [.persistentHash32 (number 2 1),
  .persistentHashNativeVector [.native 1, .native 2]] == some 2

private def fixedDigest (first second last : Nat) (length := 134) : Expr (.bytes 32) :=
  .sha256 (.bytesLiteral length
    ([first] ++ List.replicate 30 0 ++ [second] ++ List.replicate 92 0 ++
      [last] ++ List.replicate (length - 125) 0))

#guard hashes [fixedDigest 1 2 3, fixedDigest 1 2 3] == some 1
#guard hashes [fixedDigest 1 2 3, fixedDigest 1 2 4] == some 2
#guard hashes [fixedDigest 1 2 3, fixedDigest 4 2 3] == some 2
#guard hashes [fixedDigest 1 2 3, fixedDigest 2 1 3] == some 2
#guard hashes [fixedDigest 1 2 3, fixedDigest 1 2 3 133] == some 2

example : received = Expr.persistentHashFab {} (.tuple [
    .bytes 21, .bytes 32, .bytes 32, .scalar (.uint (2 ^ 128 - 1)), .bytes 1, .bytes 32]) [
      ⟨.bytes 21, .bytesLiteral 21 ("midnight:zswap-cc[v1]".toList.map Char.toNat)⟩,
      ⟨.bytes 32, nonce⟩, ⟨.bytes 32, color⟩, ⟨Amount, amount⟩,
      ⟨.bytes 1, .bytesLiteral 1 [0]⟩, ⟨.bytes 32, self⟩] := rfl
