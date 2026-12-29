import tests.EitherKey.Attempt
import tests.EitherKey.Control
import tests.EitherKey.Leak
import proofs.EitherKeyBytes

namespace EitherKeyLiterals

open EitherKeyRules EitherKeyTest Lean Elab Command
open Noctium.Verification.NativeRelation (Scalar one scalar zero)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenNative (outNames outputs Step inName)

def addList (name : Name) (type : Expr) (items : List Expr) : CoreM Unit := do
  let add (name : Name) (value : Expr) := addAndCompile <| .defnDecl {
    name, levelParams := [], type := mkApp (mkConst ``List [.zero]) type, value
    hints := .abbrev, safety := .safe }
  let empty := mkApp (mkConst ``List.nil [.zero]) type
  let mut whole := empty
  for i in (List.range ((items.length + 255) / 256)).reverse do
    let part := name.str s!"part{i}"
    add part <| ((items.drop (256 * i)).take 256).foldr
      (mkApp3 (mkConst ``List.cons [.zero]) type) empty
    whole := mkApp3 (mkConst ``List.append [.zero]) type (mkConst part) whole
  add name whole

def addBytes (name : Name) (bytes : List UInt8) : CoreM Unit :=
  addList name (mkConst ``UInt8) <| bytes.map fun byte =>
    mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit byte.toNat)

def leakStop : Noctium.Entrypoint := EitherKeyLeak.entrypoints[0]'(by decide)

def controlStop : Noctium.Entrypoint := EitherKeyControl.entrypoints[0]'(by decide)

def codeA : Bytes32 := ⟨List.replicate 32 1, by decide, by decide⟩
def codeB : Bytes32 := ⟨List.replicate 32 2, by decide, by decide⟩
def start : Switch := Switch.first codeA codeB

abbrev Table := List (String × Nat)

def tabled (natives : Table) (hashed : String) (code : Bytes32) : Witness where
  native name := scalar ((natives.lookup name).getD 0)
  point _ := (0, 1)
  exponent _ := ⟨0, by decide⟩
  digest name := if name = hashed then code.bytes else []

def natives (code : Bytes32) : Except String (Table × String) := do
  let rows ← Noctium.EffectCall.unsharedRows (← emitted EitherKeyLeak leakStop)
  let w := assignment leakStop id start code false rows
  let names := rows.flatMap fun row => outNames row ++ inName row
  let hashes := rows.flatMap fun row => match row with
    | .base (.shared (.persistentHash _ _ dst)) => [dst]
    | _ => []
  let [hashed] := hashes | throw "one hash row expected"
  return (names.map fun name => (name, (w.native name).val), hashed)

def addTable (name : Name) (table : Table) : CoreM Unit :=
  addList name (toTypeExpr (String × Nat)) (table.map toExpr)

def swapped (text : String) : String := text.replace "\"op\": \"or\"" "\"op\": \"and\""

run_cmd liftCoreM do
  let leak ← ofExcept (emitted EitherKeyLeak leakStop)
  addBytes `EitherKeyLiterals.leak leak
  addBytes `EitherKeyLiterals.control (← ofExcept (emitted EitherKeyControl controlStop))
  for (name, code) in [(`EitherKeyLiterals.nativesA, codeA), (`EitherKeyLiterals.nativesB, codeB)] do
    let (table, hashed) ← ofExcept (natives code)
    unless hashed == "%v60" do throwError "the hash row writes {hashed}"
    addTable name table
  let some text := String.fromUTF8? ⟨EitherKeyBytes.circuit.toArray⟩ | throwError "not UTF-8"
  let other := swapped text
  unless (text.splitOn "\"op\": \"or\"").length == 2 && other != text do
    throwError "one disjunction expected"
  addBytes `EitherKeyLiterals.both other.toUTF8.toList

end EitherKeyLiterals
