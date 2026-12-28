import Noctium.Backend.Zkir
import Noctium.Frontend

open Lean Elab Command
open scoped Noctium
open Noctium

set_option hygiene false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

-- Expand the ordered source arguments rather than copying a thousand literals.
-- The final field stays dynamic so a changed message exercises the same relation.
elab "schnorrCases " ordinary:ident readable:ident size:num : command => do
  let mut fields := #[]
  for index in [1:size.getNat] do
    fields := fields.push (← `(nlexpr| $(Syntax.mkNumLit (toString index)):num))
  let last := mkIdent `lastField
  fields := fields.push (← `(nlexpr| $last:ident))
  let r ← if size.getNat == 1024 then `(nlexpr| jubjubNeg(jubjubNeg(announcement)))
    else `(nlexpr| announcement)
  elabCommand (← `(noctium_circuit $ordinary where
    public $last:ident : Native
    public announcement : JubjubPoint
    public response : JubjubScalar
    public key : JubjubPoint
    output valid : Bool := jubjubSchnorrVerify([$fields:nlexpr,*], $r, response, key)
  end))
  elabCommand (← `(noctium_witness_circuit $readable where
    public $last:ident : Native
    public announcement : JubjubPoint
    public response : JubjubScalar
    public key : JubjubPoint
    output valid : Bool := jubjubSchnorrVerify([$fields:nlexpr,*], $r, response, key)
  end))

schnorrCases ordinary1020 readable1020 1020
schnorrCases ordinary1021 readable1021 1021
schnorrCases ordinary1024 readable1024 1024

elab "edCases " ordinary:ident readable:ident size:num : command => do
  elabCommand (← `(noctium_circuit $ordinary where
    public message : Bytes $size:num
    public r : Curve25519Point
    public s : Curve25519Scalar
    public key : Curve25519Point
    output valid : Bool := ed25519Verify(message, r, s, key)
  end))
  elabCommand (← `(noctium_witness_circuit $readable where
    public message : Bytes $size:num
    public r : Curve25519Point
    public s : Curve25519Scalar
    public key : Curve25519Point
    output valid : Bool := ed25519Verify(message, r, s, key)
  end))

edCases ordinary960 readable960 960
edCases ordinary961 readable961 961
edCases ordinaryMaxBytes readableMaxBytes 1024

noctium_contract SignatureBounds where
  entry schnorr1020 uses ordinary1020 where
    return signatureValid : Bool := valid
  end
  entry schnorr1021 uses ordinary1021 where
    return signatureValid : Bool := valid
  end
  entry witnessSchnorr1020 uses readable1020 where
    return signatureValid : Bool := valid
  end
  entry witnessSchnorr1021 uses readable1021 where
    return signatureValid : Bool := valid
  end
  entry schnorr1024 uses ordinary1024 where
    return signatureValid : Bool := valid
  end
  entry witnessSchnorr1024 uses readable1024 where
    return signatureValid : Bool := valid
  end
  entry ed960 uses ordinary960 where
    return signatureValid : Bool := valid
  end
  entry ed961 uses ordinary961 where
    return signatureValid : Bool := valid
  end
  entry ed1024 uses ordinaryMaxBytes where
    return signatureValid : Bool := valid
  end
  entry witnessEd1024 uses readableMaxBytes where
    return signatureValid : Bool := valid
  end
  entry witnessEd960 uses readable960 where
    return signatureValid : Bool := valid
  end
  entry witnessEd961 uses readable961 where
    return signatureValid : Bool := valid
  end
end

-- The vector budget and FAB byte-atom budget bound the message itself.
/--
error: jubjubSchnorrVerify message exceeds 1024 Native fields
---
error: jubjubSchnorrVerify message exceeds 1024 Native fields
-/
#guard_msgs in
schnorrCases ordinaryTooManyFields readableTooManyFields 1025

/--
error: ed25519Verify message exceeds 1024 bytes
---
error: ed25519Verify message exceeds 1024 bytes
-/
#guard_msgs in
edCases ordinaryTooManyBytes readableTooManyBytes 1025

-- The wider hash requires x and y from each of the same two bound points.
private def swapped : Noctium.Expr .native := .transientHash ([
    .jubjubCoordinate (.ref "r") 0, .jubjubCoordinate (.ref "key") 1,
    .jubjubCoordinate (.ref "key") 0, .jubjubCoordinate (.ref "r") 1] ++
    List.replicate 1021 (.native 0))

#guard match (swapped.validate Capabilities.crypto
  [("r", .jubjubPoint), ("key", .jubjubPoint)]) with
  | .error e => e == "transient_hash input count exceeds the maximum of 1024"
  | .ok _ => _root_.Bool.false

private def singleHashShape (entrypoint : String) : Option (String × List Nat) := do
  let operation ← SignatureBounds.entrypoints.find? (·.name == entrypoint)
  let relation ← (Backend.Zkir.lowerEntrypoint SignatureBounds.state operation).toOption
  let rows ← (relation.getObjValAs? (List Json) "instructions").toOption
  let [hash] := rows.filter (fun op =>
      ["transient_hash", "sha512"].contains ((op.getObjValAs? String "op").toOption.getD ""))
    | none
  let opcode ← (hash.getObjValAs? String "op").toOption
  if opcode == "transient_hash" then
    let fields ← (hash.getObjValAs? (List String) "inputs").toOption
    return (opcode, [fields.length])
  let atoms ← (hash.getObjValAs? (List Json) "alignment").toOption
  let lengths ← atoms.mapM fun atom => do
    let value ← (atom.getObjVal? "value").toOption
    (value.getObjValAs? Nat "length").toOption
  return (opcode, lengths)

#guard [1020, 1021, 1024].all fun count =>
  ["schnorr", "witnessSchnorr"].all fun stem =>
    singleHashShape (stem ++ toString count) == some ("transient_hash", [count + 4])

#guard [(960, [1024]), (961, [32, 32, 961]), (1024, [32, 32, 1024])].all fun (count, widths) =>
  ["ed", "witnessEd"].all fun stem =>
    singleHashShape (stem ++ toString count) == some ("sha512", widths)
