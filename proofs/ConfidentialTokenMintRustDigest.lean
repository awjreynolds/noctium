import proofs.ConfidentialTokenMintJubjubConversion
import proofs.ConfidentialTokenMintSeedCompleteness

/-! BytesIntoNatives in midnight-zkir 57039d9 and the Field/Bytes32 subset
of the ledger a2b3012 FAB parser. The mint decoder requires exact arity.
The parser here keeps that requirement even for a trailing unused field.
SHA-256 itself remains a separate oracle. -/

namespace OpenZeppelinPort.ConfidentialTokenMintRustDigest

open Noctium Noctium.Verification NativeRelation
open NativeRelationJson (littleEndianValue)
open Noctium.Zkir (HashAtom)
open ConfidentialTokenMintNativeMeaning (ValidDigest littleEndian preimage)
open ConfidentialTokenMintJubjubConversion (readLimbs readLimbs_exact)

private theorem zero_suffix (n size : Nat) (fits : n < 256 ^ size) :
    (littleEndian n size).any (· != 0) = _root_.Bool.false ↔ n = 0 := by
  induction size generalizing n with
  | zero => simp [littleEndian]; omega
  | succ size ih =>
    rw [Nat.pow_succ] at fits
    simp [littleEndian, ih (n / 256) (by omega)]
    omega

private theorem padding (n size width : Nat) (fits : n < 256 ^ size) (bound : width ≤ size) :
    ((littleEndian n size).drop width).any (· != 0) = _root_.Bool.false ↔ n < 256 ^ width := by
  induction width generalizing size n with
  | zero => simp [zero_suffix n size fits]
  | succ width ih =>
    cases size with
    | zero => omega
    | succ size =>
      rw [Nat.pow_succ] at fits
      rw [littleEndian, List.drop_succ_cons, ih _ _ (by omega) (by omega), Nat.pow_succ]
      omega

private theorem take_le (n size width : Nat) (bound : width ≤ size) :
    (littleEndian n size).take width = littleEndian n width := by
  induction width generalizing size n with
  | zero => simp [littleEndian]
  | succ width ih =>
    cases size with
    | zero => omega
    | succ size => simp [littleEndian, ih _ size (by omega)]

def bytesFrom (v : Scalar) (width : Nat) : Option (List Nat) :=
  let raw := littleEndian v.val 32
  if (raw.drop width).any (· != 0) then none else some (raw.take width)

theorem bytesFrom_exact (v : Scalar) (width : Nat) (bound : width ≤ 32) :
    bytesFrom v width =
      if v.val < 256 ^ width then some (littleEndian v.val width) else none := by
  have fits : v.val < 256 ^ 32 := Nat.lt_trans v.isLt (by decide)
  have clean := padding v.val 32 width fits bound
  rw [bytesFrom, take_le _ _ _ bound]
  cases h : ((littleEndian v.val 32).drop width).any (· != 0) <;>
    simp [h] at clean ⊢ <;> simp [clean]

/-- FAB consumes the one-byte remainder first and copies it to offset 31. -/
def hashBytes : List HashAtom → List Scalar → Option (List Nat)
  | [], [] => some []
  | .field :: rest, v :: more =>
    (hashBytes rest more).map (littleEndian v.val 32 ++ ·)
  | .bytes32 :: rest, hi :: lo :: more => do
    let last ← bytesFrom hi 1
    let first ← bytesFrom lo 31
    let tail ← hashBytes rest more
    return first ++ last ++ tail
  | _, _ => none

theorem hashBytes_eq (atoms : List HashAtom) (inputs : List Scalar) :
    hashBytes atoms inputs = preimage atoms inputs := by
  induction atoms generalizing inputs with
  | nil => cases inputs <;> rfl
  | cons atom rest ih =>
    cases inputs with
    | nil => cases atom <;> rfl
    | cons x xs =>
      cases atom with
      | field => rw [hashBytes, preimage, ih]
      | bytes32 =>
        cases xs with
        | nil => rfl
        | cons y ys =>
          rw [hashBytes, preimage, bytesFrom_exact _ _ (by decide),
            bytesFrom_exact _ _ (by decide), ih]
          by_cases high : x.val < 256
          · have last : littleEndian x.val 1 = [x.val] := by
              simp [littleEndian, Nat.mod_eq_of_lt high]
            by_cases low : y.val < 2 ^ 248 <;> cases preimage rest ys <;>
              simp [high, low, last, show 256 ^ 31 = 2 ^ 248 by decide]
          · simp [high]

/-- The VM zero-pads each chunk to a full native field buffer. -/
def pack (chunk : List Nat) : Scalar :=
  scalar (readLimbs 4 (chunk ++ List.replicate (32 - chunk.length) 0))

private theorem padded_le (chunk : List Nat) (k : Nat) :
    littleEndianValue (chunk ++ List.replicate k 0) = littleEndianValue chunk := by
  induction chunk with
  | nil =>
    simp only [List.nil_append, littleEndianValue]
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, littleEndianValue, ih]
  | cons x xs ih => simp [littleEndianValue, ih]

theorem pack_eq (chunk : List Nat) (size : chunk.length ≤ 31) :
    pack chunk = scalar (littleEndianValue chunk) := by
  rw [pack, readLimbs_exact _ _ (by simp only [List.length_append, List.length_replicate]; omega),
    padded_le]

def outputs (digest : List Nat) : Scalar × Scalar :=
  (pack (digest.take 31), pack (digest.drop 31))

theorem outputs_exact {digest : List Nat} (valid : ValidDigest digest) :
    outputs digest =
      (scalar (littleEndianValue (digest.take 31)), scalar (digest[31]?.getD 0)) := by
  have len := valid.1
  have pos : 31 < digest.length := by omega
  rw [outputs, pack_eq _ (by rw [List.length_take]; omega),
    pack_eq _ (by rw [List.length_drop]; omega), List.drop_eq_getElem_cons pos,
    List.drop_eq_nil_of_le (by omega), List.getElem?_eq_getElem pos]
  simp [littleEndianValue]

theorem digest_roundtrip {digest : List Nat} (valid : ValidDigest digest) :
    hashBytes [.bytes32] [(outputs digest).2, (outputs digest).1] = some digest := by
  rw [hashBytes_eq, outputs_exact valid]
  exact ConfidentialTokenMintSeedCompleteness.digest_preimage valid

theorem outputs_injective {a b : List Nat} (ha : ValidDigest a) (hb : ValidDigest b)
    (same : outputs a = outputs b) : a = b := by
  have left := digest_roundtrip ha
  rw [same, digest_roundtrip hb] at left
  exact (Option.some.inj left).symm

/-- Recover field operands from the un-hashed byte string, using the
original alignment. A Bytes32 atom reverses the two output fields. -/
def recover : List HashAtom → List Nat → List Scalar
  | [], _ => []
  | .field :: rest, data =>
    scalar (littleEndianValue (data.take 32)) :: recover rest (data.drop 32)
  | .bytes32 :: rest, data =>
    scalar (data[31]?.getD 0) :: scalar (littleEndianValue (data.take 31)) ::
      recover rest (data.drop 32)

private theorem scalar_val (x : Scalar) : scalar x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem recover_exact {atoms : List HashAtom} {values : List Scalar} {data : List Nat}
    (ok : hashBytes atoms values = some data) : recover atoms data = values := by
  rw [hashBytes_eq] at ok
  induction atoms generalizing values data with
  | nil => cases values <;> first | rfl | contradiction
  | cons atom rest ih =>
    cases values with
    | nil => cases atom <;> contradiction
    | cons x xs =>
      cases atom with
      | field =>
        rw [preimage] at ok
        obtain ⟨tail, parsed, rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨value, size⟩ := ConfidentialTokenMintNativeMemo.pack_le x.val 32
          (Nat.lt_trans x.isLt (by decide))
        rw [recover, List.take_left' size, List.drop_left' size, value, scalar_val, ih parsed]
      | bytes32 =>
        cases xs with
        | nil => contradiction
        | cons y ys =>
          rw [preimage] at ok
          split at ok <;> try contradiction
          rename_i bounds
          obtain ⟨tail, parsed, rfl⟩ := Option.map_eq_some_iff.mp ok
          obtain ⟨value, size⟩ := ConfidentialTokenMintNativeMemo.pack_le y.val 31 bounds.2
          have len : (littleEndian y.val 31 ++ [x.val]).length = 32 := by simp [size]
          rw [recover, List.drop_left' len, ih parsed, List.append_assoc,
            List.take_left' size, value, scalar_val, List.getElem?_append_right (by omega),
            size, Nat.sub_self]
          simp [scalar_val]

/-- For a fixed layout no two accepted operand sequences produce the same
hash input. This says nothing about collisions after hashing. -/
theorem hashBytes_injective {atoms : List HashAtom} {a b : List Scalar} {data : List Nat}
    (left : hashBytes atoms a = some data) (right : hashBytes atoms b = some data) :
    a = b := (recover_exact left).symm.trans (recover_exact right)

end OpenZeppelinPort.ConfidentialTokenMintRustDigest
