import Noctium.Verification.ReuseRules

/-! Each lowering helper and its copy without reuse end in matched states. -/
namespace Noctium.Verification.ReuseTwin

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseBounds ReuseHelpers

open Noctium.Backend.Zkir.Internal (rejectLowering encodeFreshOutputs encodeCachedOutputs
  lowerJubjubScalarFromNative lowerJubjubScalarToNative lowerPointCoordinates
  lowerPointFromCoordinatesFresh lowerPointFromCoordinatesFinish lowerPointFromCoordinates
  lowerForeignConstant encodeForeign assertEqual assertForeignNonzero lowerForeignUnary
  lowerForeignBinary lowerTypedBoolConstant selectOperands lowerNativeToBool lowerBoolGate
  scalePackedBytes packBytesRecAux packBytesRec packBytes encodeBytes32Fresh
  lowerPersistentHashFresh encodeBytes32 lowerPersistentHash encodeByte lowerToBytes32Bytes
  lowerToBytes32 bytes32Chunks lowerBytesFromChunks byteChunks lowerFixedBytesFromChunks
  encodeFixedBytes lowerAlignedDigestFresh lowerAlignedDigest lowerFixedByteHash
  lowerForeignToBytes lowerForeignFromBytes lowerFixedReverse lowerFixedSlice lowerFixedConcat
  lowerByteAtFromBytes lowerFixedByteAt lowerRawFixedByteAt lowerReversedBytes32ByteAt
  nativeTypeName lowerFromBytes32 lowerFromBytes alignedBytes32Fields alignedBytes32Value)

variable {layout : String → Json} {context : Pairs → LowerState → Prop} {a b c a' b' c' : String}

/-- The one text is paired with its copy. -/
abbrev One (first second : String) (pairs : Pairs) (_ : LowerState) : Prop :=
  Linked pairs first second

abbrev Two (a a' b b' : String) (pairs : Pairs) (_ : LowerState) : Prop :=
  Linked pairs a a' ∧ Linked pairs b b'

abbrev Many (first second : List String) (pairs : Pairs) (_ : LowerState) : Prop :=
  Each (Linked pairs) first second

/-- Nothing is known. -/
abbrev Nothing (_ : Pairs) (_ : LowerState) : Prop := True

private theorem twin_two (op : String) (known : op ∈ ["add", "mul", "test_eq"])
    (keeps : Keeps True layout [a, b] (cachedRow (op, [a, b], none) fun out =>
      instruction op [("a", toJson a), ("b", toJson b), ("output", toJson out)])) :
    Twin layout Anywhere (Two a a' b b')
      (cachedRow (op, [a, b], none) fun out =>
        instruction op [("a", toJson a), ("b", toJson b), ("output", toJson out)])
      (ReuseFree.cachedRow (op, [a', b'], none) fun out =>
        instruction op [("a", toJson a'), ("b", toJson b'), ("output", toJson out)]) := by
  refine Twin.cached (name := op) (op := op) (number := none) (first := [a, b])
    (second := [a', b']) (clean := True)
    ?_ ?_ keeps (fun _ out => binary_row layout a b out op known)
    (fun _ out => binary_row layout a' b' out op known) ?_ ?_
  · clear keeps; revert known op; simp only [compound, position]; decide
  · clear keeps; revert known op; simp only [width]; decide
  · intro pairs state held
    refine ⟨.inr trivial, fun _ named => absurd named ?_, by links,
      fun more subset out other fresh => by links⟩
    clear keeps; revert known op; decide
  · intro out
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl <;> plain_row

@[twin_rule] theorem twin_binary (op : Binary) :
    Twin layout Anywhere (Two a a' b b') (binary op a b) (ReuseFree.binary op a' b') := by
  cases op
  · exact twin_two "add" (by decide) (keeps_binary .add a b)
  · exact twin_two "mul" (by decide) (keeps_binary .mul a b)
  · exact twin_two "test_eq" (by decide) (keeps_binary .testEq a b)

private theorem twin_one (op : String) (known : op ∈ ["neg", "inv", "not"])
    (keeps : Keeps True layout [a] (cachedRow (op, [a], none) fun out =>
      instruction op [("a", toJson a), ("output", toJson out)])) :
    Twin layout Anywhere (One a a')
      (cachedRow (op, [a], none) fun out =>
        instruction op [("a", toJson a), ("output", toJson out)])
      (ReuseFree.cachedRow (op, [a'], none) fun out =>
        instruction op [("a", toJson a'), ("output", toJson out)]) := by
  refine Twin.cached (name := op) (op := op) (number := none) (first := [a]) (second := [a'])
    (clean := True) ?_ ?_ keeps (fun _ out => unary_row layout a out op known)
    (fun _ out => unary_row layout a' out op known) ?_ ?_
  · clear keeps; revert known op; simp only [compound, position]; decide
  · clear keeps; revert known op; simp only [width]; decide
  · intro pairs state held
    refine ⟨.inr trivial, fun _ named => absurd named ?_, by links,
      fun more subset out other fresh => by links⟩
    clear keeps; revert known op; decide
  · intro out
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl <;> plain_row

/-- A cached row whose operation name has no tag. -/
macro "plain_twin " stem:str : tactic => `(tactic|
  refine Twin.cached (clean := True) (by plain_key $stem)
    (width_single (stem := $stem) (by show family $stem = $stem; decide) (by decide))
    ?_ ?_ ?_ (by links_row (by decide)))

theorem twin_copy : Twin layout Anywhere (One a a') (unary .copy a)
    (ReuseFree.unary .copy a') := by
  change Twin layout Anywhere (One a a')
    (cachedRow ("copy", [a], none) fun out =>
      instruction "copy" [("val", toJson a), ("output", toJson out)])
    (ReuseFree.cachedRow ("copy", [a'], none) fun out =>
      instruction "copy" [("val", toJson a'), ("output", toJson out)])
  plain_twin "copy"
  · exact keeps_copy a
  · exact fun _ out => copy_row layout a out
  · exact fun _ out => copy_row layout a' out

@[twin_rule] theorem twin_unary (op : Unary) :
    Twin layout Anywhere (One a a') (unary op a) (ReuseFree.unary op a') := by
  cases op
  · exact twin_one "neg" (by decide) (keeps_unary .neg a)
  · exact twin_one "inv" (by decide) (keeps_unary .inv a)
  · exact twin_one "not" (by decide) (keeps_unary .not a)
  · exact twin_copy

@[twin_rule] theorem twin_jubjubFromNative : Twin layout Anywhere (One a a')
    (lowerJubjubScalarFromNative a) (ReuseFree.lowerJubjubScalarFromNative a') := by
  rw [jubjubFromNative_shape, ReuseFree.jubjubFromNative_shape]
  plain_twin "jubjub_scalar_from_native"
  · exact keeps_jubjubFromNative a
  · exact fun _ out => jubjubFromNative_row layout a out
  · exact fun _ out => jubjubFromNative_row layout a' out

@[twin_rule] theorem twin_jubjubToNative : Twin layout Anywhere (One a a')
    (lowerJubjubScalarToNative a) (ReuseFree.lowerJubjubScalarToNative a') := by
  rw [jubjubToNative_shape, ReuseFree.jubjubToNative_shape]
  plain_twin "encode_jubjub_scalar"
  · exact keeps_jubjubToNative a
  · exact fun _ out => jubjubToNative_row layout a out
  · exact fun _ out => jubjubToNative_row layout a' out

@[twin_rule] theorem twin_encodeByte : Twin layout Anywhere (One a a')
    (encodeByte a) (ReuseFree.encodeByte a') := by
  rw [encodeByte_shape, ReuseFree.encodeByte_shape]
  plain_twin "encode_byte"
  · exact keeps_encodeByte a
  · exact fun _ out => encodeByte_row layout a out
  · exact fun _ out => encodeByte_row layout a' out

@[twin_rule] theorem twin_toBytes : Twin layout Anywhere (One a a')
    (lowerToBytes32Bytes a) (ReuseFree.lowerToBytes32Bytes a') := by
  rw [toBytes_shape, ReuseFree.toBytes_shape]
  plain_twin "to_bytes"
  · exact toBytes_shape a ▸ keeps_toBytes a
  · exact fun _ out => toBytes_row layout a out
  · exact fun _ out => toBytes_row layout a' out

@[twin_rule] theorem twin_bytesFromChunks : Twin layout Anywhere (Two a a' b b')
    (lowerBytesFromChunks a b) (ReuseFree.lowerBytesFromChunks a' b') := by
  rw [bytesFromChunks_shape, ReuseFree.bytesFromChunks_shape]
  plain_twin "bytes_from_natives"
  · exact keeps_bytesFromChunks a b
  · exact fun _ out => bytesFromNatives_row layout out [a, b] 32
  · exact fun _ out => bytesFromNatives_row layout out [a', b'] 32

@[twin_rule] theorem twin_reject (message : String) :
    Twin layout Anywhere Nothing (rejectLowering message) (rejectLowering message) :=
  Twin.pushed fun _ _ _ => .cons (.constant _ _) .nil

@[twin_rule] theorem twin_fixedBytes (length : Nat) (first second : List String) :
    Twin layout Anywhere (Many first second) (lowerFixedBytesFromChunks length first)
      (ReuseFree.lowerFixedBytesFromChunks length second) := by
  by_cases empty : length = 0
  · subst empty
    unfold lowerFixedBytesFromChunks ReuseFree.lowerFixedBytesFromChunks
    simp only [beq_self_eq_true, ite_true]
    twin
  · rw [fixedBytes_shape _ _ empty, ReuseFree.fixedBytes_shape _ _ empty]
    plain_twin "bytes_from_natives"
    · exact fixedBytes_shape _ _ empty ▸ keeps_fixedBytes length first
    · exact fun _ out => bytesFromNatives_row layout out first length
    · exact fun _ out => bytesFromNatives_row layout out second length

/-- A row of a name with a tag. -/
macro "tagged_twin " stem:str rest:term : tactic => `(tactic|
  refine Twin.cached (clean := True)
    (single_key (stem := $stem) (tagged $rest $stem (by decide)).1 (by decide))
    (width_single (stem := $stem) (tagged $rest $stem (by decide)).1 (by decide))
    ?_ ?_ ?_ (by
      links_row (fun same => absurd ((tagged $rest $stem (by decide)).1.symm.trans same)
        (by decide))))

@[twin_rule] theorem twin_boolConstant (value : _root_.Bool) : Twin layout Anywhere Nothing
    (lowerTypedBoolConstant value) (ReuseFree.lowerTypedBoolConstant value) := by
  rw [boolConstant_shape, ReuseFree.boolConstant_shape]
  refine Twin.cached (clean := True) (boolConstant_single _)
    (width_single (stem := "load_constant") (by show family "load_constant:Bool" = _; decide)
      (by decide)) ?_ ?_ ?_ (by links_row nofun)
  · exact keeps_boolConstant value
  all_goals exact fun _ out => constant_row layout out _ "Bool"

@[twin_rule] theorem twin_foreignConstant (kind : Foreign.Kind)
    (encoding : Except String (List Nat)) : Twin layout Anywhere Nothing
      (lowerForeignConstant kind encoding) (ReuseFree.lowerForeignConstant kind encoding) := by
  have known : ∀ values, Twin layout Anywhere Nothing (lowerForeignConstant kind (.ok values))
      (ReuseFree.lowerForeignConstant kind (.ok values)) := by
    intro values
    rw [foreignConstant_shape, ReuseFree.foreignConstant_shape]
    tagged_twin "load_constant" kind.nativeName
    · exact keeps_foreignConstant kind (.ok values)
    all_goals exact fun _ out => constant_row layout out _ _
  cases encoding with
  | ok values => exact known values
  | error message =>
    exact Twin.bind (twin_reject message) fun _ _ => (known []).weaken (by links)

@[twin_rule] theorem twin_foreignToBytesRow (kind : Foreign.Kind) : Twin layout Anywhere (One a a')
    (cachedRow ("foreign_to_bytes:" ++ kind.nativeName, [a], none)
      fun out => instruction "to_bytes" [("input", toJson a), ("output", toJson out)])
    (ReuseFree.cachedRow ("foreign_to_bytes:" ++ kind.nativeName, [a'], none)
      fun out => instruction "to_bytes" [("input", toJson a'), ("output", toJson out)]) := by
  tagged_twin "foreign_to_bytes" kind.nativeName
  · exact keeps_foreignToBytesRow kind a
  · exact fun _ out => foreignToBytes_row layout a out _
  · exact fun _ out => foreignToBytes_row layout a' out _

@[twin_rule] theorem twin_foreignFromBytesRow (kind : Foreign.Kind) (length : Nat) :
    Twin layout Anywhere (One a a')
      (cachedRow ("foreign_from_bytes:" ++ kind.nativeName, [a], some length) fun out =>
        instruction "from_bytes" [("bytes", toJson a), ("type", toJson kind.nativeName),
          ("output", toJson out)])
      (ReuseFree.cachedRow ("foreign_from_bytes:" ++ kind.nativeName, [a'], some length)
        fun out => instruction "from_bytes" [("bytes", toJson a'),
          ("type", toJson kind.nativeName), ("output", toJson out)]) := by
  tagged_twin "foreign_from_bytes" kind.nativeName
  · exact keeps_foreignFromBytesRow kind length a
  all_goals exact fun _ out => foreignFromBytes_row layout _ out _ _

@[twin_rule] theorem twin_fromBytesRow (type : String) : Twin layout Anywhere (One a a')
    (cachedRow ("from_bytes:" ++ type, [a], none) fun out => instruction "from_bytes"
      [("bytes", toJson a), ("type", toJson type), ("output", toJson out)])
    (ReuseFree.cachedRow ("from_bytes:" ++ type, [a'], none) fun out => instruction "from_bytes"
      [("bytes", toJson a'), ("type", toJson type), ("output", toJson out)]) := by
  tagged_twin "from_bytes" type
  · exact keeps_fromBytesRow type a
  all_goals exact fun _ out => fromBytes_row layout _ out _

@[twin_rule] theorem twin_sliceRow (from_ count : Nat) : Twin layout Anywhere (One a a')
    (cachedRow ("slice:" ++ toString from_, [a], some count) fun out => instruction "slice"
      [("bytes", toJson a), ("start", toJson from_), ("len", toJson count),
        ("output", toJson out)])
    (ReuseFree.cachedRow ("slice:" ++ toString from_, [a'], some count) fun out =>
      instruction "slice" [("bytes", toJson a'), ("start", toJson from_), ("len", toJson count),
        ("output", toJson out)]) := by
  tagged_twin "slice" (toString from_)
  · exact keeps_sliceRow a from_ count
  all_goals exact fun _ out => slice_row layout _ out from_ count

@[twin_rule] theorem twin_foreignPointRow (curve : Foreign.Curve) :
    Twin layout Anywhere (Two a a' b b')
      (cachedRow ("from_coordinates:" ++ curve.name, [a, b], none) fun out =>
        instruction "from_coordinates" [("inputs", toJson [a, b]), ("output", toJson out)])
      (ReuseFree.cachedRow ("from_coordinates:" ++ curve.name, [a', b'], none) fun out =>
        instruction "from_coordinates" [("inputs", toJson [a', b']), ("output", toJson out)]) := by
  tagged_twin "from_coordinates" curve.name
  · exact keeps_foreignPointRow curve a b
  all_goals exact fun _ out => foreignPoint_row layout _ _ out _

@[twin_rule] theorem twin_foreignMulRow (curve : Foreign.Curve) :
    Twin layout Anywhere (Two a a' b b')
      (cachedRow ("ec_mul:" ++ curve.name, [a, b], none) fun out =>
        instruction "ec_mul" [("a", toJson a), ("scalar", toJson b), ("output", toJson out)])
      (ReuseFree.cachedRow ("ec_mul:" ++ curve.name, [a', b'], none) fun out =>
        instruction "ec_mul"
          [("a", toJson a'), ("scalar", toJson b'), ("output", toJson out)]) := by
  tagged_twin "ec_mul" curve.name
  · exact foreignMul_shape curve a b ▸ keeps_foreignBinary (.ecMul curve) a b
  all_goals exact fun _ out => foreignMul_row layout _ _ out _

@[twin_rule] theorem twin_foreignGeneratorRow (curve : Foreign.Curve) :
    Twin layout Anywhere (One a a')
      (cachedRow ("ec_mul_generator:" ++ curve.name, [a], none) fun out =>
        instruction "ec_mul_generator" [("scalar", toJson a), ("output", toJson out)])
      (ReuseFree.cachedRow ("ec_mul_generator:" ++ curve.name, [a'], none) fun out =>
        instruction "ec_mul_generator" [("scalar", toJson a'), ("output", toJson out)]) := by
  tagged_twin "ec_mul_generator" curve.name
  · exact foreignGenerator_shape curve a ▸ keeps_foreignUnary (.mulGenerator curve) a
  all_goals exact fun _ out => foreignGenerator_row layout _ out _

@[twin_rule] theorem twin_reverseRow : Twin layout Anywhere (One a a')
    (cachedRow ("reverse", [a], none) fun out => instruction "reverse" [("bytes", toJson a),
      ("output", toJson out)])
    (ReuseFree.cachedRow ("reverse", [a'], none) fun out => instruction "reverse"
      [("bytes", toJson a'), ("output", toJson out)]) := by
  plain_twin "reverse"
  · exact keeps_reverseRow a
  all_goals exact fun _ out => reverse_row layout _ out

@[twin_rule] theorem twin_nthRow (index : Nat) : Twin layout Anywhere (One a a')
    (cachedRow ("nth", [a], some index) fun out => instruction "nth" [("bytes", toJson a),
      ("index", toJson index), ("output", toJson out)])
    (ReuseFree.cachedRow ("nth", [a'], some index) fun out => instruction "nth"
      [("bytes", toJson a'), ("index", toJson index), ("output", toJson out)]) := by
  plain_twin "nth"
  · exact keeps_nthRow a index
  all_goals exact fun _ out => nth_row layout _ out index

@[twin_rule] theorem twin_concatRow : Twin layout Anywhere (Two a a' b b')
    (cachedRow ("concat", [a, b], none) fun out => instruction "concat"
      [("inputs", toJson [a, b]), ("output", toJson out)])
    (ReuseFree.cachedRow ("concat", [a', b'], none) fun out => instruction "concat"
      [("inputs", toJson [a', b']), ("output", toJson out)]) := by
  plain_twin "concat"
  · exact keeps_concatRow a b
  all_goals exact fun _ out => concat_row layout _ _ out

@[twin_rule] theorem twin_jubjubGeneratorRow : Twin layout Anywhere (One a a')
    (cachedRow ("ec_mul_generator", [a], none) fun out => instruction "ec_mul_generator"
      [("scalar", toJson a), ("output", toJson out)])
    (ReuseFree.cachedRow ("ec_mul_generator", [a'], none) fun out => instruction "ec_mul_generator"
      [("scalar", toJson a'), ("output", toJson out)]) := by
  plain_twin "ec_mul_generator"
  · exact keeps_jubjubGeneratorRow a
  all_goals exact fun _ out => jubjubGenerator_row layout _ out

@[twin_rule] theorem twin_jubjubMulRow : Twin layout Anywhere (Two a a' b b')
    (cachedRow ("ec_mul", [a, b], none) fun out => instruction "ec_mul"
      [("a", toJson a), ("scalar", toJson b), ("output", toJson out)])
    (ReuseFree.cachedRow ("ec_mul", [a', b'], none) fun out => instruction "ec_mul"
      [("a", toJson a'), ("scalar", toJson b'), ("output", toJson out)]) := by
  plain_twin "ec_mul"
  · exact keeps_jubjubMulRow a b
  all_goals exact fun _ out => jubjubMul_row layout _ _ out

@[twin_rule] theorem twin_hashRow (op : String) (known : op ∈ ["hash_to_curve", "transient_hash"])
    (first second : List String) : Twin layout Anywhere (Many first second)
      (cachedRow (op, first, none) fun out => instruction op
        [("inputs", toJson first), ("output", toJson out)])
      (ReuseFree.cachedRow (op, second, none) fun out => instruction op
        [("inputs", toJson second), ("output", toJson out)]) := by
  have keeps := keeps_hashRow (clean := True) (layout := layout) op known first
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl
  · plain_twin "hash_to_curve"
    · exact keeps
    all_goals exact fun _ out => hashToCurve_row layout out _
  · plain_twin "transient_hash"
    · exact keeps
    all_goals exact fun _ out => transientHash_row layout out _

end Noctium.Verification.ReuseTwin
