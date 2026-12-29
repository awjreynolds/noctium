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

@[twin_rule] theorem twin_binary (op : Binary) :
    Twin layout Anywhere (Two a a' b b') (binary op a b) (ReuseFree.binary op a' b') := by
  have links : ∀ pairs state, Two a a' b b' pairs state → (Rejected state ∨ True) ∧
      (True → family op.name = "load_constant" → [a, b] = [a', b']) ∧
      Each (Linked pairs) [a, b] [a', b'] ∧ ∀ more, pairs ⊆ more → ∀ out other,
        Linked more out other →
          Each (FieldLinked more) (op.row a b out).fields (op.row a' b' other).fields := by
    intro pairs state held
    refine ⟨.inr trivial, fun _ named => absurd named (by cases op <;> decide), by links,
      fun more subset out other fresh => ?_⟩
    cases op <;> (show Each _ (_ :: _) (_ :: _); links)
  have known : op.name ∈ ["add", "mul", "test_eq"] := by cases op <;> decide
  exact Twin.cached (name := op.name) (number := none) (first := [a, b]) (second := [a', b'])
    (clean := True) (fields := op.row a b) (others := op.row a' b')
    (by revert known; generalize op.name = name; revert name; simp only [compound, position]; decide)
    (by revert known; generalize op.name = name; revert name; simp only [width]; decide)
    (keeps_binary op a b) (fun _ out => (binary_row layout a b out op.name known).trans
      (op.row_write a b out).symm)
    (fun _ out => (binary_row layout a' b' out op.name known).trans (op.row_write a' b' out).symm)
    links (by cases op <;> plain_row) (by cases op <;> intros <;> rfl)

/-- A cached row whose operation name has no tag. -/
macro "plain_twin " stem:str : tactic => `(tactic|
  refine Twin.cached (clean := True) (by plain_key $stem)
    (width_single (stem := $stem) (by show family $stem = $stem; decide) (by decide))
    ?_ ?_ ?_ (by links_row (by decide)))

theorem twin_copy : Twin layout Anywhere (One a a') (unary .copy a)
    (ReuseFree.unary .copy a') := by
  change Twin layout Anywhere (One a a')
    (cachedRow ("copy", [a], none) fun out => .copy a out)
    (ReuseFree.cachedRow ("copy", [a'], none) fun out => .copy a' out)
  plain_twin "copy"
  · exact keeps_copy a
  · exact fun _ out => copy_row layout a out
  · exact fun _ out => copy_row layout a' out

@[twin_rule] theorem twin_unary (op : Unary) :
    Twin layout Anywhere (One a a') (unary op a) (ReuseFree.unary op a') := by
  cases op
  case copy => exact twin_copy
  case neg =>
    plain_twin "neg"
    · exact keeps_unary .neg a
    · exact fun _ out => unary_row layout a out "neg" (by decide)
    · exact fun _ out => unary_row layout a' out "neg" (by decide)
  case inv =>
    plain_twin "inv"
    · exact keeps_unary .inv a
    · exact fun _ out => unary_row layout a out "inv" (by decide)
    · exact fun _ out => unary_row layout a' out "inv" (by decide)
  case not =>
    plain_twin "not"
    · exact keeps_unary .not a
    · exact fun _ out => unary_row layout a out "not" (by decide)
    · exact fun _ out => unary_row layout a' out "not" (by decide)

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
  Twin.pushed fun _ _ _ => .row (.cons (.constant _ _) .nil)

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
      fun out => .toBytes a out)
    (ReuseFree.cachedRow ("foreign_to_bytes:" ++ kind.nativeName, [a'], none)
      fun out => .toBytes a' out) := by
  tagged_twin "foreign_to_bytes" kind.nativeName
  · exact keeps_foreignToBytesRow kind a
  · exact fun _ out => foreignToBytes_row layout a out _
  · exact fun _ out => foreignToBytes_row layout a' out _

@[twin_rule] theorem twin_foreignFromBytesRow (kind : Foreign.Kind) (length : Nat) :
    Twin layout Anywhere (One a a')
      (cachedRow ("foreign_from_bytes:" ++ kind.nativeName, [a], some length) fun out => .fromBytes a kind.nativeName out)
      (ReuseFree.cachedRow ("foreign_from_bytes:" ++ kind.nativeName, [a'], some length)
        fun out => .fromBytes a' kind.nativeName out) := by
  tagged_twin "foreign_from_bytes" kind.nativeName
  · exact keeps_foreignFromBytesRow kind length a
  all_goals exact fun _ out => foreignFromBytes_row layout _ out _ _

@[twin_rule] theorem twin_fromBytesRow (type : String) : Twin layout Anywhere (One a a')
    (cachedRow ("from_bytes:" ++ type, [a], none) fun out => .fromBytes a type out)
    (ReuseFree.cachedRow ("from_bytes:" ++ type, [a'], none) fun out => .fromBytes a' type out) := by
  tagged_twin "from_bytes" type
  · exact keeps_fromBytesRow type a
  all_goals exact fun _ out => fromBytes_row layout _ out _

@[twin_rule] theorem twin_sliceRow (from_ count : Nat) : Twin layout Anywhere (One a a')
    (cachedRow ("slice:" ++ toString from_, [a], some count) fun out => .slice a from_ count out)
    (ReuseFree.cachedRow ("slice:" ++ toString from_, [a'], some count) fun out => .slice a' from_ count out) := by
  tagged_twin "slice" (toString from_)
  · exact keeps_sliceRow a from_ count
  all_goals exact fun _ out => slice_row layout _ out from_ count

@[twin_rule] theorem twin_foreignPointRow (curve : Foreign.Curve) :
    Twin layout Anywhere (Two a a' b b')
      (cachedRow ("from_coordinates:" ++ curve.name, [a, b], none) fun out => .fromCoordinates (a, b) out)
      (ReuseFree.cachedRow ("from_coordinates:" ++ curve.name, [a', b'], none) fun out => .fromCoordinates (a', b') out) := by
  tagged_twin "from_coordinates" curve.name
  · exact keeps_foreignPointRow curve a b
  all_goals exact fun _ out => foreignPoint_row layout _ _ out _

@[twin_rule] theorem twin_foreignMulRow (curve : Foreign.Curve) :
    Twin layout Anywhere (Two a a' b b')
      (cachedRow ("ec_mul:" ++ curve.name, [a, b], none) fun out => .pointMul a b out)
      (ReuseFree.cachedRow ("ec_mul:" ++ curve.name, [a', b'], none) fun out => .pointMul a' b' out) := by
  tagged_twin "ec_mul" curve.name
  · exact foreignMul_shape curve a b ▸ keeps_foreignBinary (.ecMul curve) a b
  all_goals exact fun _ out => foreignMul_row layout _ _ out _

@[twin_rule] theorem twin_foreignGeneratorRow (curve : Foreign.Curve) :
    Twin layout Anywhere (One a a')
      (cachedRow ("ec_mul_generator:" ++ curve.name, [a], none) fun out => .mulGenerator a out)
      (ReuseFree.cachedRow ("ec_mul_generator:" ++ curve.name, [a'], none) fun out => .mulGenerator a' out) := by
  tagged_twin "ec_mul_generator" curve.name
  · exact foreignGenerator_shape curve a ▸ keeps_foreignUnary (.mulGenerator curve) a
  all_goals exact fun _ out => foreignGenerator_row layout _ out _

@[twin_rule] theorem twin_reverseRow : Twin layout Anywhere (One a a')
    (cachedRow ("reverse", [a], none) fun out => .reverse a out)
    (ReuseFree.cachedRow ("reverse", [a'], none) fun out => .reverse a' out) := by
  plain_twin "reverse"
  · exact keeps_reverseRow a
  all_goals exact fun _ out => reverse_row layout _ out

@[twin_rule] theorem twin_nthRow (index : Nat) : Twin layout Anywhere (One a a')
    (cachedRow ("nth", [a], some index) fun out => .nth a index out)
    (ReuseFree.cachedRow ("nth", [a'], some index) fun out => .nth a' index out) := by
  plain_twin "nth"
  · exact keeps_nthRow a index
  all_goals exact fun _ out => nth_row layout _ out index

@[twin_rule] theorem twin_concatRow : Twin layout Anywhere (Two a a' b b')
    (cachedRow ("concat", [a, b], none) fun out => .concat [a, b] out)
    (ReuseFree.cachedRow ("concat", [a', b'], none) fun out => .concat [a', b'] out) := by
  plain_twin "concat"
  · exact keeps_concatRow a b
  all_goals exact fun _ out => concat_row layout _ _ out

@[twin_rule] theorem twin_jubjubGeneratorRow : Twin layout Anywhere (One a a')
    (cachedRow ("ec_mul_generator", [a], none) fun out => .mulGenerator a out)
    (ReuseFree.cachedRow ("ec_mul_generator", [a'], none) fun out => .mulGenerator a' out) := by
  plain_twin "ec_mul_generator"
  · exact keeps_jubjubGeneratorRow a
  all_goals exact fun _ out => jubjubGenerator_row layout _ out

@[twin_rule] theorem twin_jubjubMulRow : Twin layout Anywhere (Two a a' b b')
    (cachedRow ("ec_mul", [a, b], none) fun out => .pointMul a b out)
    (ReuseFree.cachedRow ("ec_mul", [a', b'], none) fun out => .pointMul a' b' out) := by
  plain_twin "ec_mul"
  · exact keeps_jubjubMulRow a b
  all_goals exact fun _ out => jubjubMul_row layout _ _ out

@[twin_rule] theorem twin_curveRow (first second : List String) :
    Twin layout Anywhere (Many first second)
      (cachedRow ("hash_to_curve", first, none) (.hashToCurve first))
      (ReuseFree.cachedRow ("hash_to_curve", second, none) (.hashToCurve second)) := by
  plain_twin "hash_to_curve"
  · exact keeps_curveRow first
  all_goals exact fun _ out => hashToCurve_row layout out _

@[twin_rule] theorem twin_hashRow (first second : List String) :
    Twin layout Anywhere (Many first second)
      (cachedRow ("transient_hash", first, none) (.transientHash first))
      (ReuseFree.cachedRow ("transient_hash", second, none) (.transientHash second)) := by
  plain_twin "transient_hash"
  · exact keeps_hashRow first
  all_goals exact fun _ out => transientHash_row layout out _

end Noctium.Verification.ReuseTwin
