import Noctium.Verification.ReuseCache

/-! A cache key determines the whole row up to its output names. `keyRow` reads
the row back from the key alone. Two expressions that shared a key while
needing different rows would make one of the lemmas below false. -/
namespace Noctium.Verification.ReuseKeys

open Lean Noctium.Backend Zkir ReuseSemantics ReuseCache

open Noctium.Zkir (Atom Digest Gate Lane WrittenRow)
open Noctium.Backend.Zkir.Internal (fabHashAlignmentAtoms)

/-- The part of a key's operation name before the first colon. -/
def family (name : String) : String := String.ofList (name.toList.takeWhile (· != ':'))

/-- The part after the first colon: a curve, type, width, start or fingerprint. -/
def detail (name : String) : String := String.ofList ((name.toList.dropWhile (· != ':')).drop 1)

theorem family_detail (stem rest : String) (plain : ':' ∉ stem.toList) :
    family (stem ++ ":" ++ rest) = stem ∧ detail (stem ++ ":" ++ rest) = rest := by
  have keep : ∀ chars : List Char, ':' ∉ chars →
      (chars ++ ':' :: rest.toList).takeWhile (· != ':') = chars ∧
      (chars ++ ':' :: rest.toList).dropWhile (· != ':') = ':' :: rest.toList := by
    intro chars free
    induction chars with
    | nil => simp
    | cons first others ih =>
      have different : first ≠ ':' := fun equal => free (by simp [equal])
      have tail := ih fun member => free (List.mem_cons_of_mem _ member)
      simp [different, tail.1, tail.2]
  have shape : (stem ++ ":" ++ rest).toList = stem.toList ++ ':' :: rest.toList := by
    simp [String.toList_append]
  simp [family, detail, shape, (keep stem.toList plain).1, (keep stem.toList plain).2]

/-- Split every tagged operation name the lowerer builds. -/
theorem tagged (rest : String) :
    ∀ stem ∈ ["encode_foreign", "from_coordinates", "load_constant", "ec_mul_generator", "ec_mul",
      "encode_bytes", "persistent_hash", "sha512_fab", "keccak256_fab", "foreign_to_bytes",
      "slice", "from_bytes", "foreign_from_bytes", "bytes32-vector", "native-field-vector",
      "fab", "fab-commit", "typed_bool"],
      family (stem ++ ":" ++ rest) = stem ∧ detail (stem ++ ":" ++ rest) = rest := by
  intro stem member
  refine family_detail stem rest ?_
  revert member stem
  decide

abbrev printed (alignment : List Atom) : Json := toJson (alignment.map Atom.print)

/-- Alignment of a hash over one byte string of a fixed length. -/
def bytesAlignment (length : Nat) : List Atom :=
  if length == 0 then [] else [.bytes length]

/-- Alignment of the canonical encoding of one Secp256k1 point. -/
def pointAlignment : List Atom :=
  fabHashAlignmentAtoms (.curve (.foreign (.point .secp256k1)))

/-- `layout` maps a composite type fingerprint to its alignment. -/
def persistentAlignment (layout : String → Json) (kind : String) : Json :=
  match family kind with
  | "bytes32" => printed [.bytes 32]
  | "bytes32-vector" => printed (List.replicate ((detail kind).toNat?.getD 0) (.bytes 32))
  | "native-field" => printed [.field]
  | "native-field-vector" => printed (List.replicate ((detail kind).toNat?.getD 0) .field)
  | _ => layout kind

/-- Alignment of a digest whose key carries a byte length. A Secp256k1 point
encodes to five fields, while a 96-byte string packs into four chunks. -/
def digestAlignment (operation : String) (operands : List String) (length : Nat) : Json :=
  if operation == "keccak256" && length == 96 && operands.length == 5 then printed pointAlignment
  else printed (bytesAlignment length)

/-- A row without its output names. -/
structure Body where
  op : String
  fixed : List (String × Json)
  plural : _root_.Bool

/-- Fill in the output names. -/
def Body.row (body : Body) (outs : List String) : Json :=
  instruction body.op (body.fixed ++
    [if body.plural then ("outputs", toJson outs) else ("output", toJson (outs.headD ""))])

/-- Read the emitted row back from its key, leaving the output names open. -/
def keyBody (layout : String → Json) (key : Zkir.ExpressionKey) : Option Body :=
  let (name, texts, number) := key
  let a := texts.headD ""
  let b := (texts.drop 1).headD ""
  let c := (texts.drop 2).headD ""
  let one (op : String) (fixed : List (String × Json)) := some ⟨op, fixed, false⟩
  let group (op : String) (fixed : List (String × Json)) := some ⟨op, fixed, true⟩
  match family name with
  | "add" | "mul" | "test_eq" => one name [("a", toJson a), ("b", toJson b)]
  | "neg" | "inv" | "not" => one name [("a", toJson a)]
  | "copy" => one "copy" [("val", toJson a)]
  | "cond_select" => one "cond_select"
      [("bit", toJson a), ("a", toJson b), ("b", toJson c)]
  | "jubjub_scalar_from_native" => one "jubjub_scalar_from_native"
      [("native", toJson a)]
  | "encode_jubjub_scalar" | "encode_byte" | "encode_foreign" => group "encode"
      [("input", toJson a)]
  | "from_coordinates_jubjub" | "from_coordinates" => one "from_coordinates"
      [("inputs", toJson texts)]
  | "load_constant" => one "load_constant"
      [("type", toJson (detail name)), ("encoding", toJson texts)]
  | "ec_mul_generator" => one "ec_mul_generator" [("scalar", toJson a)]
  | "ec_mul" => one "ec_mul" [("a", toJson a), ("scalar", toJson b)]
  | "encode_bytes32" | "encode_bytes" => group "bytes_into_natives"
      [("bytes", toJson a)]
  | "persistent_hash" => one "persistent_hash"
      [("alignment", match number with
          | some length => digestAlignment "persistent_hash" texts length
          | none => persistentAlignment layout (detail name)),
        ("inputs", toJson texts)]
  | "sha512" => one "sha512"
      [("alignment", digestAlignment "sha512" texts (number.getD 0)), ("inputs", toJson texts)]
  | "keccak256" => one "keccak256"
      [("alignment", digestAlignment "keccak256" texts (number.getD 0)), ("inputs", toJson texts)]
  | "sha512_fab" => one "sha512"
      [("alignment", layout ("fab:" ++ detail name)), ("inputs", toJson texts)]
  | "keccak256_fab" => one "keccak256"
      [("alignment", layout ("fab:" ++ detail name)), ("inputs", toJson texts)]
  | "to_bytes" | "foreign_to_bytes" => one "to_bytes" [("input", toJson a)]
  | "bytes_from_natives" => one "bytes_from_natives"
      [("inputs", toJson texts), ("len", toJson (number.getD 0))]
  | "nth" => one "nth" [("bytes", toJson a), ("index", toJson (number.getD 0))]
  | "reverse" => one "reverse" [("bytes", toJson a)]
  | "slice" => one "slice"
      [("bytes", toJson a), ("start", toJson ((detail name).toNat?.getD 0)),
        ("len", toJson (number.getD 0))]
  | "concat" => one "concat" [("inputs", toJson texts)]
  | "from_bytes" | "foreign_from_bytes" => one "from_bytes"
      [("bytes", toJson a), ("type", toJson (detail name))]
  | "hash_to_curve" => one "hash_to_curve" [("inputs", toJson texts)]
  | "transient_hash" => one "transient_hash" [("inputs", toJson texts)]
  | _ => none

/-- The whole row once its outputs are named. No key means no row. -/
def keyRow (layout : String → Json) (key : Zkir.ExpressionKey) (outs : List String) : Json :=
  match keyBody layout key with
  | some body => body.row outs
  | none => Json.null

/-- Rewrite one tagged name to its stem and rest, then select the row. -/
macro "read_key " stem:str rest:term : tactic => `(tactic| (
  have parts := tagged $rest $stem (by decide)
  have spelled : ($stem ++ ":" : String) = $(Lean.Syntax.mkStrLit (stem.getString ++ ":")) :=
      by decide
  rw [spelled] at parts
  simp only [keyRow, keyBody, parts.1, parts.2]))

/-- Select the row of an operation name without a tag. -/
macro "read_plain_key " stem:str : tactic => `(tactic| (
  have plain : family $stem = $stem := by decide
  simp only [keyRow, keyBody, plain]))

theorem toNat_toString (number : Nat) : (toString number).toNat? = some number :=
  Nat.toNat?_repr number

private theorem width_reads (width : Nat) :
    (("bytes:" ++ toString width).drop 6).toNat? = some width := by
  have same : (("bytes:" ++ toString width).drop 6).copy = (toString width).toSlice.copy := by
    rw [← String.toList_inj]
    simp [String.toList_copy_drop, String.toList_append]
  rw [String.Slice.toNat?_congr same, String.toNat?_toSlice]
  exact toNat_toString width

private def atom? (part : String) : Option Atom :=
  if part == "field" then some .field else (part.drop 6).toNat?.map .bytes

private theorem field_reads : (atom? "field").isSome := rfl

private theorem part_reads (width : Nat) : (atom? s!"bytes:{width}").isSome := by
  have reads : ((s!"bytes:{width}").drop 6).toNat? = some width := width_reads width
  unfold atom?
  rw [reads]
  split <;> rfl

private theorem byte_reads : (atom? "bytes:1").isSome := by
  have same : "bytes:1" = s!"bytes:{1}" := by decide
  exact same ▸ part_reads 1

private theorem filterMap_complete {items : List α} {step : α → Option β}
    (all : ∀ item ∈ items, (step item).isSome) :
    (items.filterMap step).length = items.length := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp (all item List.mem_cons_self)
    rw [List.filterMap_cons, found, List.length_cons, List.length_cons,
      ih fun other member => all other (List.mem_cons_of_mem _ member)]

theorem alignment_complete {type : Types.Layout} {parts : List String}
    (listed : fabHashLayoutAtoms type = .ok parts) :
    (fabHashAlignmentAtoms type).length = parts.length := by
  have reads : ∀ part ∈ parts, (atom? part).isSome := by
    unfold fabHashLayoutAtoms at listed
    split at listed
    case h_8 kind =>
      cases listed
      intro part member
      obtain ⟨width, _, rfl⟩ := List.mem_map.mp member
      cases width with
      | none => exact field_reads
      | some width => exact part_reads width
    all_goals
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at listed
      repeat' split at listed
      all_goals first
        | contradiction
        | (cases listed
           intro part member
           rcases List.mem_cons.mp member with rfl | member
           · first
               | with_reducible exact field_reads
               | with_reducible exact byte_reads
               | with_reducible exact part_reads _
           · first
               | with_reducible exact absurd member List.not_mem_nil
               | (rw [List.mem_singleton.mp member]
                  exact field_reads))
  unfold fabHashAlignmentAtoms
  rw [listed]
  exact filterMap_complete reads

/-- Families whose key names one position of a multi-output row. -/
def position (key : Zkir.ExpressionKey) : Nat :=
  if family key.1 ∈ ["encode_foreign", "encode_bytes32", "encode_bytes"]
  then key.2.2.getD 0 else 0

/-- Three families cover a short group of rows instead of one. -/
def compound (key : Zkir.ExpressionKey) : _root_.Bool :=
  family key.1 == "native_to_bool" || family key.1 == "typed_bool" ||
    family key.1 == "from_coordinates_jubjub"

section Rows

variable (layout : String → Json) (a b c out : String) (operands outs : List String)

theorem binary_row (operation : String) (known : operation ∈ ["add", "mul", "test_eq"]) :
    keyRow layout (operation, [a, b], none) [out] = instruction operation
      [("a", toJson a), ("b", toJson b), ("output", toJson out)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl
  · read_plain_key "add"; rfl
  · read_plain_key "mul"; rfl
  · read_plain_key "test_eq"; rfl

theorem unary_row (operation : String) (known : operation ∈ ["neg", "inv", "not"]) :
    keyRow layout (operation, [a], none) [out] = instruction operation
      [("a", toJson a), ("output", toJson out)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl
  · read_plain_key "neg"; rfl
  · read_plain_key "inv"; rfl
  · read_plain_key "not"; rfl

theorem copy_row : keyRow layout ("copy", [a], none) [out] = instruction "copy"
    [("val", toJson a), ("output", toJson out)] := by
  read_plain_key "copy"; rfl

theorem select_row : keyRow layout ("cond_select", [a, b, c], none) [out] =
    instruction "cond_select" [("bit", toJson a), ("a", toJson b), ("b", toJson c),
      ("output", toJson out)] := by
  read_plain_key "cond_select"; rfl

theorem jubjubFromNative_row :
    keyRow layout ("jubjub_scalar_from_native", [a], none) [out] =
      instruction "jubjub_scalar_from_native" [("native", toJson a), ("output", toJson out)] := by
  read_plain_key "jubjub_scalar_from_native"; rfl

theorem jubjubToNative_row : keyRow layout ("encode_jubjub_scalar", [a], none) [out] =
    instruction "encode" [("input", toJson a), ("outputs", toJson [out])] := by
  read_plain_key "encode_jubjub_scalar"; rfl

theorem encodeByte_row : keyRow layout ("encode_byte", [a], none) [out] =
    instruction "encode" [("input", toJson a), ("outputs", toJson [out])] := by
  read_plain_key "encode_byte"; rfl

theorem jubjubPoint_row : keyRow layout ("from_coordinates_jubjub", [a, b], none) [out] =
    instruction "from_coordinates" [("inputs", toJson [a, b]), ("output", toJson out)] := by
  read_plain_key "from_coordinates_jubjub"; rfl

theorem foreignPoint_row (curve : String) :
    keyRow layout ("from_coordinates:" ++ curve, [a, b], none) [out] =
      instruction "from_coordinates" [("inputs", toJson [a, b]), ("output", toJson out)] := by
  read_key "from_coordinates" curve; rfl

theorem constant_row (type : String) :
    keyRow layout ("load_constant:" ++ type, operands, none) [out] = instruction "load_constant"
      [("type", toJson type), ("encoding", toJson operands), ("output", toJson out)] := by
  read_key "load_constant" type; rfl

theorem encodeForeign_row (type : String) (index : Nat) :
    keyRow layout ("encode_foreign:" ++ type, [a], some index) outs =
      instruction "encode" [("input", toJson a), ("outputs", toJson outs)] := by
  read_key "encode_foreign" type; rfl

theorem jubjubGenerator_row : keyRow layout ("ec_mul_generator", [a], none) [out] =
    instruction "ec_mul_generator" [("scalar", toJson a), ("output", toJson out)] := by
  read_plain_key "ec_mul_generator"; rfl

theorem foreignGenerator_row (curve : String) :
    keyRow layout ("ec_mul_generator:" ++ curve, [a], none) [out] =
      instruction "ec_mul_generator" [("scalar", toJson a), ("output", toJson out)] := by
  read_key "ec_mul_generator" curve; rfl

theorem jubjubMul_row : keyRow layout ("ec_mul", [a, b], none) [out] =
    instruction "ec_mul" [("a", toJson a), ("scalar", toJson b), ("output", toJson out)] := by
  read_plain_key "ec_mul"; rfl

theorem foreignMul_row (curve : String) :
    keyRow layout ("ec_mul:" ++ curve, [a, b], none) [out] =
      instruction "ec_mul" [("a", toJson a), ("scalar", toJson b), ("output", toJson out)] := by
  read_key "ec_mul" curve; rfl

theorem encodeBytes32_row (index : Nat) :
    keyRow layout ("encode_bytes32", [a], some index) outs =
      instruction "bytes_into_natives" [("bytes", toJson a), ("outputs", toJson outs)] := by
  read_plain_key "encode_bytes32"; rfl

theorem encodeBytes_row (length index : Nat) :
    keyRow layout ("encode_bytes:" ++ toString length, [a], some index) outs =
      instruction "bytes_into_natives" [("bytes", toJson a), ("outputs", toJson outs)] := by
  read_key "encode_bytes" (toString length); rfl

theorem persistentHash_row (kind : String) :
    keyRow layout ("persistent_hash:" ++ kind, operands, none) [out] =
      instruction "persistent_hash" [("alignment", persistentAlignment layout kind),
        ("inputs", toJson operands), ("output", toJson out)] := by
  read_key "persistent_hash" kind; rfl

theorem digest_row (algorithm : String)
    (known : algorithm ∈ ["persistent_hash", "sha512", "keccak256"]) (length : Nat) :
    keyRow layout (algorithm, operands, some length) [out] = instruction algorithm
      [("alignment", digestAlignment algorithm operands length),
        ("inputs", toJson operands), ("output", toJson out)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl
  · read_plain_key "persistent_hash"; rfl
  · read_plain_key "sha512"; rfl
  · read_plain_key "keccak256"; rfl

theorem sha512Fab_row (fingerprint : String) :
    keyRow layout ("sha512_fab:" ++ fingerprint, operands, none) [out] = instruction "sha512"
      [("alignment", layout ("fab:" ++ fingerprint)), ("inputs", toJson operands),
        ("output", toJson out)] := by
  read_key "sha512_fab" fingerprint; rfl

theorem keccak256Fab_row (fingerprint : String) :
    keyRow layout ("keccak256_fab:" ++ fingerprint, operands, none) [out] = instruction "keccak256"
      [("alignment", layout ("fab:" ++ fingerprint)), ("inputs", toJson operands),
        ("output", toJson out)] := by
  read_key "keccak256_fab" fingerprint; rfl

theorem toBytes_row : keyRow layout ("to_bytes", [a], none) [out] =
    instruction "to_bytes" [("input", toJson a), ("output", toJson out)] := by
  read_plain_key "to_bytes"; rfl

theorem foreignToBytes_row (type : String) :
    keyRow layout ("foreign_to_bytes:" ++ type, [a], none) [out] =
      instruction "to_bytes" [("input", toJson a), ("output", toJson out)] := by
  read_key "foreign_to_bytes" type; rfl

theorem bytesFromNatives_row (length : Nat) :
    keyRow layout ("bytes_from_natives", operands, some length) [out] =
      instruction "bytes_from_natives" [("inputs", toJson operands), ("len", toJson length),
        ("output", toJson out)] := by
  read_plain_key "bytes_from_natives"; rfl

theorem nth_row (index : Nat) : keyRow layout ("nth", [a], some index) [out] =
    instruction "nth" [("bytes", toJson a), ("index", toJson index), ("output", toJson out)] := by
  read_plain_key "nth"; rfl

theorem reverse_row : keyRow layout ("reverse", [a], none) [out] =
    instruction "reverse" [("bytes", toJson a), ("output", toJson out)] := by
  read_plain_key "reverse"; rfl

theorem slice_row (start count : Nat) :
    keyRow layout ("slice:" ++ toString start, [a], some count) [out] = instruction "slice"
      [("bytes", toJson a), ("start", toJson start), ("len", toJson count),
        ("output", toJson out)] := by
  read_key "slice" (toString start)
  rw [toNat_toString]
  rfl

theorem concat_row : keyRow layout ("concat", [a, b], none) [out] =
    instruction "concat" [("inputs", toJson [a, b]), ("output", toJson out)] := by
  read_plain_key "concat"; rfl

theorem fromBytes_row (type : String) :
    keyRow layout ("from_bytes:" ++ type, [a], none) [out] = instruction "from_bytes"
      [("bytes", toJson a), ("type", toJson type), ("output", toJson out)] := by
  read_key "from_bytes" type; rfl

theorem foreignFromBytes_row (type : String) (length : Nat) :
    keyRow layout ("foreign_from_bytes:" ++ type, [a], some length) [out] =
      instruction "from_bytes" [("bytes", toJson a), ("type", toJson type),
        ("output", toJson out)] := by
  read_key "foreign_from_bytes" type; rfl

theorem hashToCurve_row : keyRow layout ("hash_to_curve", operands, none) [out] =
    instruction "hash_to_curve" [("inputs", toJson operands), ("output", toJson out)] := by
  read_plain_key "hash_to_curve"; rfl

theorem transientHash_row : keyRow layout ("transient_hash", operands, none) [out] =
    instruction "transient_hash" [("inputs", toJson operands), ("output", toJson out)] := by
  read_plain_key "transient_hash"; rfl

theorem alignment_bytes32 : persistentAlignment layout "bytes32" = printed [.bytes 32] := by
  have plain : family "bytes32" = "bytes32" := by decide
  simp only [persistentAlignment, plain]

theorem alignment_nativeField :
    persistentAlignment layout "native-field" = printed [.field] := by
  have plain : family "native-field" = "native-field" := by decide
  simp only [persistentAlignment, plain]

theorem alignment_bytes32Vector (count : Nat) :
    persistentAlignment layout ("bytes32-vector:" ++ toString count) =
      printed (List.replicate count (.bytes 32)) := by
  have parts := tagged (toString count) "bytes32-vector" (by decide)
  have spelled : "bytes32-vector" ++ ":" = "bytes32-vector:" := by decide
  rw [spelled] at parts
  simp only [persistentAlignment, parts.1, parts.2, toNat_toString, Option.getD_some]

theorem alignment_nativeVector (count : Nat) :
    persistentAlignment layout ("native-field-vector:" ++ toString count) =
      printed (List.replicate count .field) := by
  have parts := tagged (toString count) "native-field-vector" (by decide)
  have spelled : "native-field-vector" ++ ":" = "native-field-vector:" := by decide
  rw [spelled] at parts
  simp only [persistentAlignment, parts.1, parts.2, toNat_toString, Option.getD_some]

theorem alignment_fab (fingerprint : String) :
    persistentAlignment layout ("fab:" ++ fingerprint) = layout ("fab:" ++ fingerprint) := by
  have parts := tagged fingerprint "fab" (by decide)
  have spelled : "fab" ++ ":" = "fab:" := by decide
  rw [spelled] at parts
  simp only [persistentAlignment, parts.1]
  rfl

theorem alignment_commit (fingerprint : String) :
    persistentAlignment layout ("fab-commit:" ++ fingerprint) =
      layout ("fab-commit:" ++ fingerprint) := by
  have parts := tagged fingerprint "fab-commit" (by decide)
  have spelled : "fab-commit" ++ ":" = "fab-commit:" := by decide
  rw [spelled] at parts
  simp only [persistentAlignment, parts.1]
  rfl

/-- A correctly packed byte string never has the five operands of a point. -/
theorem digestAlignment_bytes (algorithm : String) (length : Nat)
    (packed : operands.length = bytesChunkCount length) :
    digestAlignment algorithm operands length = printed (bytesAlignment length) := by
  unfold digestAlignment
  split
  · next both =>
    simp only [Bool.and_eq_true, beq_iff_eq] at both
    simp [both.1.2, both.2, bytesChunkCount] at packed
  · rfl

theorem digestAlignment_point (five : operands.length = 5) :
    digestAlignment "keccak256" operands 96 = printed pointAlignment := by
  simp [digestAlignment, five]

end Rows

end Noctium.Verification.ReuseKeys
