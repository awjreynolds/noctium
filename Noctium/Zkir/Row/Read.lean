import Noctium.Zkir.Row.Print

open Lean

namespace Noctium.Zkir

open Verification.NativeRelationJson

private def exact (row : Json) (names : List String) : Except String Unit :=
  exactFields row ("op" :: names)

private def natural : Json → Except String Nat
  | .num ⟨.ofNat n, 0⟩ => .ok n
  | _ => .error "expected a natural number"

private def readU32 (j : Json) : Except String U32 := do
  let n ← natural j
  if h : n < 2 ^ 32 then return ⟨n, h⟩
  throw "expected a 32-bit unsigned integer"

private def readAtom (json : Json) : Except String Atom := do
  exactFields json ["tag", "value"]
  ensure ((← json.getObjValAs? String "tag") == "atom") "expected an alignment atom"
  let value ← json.getObjVal? "value"
  match ← value.getObjValAs? String "tag" with
  | "field" => exactFields value ["tag"]; return .field
  | "bytes" =>
    exactFields value ["tag", "length"]
    return .bytes (← natural (← value.getObjVal? "length"))
  | tag => throw s!"unsupported alignment atom {tag}"

private def readOne (j : Json) : Except String Operand := do
  Operand.read (← j.getStr?)

private def readGuard (j : Json) : Except String (Option Operand) :=
  if j.isNull then pure none else some <$> readOne j

private def readArray (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

private def readImmediate (j : Json) : Except String Immediate := do
  Immediate.read (← j.getStr?)

private def pair (xs : List α) : Except String (α × α) :=
  match xs with
  | [x, y] => .ok (x, y)
  | _ => .error "expected two coordinates"

private def readMany := readArray readOne
private def readNames := readArray Json.getStr?
private def readAlignment := readArray readAtom

def Row.read (json : Json) : Except String (Row Operand) := do
  let one := fun name => do readOne (← json.getObjVal? name)
  let many := fun name => do readMany (← json.getObjVal? name)
  let text := json.getObjValAs? String
  let number := fun name => do readU32 (← json.getObjVal? name)
  let names := fun name => do readNames (← json.getObjVal? name)
  let op ← text "op"
  let digest := fun kind => do
    exact json ["alignment", "inputs", "output"]
    let atoms ← readAlignment (← json.getObjVal? "alignment")
    return Row.digest kind atoms (← many "inputs") (← text "output")
  let gate := fun kind => do
    exact json ["inputs", "output"]; return Row.gate kind (← many "inputs") (← text "output")
  let input := fun lane => do
    exact json ["guard", "type", "output"]
    let guard ← json.getObjVal? "guard"
    return Row.input lane (← readGuard guard)
      (← text "type") (← text "output")
  match op with
  | "public_input" => input .publicLane
  | "private_input" => input .privateLane
  | "load_constant" => exact json ["type", "encoding", "output"]
                       return .constant (← text "type") (← readArray readImmediate (← json.getObjVal? "encoding")) (← text "output")
  | "copy" => exact json ["val", "output"]; return .copy (← one "val") (← text "output")
  | "add" => exact json ["a", "b", "output"]; return .add (← one "a") (← one "b") (← text "output")
  | "mul" => exact json ["a", "b", "output"]; return .mul (← one "a") (← one "b") (← text "output")
  | "neg" => exact json ["a", "output"]; return .neg (← one "a") (← text "output")
  | "inv" => exact json ["a", "output"]; return .inv (← one "a") (← text "output")
  | "not" => exact json ["a", "output"]; return .not (← one "a") (← text "output")
  | "test_eq" => exact json ["a", "b", "output"]
                 return .testEq (← one "a") (← one "b") (← text "output")
  | "less_than" => exact json ["a", "b", "bits", "output"]
                   return .lessThan (← one "a") (← one "b") (← number "bits") (← text "output")
  | "cond_select" => exact json ["bit", "a", "b", "output"]
                     return .select (← one "bit") (← one "a") (← one "b") (← text "output")
  | "and" => gate .and
  | "or" => gate .or
  | "xor" => gate .xor
  | "assert" => exact json ["cond"]; return .assert (← one "cond")
  | "constrain_eq" => exact json ["a", "b"]; return .equal (← one "a") (← one "b")
  | "constrain_bits" => exact json ["val", "bits"]; return .bits (← one "val") (← number "bits")
  | "constrain_to_boolean" => exact json ["val"]; return .boolean (← one "val")
  | "transient_hash" => exact json ["inputs", "output"]
                        return .transientHash (← many "inputs") (← text "output")
  | "hash_to_curve" => exact json ["inputs", "output"]
                       return .hashToCurve (← many "inputs") (← text "output")
  | "persistent_hash" => digest .persistent
  | "sha512" => digest .sha512
  | "keccak256" => digest .keccak256
  | "encode" => exact json ["input", "outputs"]; return .encode (← one "input") (← names "outputs")
  | "bytes_into_natives" => exact json ["bytes", "outputs"]
                            return .bytesIntoNatives (← one "bytes") (← names "outputs")
  | "into_coordinates" => exact json ["point", "outputs"]
                          return .intoCoordinates (← one "point") (← pair (← names "outputs"))
  | "from_coordinates" => exact json ["inputs", "output"]
                          return .fromCoordinates (← pair (← many "inputs")) (← text "output")
  | "bytes_from_natives" => exact json ["inputs", "len", "output"]
                            return .bytesFromNatives (← many "inputs") (← number "len") (← text "output")
  | "to_bytes" => exact json ["input", "output"]; return .toBytes (← one "input") (← text "output")
  | "from_bytes" => exact json ["bytes", "type", "output"]
                    return .fromBytes (← one "bytes") (← text "type") (← text "output")
  | "reverse" => exact json ["bytes", "output"]; return .reverse (← one "bytes") (← text "output")
  | "slice" => exact json ["bytes", "start", "len", "output"]
               return .slice (← one "bytes") (← number "start") (← number "len") (← text "output")
  | "nth" => exact json ["bytes", "index", "output"]
             return .nth (← one "bytes") (← number "index") (← text "output")
  | "concat" => exact json ["inputs", "output"]; return .concat (← many "inputs") (← text "output")
  | "jubjub_scalar_from_native" => exact json ["native", "output"]
                                   return .scalarFromNative (← one "native") (← text "output")
  | "ec_mul_generator" => exact json ["scalar", "output"]
                          return .mulGenerator (← one "scalar") (← text "output")
  | "ec_mul" => exact json ["a", "scalar", "output"]
                return .pointMul (← one "a") (← one "scalar") (← text "output")
  | "impact" => exact json ["guard", "inputs"]; return .impact (← one "guard") (← many "inputs")
  | "output" => exact json ["vals"]; return .output (← many "vals")
  | other => throw s!"unsupported opcode {other}"


private theorem readArray_print [ToJson β] (f : Json → Except String α) (g : α → β)
    (inverse : ∀ x, f (toJson (g x)) = .ok x) (xs : List α) :
    readArray f (toJson (xs.map g)) = .ok xs := by
  change ((xs.map g).toArray.map toJson).toList.mapM f = .ok xs
  rw [Array.toList_map, List.toList_toArray]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.mapM_cons, inverse, ih]
    rfl

private theorem one_ok (x : Operand) : readOne (toJson x.text) = .ok x :=
  Operand.read_text x

private theorem u32_ok (n : U32) : readU32 (toJson n.val) = .ok n := by
  change (if h : n.val < 2 ^ 32 then Except.ok (ε := String) (⟨n.val, h⟩ : U32)
    else .error "expected a 32-bit unsigned integer") = _
  rw [dite_eq_left n.isLt]

private theorem immediate_ok (x : Immediate) : readImmediate (toJson x.text) = .ok x := by
  have text : (toJson x.text).getStr? = .ok x.text := rfl
  simp only [readImmediate, text, Bind.bind, Except.bind, Immediate.read_text]

private theorem encoding_ok (xs : List Immediate) :
    readArray readImmediate (toJson (xs.map Immediate.text)) = .ok xs :=
  readArray_print readImmediate Immediate.text immediate_ok xs

private theorem many_ok (xs : List Operand) :
    readMany (toJson (xs.map Operand.text)) = .ok xs :=
  readArray_print readOne Operand.text one_ok xs

private theorem names_ok (xs : List String) : readNames (toJson xs) = .ok xs := by
  simpa only [readNames, List.map_id] using readArray_print Json.getStr? id (fun _ => rfl) xs

private theorem alignment_ok (xs : List Atom) :
    readAlignment (toJson (xs.map Atom.print)) = .ok xs :=
  readArray_print readAtom Atom.print (by intro x; cases x <;> rfl) xs

private theorem guard_ok (g : Option Operand) :
    readGuard (g.elim .null (toJson ∘ Operand.text)) = .ok g := by
  cases g with
  | none => rfl
  | some x =>
    change (some <$> readOne (toJson x.text)) = _
    rw [one_ok]
    rfl

set_option maxHeartbeats 4000000 in
theorem Row.read_print (row : Row Operand) : Row.read (row.print Operand.text) = .ok row := by
  cases row
  case' input lane guard type dst =>
    cases lane <;>
      change (do return Row.input _ (← readGuard (guard.elim .null (toJson ∘ Operand.text))) type dst) = _
  case' constant type encoding dst =>
    change (do return Row.constant type (← readArray readImmediate (toJson (encoding.map Immediate.text))) dst) = _
  case' copy a dst =>
    change (do return Row.copy (← readOne (toJson a.text)) dst) = _
  case' add a b dst =>
    change (do return Row.add (← readOne (toJson a.text)) (← readOne (toJson b.text)) dst) = _
  case' mul a b dst =>
    change (do return Row.mul (← readOne (toJson a.text)) (← readOne (toJson b.text)) dst) = _
  case' neg a dst =>
    change (do return Row.neg (← readOne (toJson a.text)) dst) = _
  case' inv a dst =>
    change (do return Row.inv (← readOne (toJson a.text)) dst) = _
  case' not a dst =>
    change (do return Row.not (← readOne (toJson a.text)) dst) = _
  case' testEq a b dst =>
    change (do return Row.testEq (← readOne (toJson a.text)) (← readOne (toJson b.text)) dst) = _
  case' lessThan a b bits dst =>
    change (do return Row.lessThan (← readOne (toJson a.text)) (← readOne (toJson b.text)) (← readU32 (toJson bits.val)) dst) = _
  case' select bit a b dst =>
    change (do return Row.select (← readOne (toJson bit.text)) (← readOne (toJson a.text)) (← readOne (toJson b.text)) dst) = _
  case' gate kind inputs dst =>
    cases kind <;>
      change (do return Row.gate _ (← readMany (toJson (inputs.map Operand.text))) dst) = _
  case' assert a =>
    change (do return Row.assert (← readOne (toJson a.text))) = _
  case' equal a b =>
    change (do return Row.equal (← readOne (toJson a.text)) (← readOne (toJson b.text))) = _
  case' bits a width =>
    change (do return Row.bits (← readOne (toJson a.text)) (← readU32 (toJson width.val))) = _
  case' boolean a =>
    change (do return Row.boolean (← readOne (toJson a.text))) = _
  case' transientHash inputs dst =>
    change (do return Row.transientHash (← readMany (toJson (inputs.map Operand.text))) dst) = _
  case' hashToCurve inputs dst =>
    change (do return Row.hashToCurve (← readMany (toJson (inputs.map Operand.text))) dst) = _
  case' digest kind alignment inputs dst =>
    cases kind <;>
      change (do return Row.digest _ (← readAlignment (toJson (alignment.map Atom.print))) (← readMany (toJson (inputs.map Operand.text))) dst) = _
  case' encode a dsts =>
    change (do return Row.encode (← readOne (toJson a.text)) (← readNames (toJson dsts))) = _
  case' bytesIntoNatives a dsts =>
    change (do return Row.bytesIntoNatives (← readOne (toJson a.text)) (← readNames (toJson dsts))) = _
  case' intoCoordinates a dsts =>
    change (do return Row.intoCoordinates (← readOne (toJson a.text)) (← pair (← readNames (toJson [dsts.1, dsts.2])))) = _
  case' fromCoordinates inputs dst =>
    change (do return Row.fromCoordinates (← pair (← readMany (toJson ([inputs.1, inputs.2].map Operand.text)))) dst) = _
  case' bytesFromNatives inputs length dst =>
    change (do return Row.bytesFromNatives (← readMany (toJson (inputs.map Operand.text))) (← readU32 (toJson length.val)) dst) = _
  case' toBytes a dst =>
    change (do return Row.toBytes (← readOne (toJson a.text)) dst) = _
  case' fromBytes a type dst =>
    change (do return Row.fromBytes (← readOne (toJson a.text)) type dst) = _
  case' reverse a dst =>
    change (do return Row.reverse (← readOne (toJson a.text)) dst) = _
  case' slice a start length dst =>
    change (do return Row.slice (← readOne (toJson a.text)) (← readU32 (toJson start.val)) (← readU32 (toJson length.val)) dst) = _
  case' nth a index dst =>
    change (do return Row.nth (← readOne (toJson a.text)) (← readU32 (toJson index.val)) dst) = _
  case' concat inputs dst =>
    change (do return Row.concat (← readMany (toJson (inputs.map Operand.text))) dst) = _
  case' scalarFromNative a dst =>
    change (do return Row.scalarFromNative (← readOne (toJson a.text)) dst) = _
  case' mulGenerator scalar dst =>
    change (do return Row.mulGenerator (← readOne (toJson scalar.text)) dst) = _
  case' pointMul a scalar dst =>
    change (do return Row.pointMul (← readOne (toJson a.text)) (← readOne (toJson scalar.text)) dst) = _
  case' impact guard inputs =>
    change (do return Row.impact (← readOne (toJson guard.text)) (← readMany (toJson (inputs.map Operand.text)))) = _
  case' output values =>
    change (do return Row.output (← readMany (toJson (values.map Operand.text)))) = _
  all_goals simp only [u32_ok, encoding_ok, one_ok, many_ok, names_ok, alignment_ok, guard_ok, Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl

end Noctium.Zkir
