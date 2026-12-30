import Noctium.Zkir.Meaning
import Noctium.Zkir.Row.Read

open Noctium.Zkir

private def native := "Scalar<BLS12-381>"

private def wires : Kinds :=
  [("%field", .field), ("%point", .point), ("%exponent", .exponent), ("%digest", .digest),
    ("%bool", .bool)]

private def sources : List (String × String) :=
  wires.map (fun (name, _) => ((name.drop 1).toString, name)) ++
    [("unknown", "%unknown"), ("one", "0x01"), ("negative", "-0x01")]

private def kindName : Kind → String
  | .field => "field" | .point => "point" | .exponent => "exponent" | .digest => "digest"
  | .bool => "bool"

private def outcome (row : Row String) : Except String (List Constraint × List String) := do
  let (found, next) ← (← Row.read (row.print id)).resolve wires
  return (found, (next.take (next.length - wires.length)).map (kindName ·.2))

private def resolved (row : Row String) : Option (List Constraint × List String) :=
  (outcome row).toOption

private def accepted (row : String → String → Row String) : List String :=
  sources.flatMap fun (first, a) => sources.filterMap fun (second, b) =>
    (resolved (row a b)).map fun (_, kinds) => s!"{first} {second} -> {" ".intercalate kinds}"

private def alone (row : String → Row String) : List String :=
  sources.filterMap fun (name, a) =>
    (resolved (row a)).map fun (_, kinds) => s!"{name} -> {" ".intercalate kinds}"

private def numbers (result : String) : List String :=
  [s!"field field{result}", s!"field one{result}", s!"one field{result}", s!"one one{result}"]

#guard accepted (.add · · "%d") =
  ["field field -> field", "field one -> field", "point point -> point", "one field -> field",
    "one one -> field"]
#guard accepted (.testEq · · "%d") =
  ["field field -> field", "field one -> field", "point point -> field", "one field -> field",
    "one one -> field"]
#guard accepted (.mul · · "%d") = numbers " -> field"
#guard accepted (.lessThan · · 8 "%d") = numbers " -> field"
#guard accepted .equal = numbers " -> "
#guard accepted (fun a b => .fromCoordinates (a, b) "%d") = numbers " -> point"
#guard accepted (fun a b => .select "%field" a b "%d") =
  ["field field -> field", "field one -> field", "bool bool -> bool", "one field -> field",
    "one one -> field"]
#guard alone (.select · "%field" "%field" "%d") = ["field -> field", "one -> field"]
#guard alone (.select · "%bool" "%bool" "%d") = ["field -> bool", "one -> bool"]
#guard [Gate.and, .or, .xor].all fun kind =>
  accepted (fun a b => .gate kind [a, b] "%d") = ["bool bool -> bool"]
#guard accepted (.pointMul · · "%d") = ["point exponent -> point"]
#guard alone (.neg · "%d") = ["field -> field", "point -> point"]
#guard alone (.not · "%d") = ["field -> field", "one -> field"]
#guard alone .assert = ["field -> ", "one -> "]
#guard alone .boolean = ["field -> ", "one -> "]
#guard alone (.bits · 8) = ["field -> ", "one -> "]
#guard alone (.encode · ["%d"]) = ["exponent -> field", "bool -> field"]
#guard alone (.bytesIntoNatives · ["%lo", "%hi"]) = ["digest -> field field"]
#guard alone (.intoCoordinates · ("%x", "%y")) = ["point -> field field"]
#guard alone (.toBytes · "%d") = ["field -> digest"]
#guard alone (.scalarFromNative · "%d") = ["field -> exponent", "one -> exponent"]
#guard alone (.mulGenerator · "%d") = ["exponent -> point"]
#guard alone (fun a => .transientHash [a] "%d") = ["field -> field", "one -> field"]
#guard alone (fun a => .digest .persistent [.field] [a] "%d") = ["field -> digest", "one -> digest"]
#guard alone (.impact · []) = ["field -> ", "one -> "]
#guard alone (fun a => .impact "0x00" [a]) = ["field -> ", "one -> "]
#guard alone (fun a => .output [a]) = ["field -> ", "one -> "]
#guard alone (fun a => .input .publicLane (some a) native "%d") = ["field -> field"]

private def refused (reason : String) (row : Row String) : Bool :=
  match outcome row with
  | .error message => message == reason
  | .ok _ => false

#guard (resolved (.lessThan "%field" "%field" 248 "%d")).isSome
#guard (resolved (.bits "%field" 1)).isSome
#guard ([0, 249] : List U32).all fun size =>
  refused "unsupported native bit width" (.lessThan "%field" "%field" size "%d") &&
    refused "unsupported native bit width" (.bits "%field" size)
#guard refused "Impact literal guard must be zero or one" (.impact "0x02" [])
#guard refused "a private input has no guard" (.input .privateLane (some "%field") native "%d")
#guard (resolved (.input .privateLane none native "%d")).isSome
#guard ["JubjubPoint", "Bool", ""].all fun type =>
  refused "unsupported native value type/encoding" (.input .publicLane none type "%d")
#guard [["%bool"], ["%bool", "%bool", "%bool"]].all fun inputs =>
  refused "expected two Bool operands" (.gate .and inputs "%d")
#guard [[], ["%d", "%e"]].all fun names =>
  refused "expected one encoded field" (.encode "%exponent" names)
#guard refused "expected two limbs" (.bytesIntoNatives "%digest" ["%lo"])
#guard refused "invalid or repeated wire '%lo'" (.bytesIntoNatives "%digest" ["%lo", "%lo"])
#guard refused "invalid or repeated wire '%x'" (.intoCoordinates "%point" ("%x", "%x"))
#guard [([], []), ([.field], ["%field", "%field"]), ([.bytes 32], ["%field"])].all
  fun (atoms, inputs) => refused "hash alignment and operand count differ"
    (.digest .persistent atoms inputs "%d")
#guard refused "expected a 32-byte hash atom"
  (.digest .persistent [.bytes 31] ["%field", "%field"] "%d")
#guard (resolved (.digest .persistent [.bytes 32] ["%field", "%field"] "%d")).isSome
#guard ("" :: "d" :: "%" :: wires.map (·.1)).all fun name =>
  refused s!"invalid or repeated wire '{name}'" (.add "%field" "%field" name)
#guard refused "wrong or unknown wire '%unknown'" (.assert "%unknown")
#guard refused "wrong or unknown wire '%bool'" (.assert "%bool")
#guard ["-0x01", "-0x00"].all fun value =>
  refused s!"negative operand '{value}'" (.assert value)
#guard refused "expected a wire, found '0x01'" (.neg "0x01" "%d")

private def immediate (text : String) : List Immediate := (Immediate.read text).toOption.toList

#guard ["0x00", "0x01"].all fun value =>
  (resolved (.constant "Bool" (immediate value) "%d")).map (·.2) == some ["bool"]
#guard refused "a Bool constant is zero or one" (.constant "Bool" (immediate "0x02") "%d")
#guard ["-0x01", "-0x00"].all fun value =>
  refused s!"negative operand '{value}'" (.constant "Bool" (immediate value) "%d")
#guard [[], immediate "0x01" ++ immediate "0x01"].all fun encoding =>
  refused "a Bool constant has one field" (.constant "Bool" encoding "%d")
#guard refused "unsupported constant type" (.constant native (immediate "0x01") "%d")

#guard ([.copy "%field" "%d", .inv "%field" "%d", .hashToCurve ["%field"] "%d",
    .digest .sha512 [.field] ["%field"] "%d", .digest .keccak256 [.field] ["%field"] "%d",
    .bytesFromNatives ["%field"] 1 "%d", .fromBytes "%digest" native "%d",
    .reverse "%digest" "%d", .slice "%digest" 0 1 "%d", .nth "%digest" 0 "%d",
    .concat ["%digest"] "%d"] : List (Row String)).all
  (refused "row outside the constraint model")

private def meaning (row : Row String) : Option (List Constraint) := (resolved row).map (·.1)

private def field : Arg := .reference "%field"
private def boolean : Arg := .reference "%bool"
private def zero : Arg := .immediate Noctium.Verification.NativeRelation.zero
private def one : Arg := .immediate Noctium.Verification.NativeRelation.one

#guard meaning (.gate .and ["%bool", "%bool"] "%d") = some [.mul boolean boolean "%d"]
#guard meaning (.gate .or ["%bool", "%bool"] "%d") = some [.select boolean one boolean "%d"]
#guard meaning (.gate .xor ["%bool", "%bool"] "%d") =
  some [.testEq boolean boolean "xor:%d", .select (.reference "xor:%d") zero one "%d"]
#guard meaning (.not "%field" "%d") = some [.select field zero one "%d"]
#guard meaning (.encode "%bool" ["%d"]) = some [.add boolean zero "%d"]
#guard meaning (.constant "Bool" (immediate "0x01") "%d") = some [.add one zero "%d"]
#guard meaning (.add "%point" "%point" "%d") = some [.pointAdd "%point" "%point" "%d"]
#guard meaning (.input .publicLane (some "%field") native "%d") =
  some [.input .«public» (some "%field") "%d"]
#guard meaning (.lessThan "%field" "0x05" 8 "%d") =
  some [.lessThan field (.immediate (Noctium.Verification.NativeRelation.scalar 5)) 8 "%d"]
#guard meaning (.bytesIntoNatives "%digest" ["%lo", "%hi"]) =
  some [.bytesIntoNatives "%digest" "%lo" "%hi"]
#guard meaning (.intoCoordinates "%point" ("%x", "%y")) = some [.intoCoordinates "%point" "%x" "%y"]
#guard meaning (.fromCoordinates ("%field", "0x01") "%d") = some [.fromCoordinates field one "%d"]
#guard meaning (.neg "%point" "%d") = some [.pointNeg "%point" "%d"]
#guard meaning (.testEq "%point" "%point" "%d") = some [.pointTest "%point" "%point" "%d"]
#guard meaning (.pointMul "%point" "%exponent" "%d") = some [.pointMul "%point" "%exponent" "%d"]
#guard meaning (.select "%field" "0x01" "0x00" "%d") = some [.select field one zero "%d"]
#guard meaning (.select "%field" "%bool" "%bool" "%d") = some [.select field boolean boolean "%d"]
#guard meaning (.mul "%field" "0x01" "%d") = some [.mul field one "%d"]
#guard meaning (.equal "%field" "0x01") = some [.equal field one]
#guard meaning (.transientHash ["%field", "0x01"] "%d") = some [.transientHash [field, one] "%d"]
#guard meaning (.transientHash ["0x01", "%field", "0x00"] "%d") =
  some [.poseidon one field zero "%d"]
#guard meaning (.transientHash ["0x01", "%point", "0x00"] "%d") = none
#guard meaning (.transientHash ["0x01", "%field", "0x00", "%field"] "%d") =
  some [.transientHash [one, field, zero, field] "%d"]
#guard meaning (.impact "0x01" ["%field", "0x00"]) = some [.impact one [field, zero]]
#guard meaning (.digest .persistent [.bytes 32, .field] ["%field", "0x00", "0x01"] "%d") =
  some [.persistentHash [.bytes32, .field] [field, zero, one] "%d"]
#guard meaning (.output ["%field", "0x01"]) = some [.output [field, one]]

private def circuit (arity : Nat) (rows : List (Row String)) : String :=
  match rows.mapM (fun row => Row.read (row.print id)) |>.bind (resolveRows arity []) with
  | .ok found => s!"{found.length} rows"
  | .error message => message

#guard circuit 1 [.output ["0x01"]] == "1 rows"
#guard circuit 0 [.assert "0x01", .output []] == "2 rows"
private def zeroCircuits (zero : String) : List String :=
  [circuit 1 [.output [zero]], circuit 0 [.constant "Bool" (immediate zero) "%d", .output []],
    circuit 0 [.impact zero [], .output []]]

#guard zeroCircuits "0x00" == ["1 rows", "2 rows", "2 rows"]
#guard zeroCircuits "-0x00" == List.replicate 3 "negative operand '-0x00'"
#guard circuit 0 [] == "missing return row"
#guard circuit 0 [.assert "0x01"] == "missing return row"
#guard circuit 1 [.output []] == "invalid return row"
#guard circuit 0 [.output [], .output []] == "invalid return row"
#guard circuit 0 [.output [], .assert "0x01"] == "invalid return row"
#guard circuit 0 [.assert "%later", .input .publicLane none native "%later", .output []] ==
  "wrong or unknown wire '%later'"

section Meaning

open Noctium Noctium.Verification.NativeRelation

private def upTo (n : Nat) : List Nat := (List.range n).map (· + 1)
private def limb (bytes : List Nat) : Scalar :=
  scalar (bytes.reverse.foldl (fun sum byte => sum * 256 + byte) 0)

#guard preimage [.bytes32] [scalar 32, limb (upTo 31)] = some (upTo 32)
#guard preimage [.field] [limb (upTo 31)] = some (upTo 31 ++ [0])
#guard preimage [.field, .bytes32] [scalar 9, scalar 255, scalar 7] =
  some (9 :: List.replicate 31 0 ++ 7 :: List.replicate 30 0 ++ [255])
#guard preimage [.bytes32] [scalar 256, scalar 0] = none
#guard preimage [.bytes32] [scalar 0, scalar (2 ^ 248)] = none
#guard preimage [.bytes32] [scalar 0] = none
#guard preimage [] [scalar 0] = none

example : ValidDigest (List.replicate 32 255) := by unfold ValidDigest; decide
example : ¬ValidDigest (List.replicate 31 255) := by unfold ValidDigest; decide
example : ¬ValidDigest (List.replicate 32 256) := by unfold ValidDigest; decide

private def context (valid : _root_.Bool) : EvalContext where
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
  jubjub := { pointValid := fun _ => if valid then .ok () else .error "outside the curve" }

example : ValidPoint (context true) (0, 1) := ⟨by decide, by decide, rfl⟩
example : ¬ValidPoint (context false) (0, 1) := fun valid => nomatch valid.2.2
example : ¬ValidPoint (context true) (Field.modulus, 1) := fun valid => absurd valid.1 (by decide)
example : ¬ValidPoint (context true) (0, Field.modulus) :=
  fun valid => absurd valid.2.1 (by decide)

private def two : Arg := .immediate (scalar 2)
private def witness : Witness :=
  ⟨fun _ => scalar 2, fun _ => (0, 0), fun _ => ⟨0, by decide⟩, fun _ => []⟩

example : (Constraint.lessThan one one 1 "%d").Tested witness := by unfold Constraint.Tested; decide
example : ¬(Constraint.lessThan two one 1 "%d").Tested witness := by
  unfold Constraint.Tested; decide
example : ¬(Constraint.lessThan one two 1 "%d").Tested witness := by
  unfold Constraint.Tested; decide
example : (Constraint.assert one).Tested witness := by unfold Constraint.Tested; decide
example : ¬(Constraint.assert two).Tested witness := by unfold Constraint.Tested; decide
example : ¬(Constraint.input .«public» (some "%g") "%d").Tested witness := by
  unfold Constraint.Tested; decide
example : (Constraint.input .«public» none "%d").Tested witness := trivial

private def compared (a b : Nat) : Arg × Arg :=
  (.immediate (scalar a), .immediate (scalar b))

private def carries (output : Scalar) : Witness := {witness with native := fun _ => output}

#guard [1, 3, 4, 5, 8, 247, 248].map comparisonBits = [4, 4, 4, 6, 8, 248, 248]

example : ∀ row ∈ [(1, 4), (3, 4), (4, 4), (5, 6), (8, 8)], ∀ output ctx hash,
    let limit := 2 ^ row.2
    let holds := fun (a b : Nat) (output : Scalar) =>
      (Constraint.lessThan (compared a b).1 (compared a b).2 row.1 "%d").Holds ctx hash
        (carries output)
    holds (limit - 1) 0 (bit false) ∧ holds 0 (limit - 1) (bit true) ∧
      ¬holds limit 0 output ∧ ¬holds 0 limit output := by
  intro row member output ctx hash
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, fun held => absurd held.1.1 (Nat.lt_irrefl _),
      fun held => absurd held.1.2 (Nat.lt_irrefl _)⟩

example (ctx : EvalContext) (hash : Hash) :
    (Constraint.lessThan (compared 8 9).1 (compared 8 9).2 3 "%d").Holds ctx hash (carries one) ∧
      ¬(Constraint.lessThan (compared 8 9).1 (compared 8 9).2 3 "%d").Holds ctx hash
        (carries zero) ∧
      ¬(Constraint.lessThan (compared 8 9).1 (compared 8 9).2 3 "%d").Tested (carries one) :=
  ⟨⟨by decide, rfl⟩, fun held => zero_ne_one held.2, fun held => absurd held.1 (by decide)⟩

end Meaning
