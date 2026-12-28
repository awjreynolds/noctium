import Lean
import Noctium.Backend.Impact
import Noctium.Backend.Impact.EvaluatedJson

open Noctium Noctium.Backend.Impact

private def operations : List Op :=
  [.dup, .newMap, .member, .checkpoint, .insert 15, .addImmediate (.uint (2^32-1) (2^32-1)),
   .subImmediate (.uint (2^32-1) 1), .index 7 false, .index 7 true,
   .indexPath 7 true (List.replicate 15 (.sized 1 (.native 9))),
   .mapIndex 3 (.nativeFields [.native 0, .native 1]),
   .push (.field (.native 7)) true, .push (.bit true) false,
   .push (.bytes 33 (.bytesLiteral 33 (List.range 33))) false,
   .popeq (.counter (.uint (2^64-1) 9)),
   .listReset 1 [], .merkleTreeReset 2 20, .historicMerkleTreeReset 3 20,
   .merkleTreeResetAt 4 20 true [.sized 1 (.native 9)] true,
   .claimShielded .receive (.bytesLiteral 32 (List.range 32)),
   .mapIsEmpty 5 [] "empty", .merkleTreeIsFull 6 20 "full",
   .mapRemove 7 [.sized 1 (.native 8)], .listPopFront 8 [],
   .mintShielded (.bytesLiteral 32 (List.range 32)) (.uint (2^64-1) (2^64-1)),
   .mintUnshielded (.bytesLiteral 32 (List.range 32)) (.uint (2^64-1) 1),
   .emitEvent .paused (.bytesLiteral 0 []),
   .merkleTreeCheckRoot 9 20 (.native 11) "matches",
   .readCaller ⟨"present", "isContract", "contract", "user"⟩,
   .claimContractCall (.bytesLiteral 32 (List.range 32))
     (.bytesLiteral 32 ((List.range 32).map (· + 32))) (.native 13)]

private def readResults : EvalEnv :=
  [("empty", .bool true), ("full", .bool false), ("matches", .bool true),
    ("present", .bool true), ("isContract", .bool true),
    ("contract", .bytes 32 (List.range 32)), ("user", .bytes 32 (List.replicate 32 0))]

private def encodedGroups : Except String String := do
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "hash"}
  let groups := operations.flatMap Op.fieldGroups
  let result := groups.mapM fun group => group.mapM fun value => do
    pure (toString (← value.eval ctx readResults))
  pure (Lean.toJson (← result)).compress

def main : IO Unit := do
  IO.println (← IO.ofExcept encodedGroups)

run_meta do
  let expected := include_str "../runtime/tests/fixtures/impact-vm-groups.json"
  unless encodedGroups.toOption == some expected.trimAscii.toString do
    throwError "replay fixture differs from the groups written by Op.fieldGroups"

private def evaluatedGroups (ops : List Op) : Option (List (List Nat)) :=
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "hash"}
  let plan : Plan := {operations := ops}
  let result := plan.fieldGroups.mapM fun fields => fields.mapM fun value => value.eval ctx []
  result.toOption

#guard evaluatedGroups [
    .index 7 true, .mapIndex 4 (.nativeFields [.native 6, .native 8]),
    .push (.field (.native 9)) true, .popeq (.bitExpr (.bool true)),
    .insert 3, .subImmediate (.uint (2^32-1) 17),
    .indexPath 3 false [.sized 2 (.native 259), .sized 1 (.native 7)]] ==
  some [[0x70, 1, 1, 7], [0x51, 1, 1, 4, 2, Field.modulus - 2, Field.modulus - 2, 6, 8],
    [0x11, 1, 1, Field.modulus - 2, 9], [0x0c, 1, 1, 1],
    [0x93], [0x0f, 17], [0x52, 1, 1, 3, 1, 2, 259, 1, 1, 7]]

private def splitBytes := [5, 2] ++ List.replicate 29 0 ++ [7]

#guard evaluatedGroups [
    .popeq (.bytes32 (.bytesLiteral 32 splitBytes)),
    .popeq (.bytes 32 (.bytesLiteral 32 splitBytes)),
    .push (.counter (.uint (2^64-1) 123)) true,
    .pushFields .null [.mk .bool (.bool false), .mk .native (.native 23)] true] ==
  some [[12, 1, 32, 7, 517], [12, 1, 32, 7, 517], [17, 1, 1, 8, 123],
    [17, 1, 2, 1, Field.modulus - 2, 0, 23]]

#guard match (Op.popeqFields .null [.mk .jubjubPoint (.ref "p"), .mk .bool (.bool true)]).fields with
  | .native 12 :: .native 3 :: .native x :: .native y :: .native 1 ::
      .jubjubCoordinate _ 0 :: .jubjubCoordinate _ 1 :: [_] =>
    x == Field.modulus - 2 && y == Field.modulus - 2
  | _ => false

private def encoded (value : Aligned) : Option Lean.Json :=
  (value.toJson {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "hash"} []).toOption

#guard (encoded (.nativeFields [.native 0, .native 510])).map (·.getObjValD "value") ==
  some (Lean.toJson ([[], [254, 1]] : List (List Nat)))
#guard encoded (.bytes 3 (.bytesLiteral 3 [7, 0, 8])) ==
  (Lean.Json.parse "{\"value\":[[7,0,8]],\"alignment\":[{\"tag\":\"atom\",\"value\":{\"tag\":\"bytes\",\"length\":3}}]}").toOption

#guard evaluatedGroups [.checkpoint, .listReset 1 [], .mapRemove 7 [], .dup] ==
  some [[0xff], [0x10, 1, 1, 1, 1], [0x11, 51, 0, 0, 1, 1, 8, 0], [0x91], [0x30]]

#guard
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "hash"}
  let plan : Plan := {operations := [.checkpoint, .listReset 1 [], .mapRemove 7 [], .dup]}
  (plan.fields.mapM fun (field : Scalar) => field.eval ctx []).toOption ==
    some [0xff, 0x10, 1, 1, 1, 1, 0x11, 51, 0, 0, 1, 1, 8, 0, 0x91, 0x30]

namespace WritableOpcodes

open Lean Meta

private def opcodeFamily (word : Nat) : Nat :=
  if 0x30 ≤ word ∧ word < 0xff then word / 16 * 16 else word

private partial def branches (term : Lean.Expr) : MetaM (Array Lean.Expr) := do
  match term.headBeta with
  | .mdata _ body => branches body
  | .letE _ _ value body _ => branches (body.instantiate1 value)
  | term =>
    if term.isAppOfArity ``ite 5 then
      return (← branches term.appFn!.appArg!) ++ (← branches term.appArg!)
    if let some split ← matchMatcherApp? term then
      let mut found := #[]
      for alternative in split.alts, binders in split.altNumParams do
        let mut body := alternative
        for _ in [0:binders] do body := body.bindingBody!.instantiate1 (mkConst `bound)
        found := found ++ (← branches (mkAppN body split.remaining))
      return found
    let .const name levels := term.getAppFn | return #[term]
    if name == ``operandGroup then return #[term]
    unless (`Noctium.Backend.Impact).isPrefixOf (privateToUserName name) do return #[term]
    let some value := (← getConstInfo name).value? | return #[term]
    branches ((value.instantiateLevelParams (← getConstInfo name).levelParams levels).beta
      term.getAppArgs)

private def isLength (term : Lean.Expr) : _root_.Bool :=
  term.isAppOfArity ``List.length 2 || term.isConstOf `bound

private inductive Word where
  | fixed (value : Nat)
  | withOperand (value : Nat)

private def Word.plus (term : Lean.Expr) : Word → Word → MetaM Word
  | .fixed left, .fixed right => pure (.fixed (left + right))
  | .withOperand left, .fixed right | .fixed left, .withOperand right =>
    pure (.withOperand (left + right))
  | .withOperand _, .withOperand _ => throwError "unread opcode operands {term}"

private partial def words (term : Lean.Expr) : MetaM (Array Word) := do
  (← branches term).flatMapM fun term => do
    if let some word := term.rawNatLit? then return #[.fixed word]
    if isLength term then return #[.withOperand 0]
    if term.isAppOfArity ``OfNat.ofNat 3 then return ← words term.appFn!.appArg!
    if term.isAppOfArity ``HAdd.hAdd 6 then
      let right ← words term.appArg!
      return ← (← words term.appFn!.appArg!).flatMapM fun left => right.mapM (Word.plus term left ·)
    throwError "unread opcode {term}"

private def opcodes (term : Lean.Expr) : MetaM (Array Nat) := do
  (← words term).mapM fun
    | .fixed word => pure word
    | .withOperand word => do
      unless 0x30 ≤ word ∧ word < 0xff do throwError "opcode {word} takes no operand: {term}"
      throwError "unchecked opcode operand: {term}"

private partial def firstWords (group : Lean.Expr) : MetaM (Array Nat) := do
  (← branches group).flatMapM fun group => do
    if group.isAppOfArity ``HAppend.hAppend 6 then return ← firstWords group.appFn!.appArg!
    if group.isAppOfArity ``operandGroup 3 then
      return ← (← words group.getAppArgs[0]!).mapM fun
        | .fixed family => do
          unless 3 ≤ family ∧ family ≤ 10 do throwError "invalid operand family {family}"
          pure (16 * family)
        | .withOperand _ => throwError "unread opcode family {group}"
    unless group.isAppOfArity ``List.cons 3 do throwError "unread opcode group {group}"
    (← branches group.appFn!.appArg!).flatMapM fun word => do
      unless word.isAppOfArity ``Noctium.Expr.native 1 do throwError "unread opcode word {word}"
      opcodes word.appArg!

private partial def groupWords (groups : Lean.Expr) : MetaM (Array Nat) := do
  (← branches groups).flatMapM fun groups => do
    if groups.isAppOfArity ``List.nil 1 then return #[]
    if groups.isAppOfArity ``List.cons 3 then
      return (← firstWords groups.appFn!.appArg!) ++ (← groupWords groups.appArg!)
    if groups.isAppOfArity ``HAppend.hAppend 6 then
      return (← groupWords groups.appFn!.appArg!) ++ (← groupWords groups.appArg!)
    throwError "unread opcode groups {groups}"

private def ordered (words : Array Nat) : List Nat :=
  ((words.map opcodeFamily).toList.eraseDups).mergeSort

private def compared : List Nat :=
  ordered ((operations.flatMap Op.fieldGroups).filterMap fun
    | .native word :: _ => some word
    | _ => none).toArray

private def writable (encoder : Name) : MetaM (List Nat) := do
  let mut body := (← getConstInfo encoder).value!
  while body.isLambda do body := body.bindingBody!.instantiate1 (mkConst `bound)
  return ordered (← groupWords body)

private def missing (encoder : Name) : MetaM (List Nat) := do
  return (← writable encoder).filter (!compared.contains ·)

run_meta do
  let written ← writable ``Op.fieldGroups
  unless written == compared do
    throwError "the fixture lacks the opcodes {← missing ``Op.fieldGroups}, \
      and the encoder does not write {compared.filter (!written.contains ·)}"
  let families := compared.length
  unless families == 31 do throwError "{families} opcode families, expected 31"

example (family : Fin 16) (n : Nat) (payload : List Scalar) :
    operandGroup family n payload =
      if n < 16 then .native (16 * family.val + n) :: payload else [] := by
  unfold operandGroup
  split <;> simp_all

private def pushCollision : List (List Scalar) := [operandGroup 1 11]
private def carriedOpcode (keys : List Aligned) : List (List Scalar) :=
  [[.native (0xaf + keys.length)]]
private def newFamily : List (List Scalar) := [[.native 0xb0]]
private def highFamily (n : Nat) : List (List Scalar) := [operandGroup 11 n]
private def shiftedSize : List (List Scalar) := [[.native (0x04 + 3)]]
private def indexed (keys : List Aligned) : List (List Scalar) :=
  [operandGroup (if keys.isEmpty then 7 else 5) (keys.length + 1)]
private def sizeWithOperand (keys : List Aligned) : List (List Scalar) :=
  [[.native (0x04 + keys.length)]]
private def doubled (keys : List Aligned) : List (List Scalar) :=
  [[.native (0x50 + 2 * keys.length)]]

private def refusal (encoder : Name) : MetaM String := do
  try discard (writable encoder); return "read"
  catch problem => return (← problem.toMessageData.toString)

run_meta do
  unless (← refusal ``pushCollision).startsWith "invalid operand family 1" do
    throwError "operandGroup 1 11 hid opcode 0x1b behind Push"

run_meta do
  unless (← refusal ``carriedOpcode).startsWith "unchecked opcode operand" do
    throwError "0xaf + keys.length hid opcode 0xb0 behind Ins"

run_meta do
  unless (← refusal ``highFamily).startsWith "invalid operand family 11" do
    throwError "an operand above the Ins families was accepted"
  unless (← missing ``newFamily) == [0xb0] do throwError "a new operand family was not reported"
  unless (← missing ``shiftedSize) == [7] do throwError "a shifted opcode was not reported"
  unless (← writable ``indexed) == [0x50, 0x70] do throwError "an indexed opcode was not read"
  unless (← refusal ``sizeWithOperand).startsWith "opcode 4 takes no operand" do
    throwError "an operand on opcode 4 was accepted"
  unless (← refusal ``doubled).startsWith "unread opcode" do
    throwError "an unread operand was accepted"

end WritableOpcodes
