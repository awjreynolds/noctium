import proofs.ConfidentialTokenBurnReads

/-! Bind the public read projection of direct burn to the ordered Impact groups.
The result key and the successor coordinates are wires from the curve computation.
This projection does not constrain how the curve computation produced them. -/
namespace OpenZeppelinPort.ConfidentialTokenBurn.ReadCircuit

open Noctium Verification NativeRelation
open ConfidentialTokenBurnFrom
open ConfidentialTokenBurnFrom.NativeEscrow (KeyAgreement)
open ConfidentialTokenBurnFrom.Registration (imm keyWords)
open ConfidentialTokenMintImpactGroups (concreteGroups)

private def high := "%input__noctium_bytes32_accountId_high"
private def low := "%input__noctium_bytes32_accountId_low31"
private def init := "%input_isInitialized"
private def regFlag := "%input_registered"

private def impact (args : List Operand) := Instruction.impact (imm 1) args

def fragment : Program :=
  let marker := imm (Field.modulus - 2)
  let words := keyWords "accountId"
  let dup := impact [imm 48]
  let echo := fun name => Arguments.emit [imm 1, marker, .reference name]
  ⟨[.input .public high, .bits (.reference high) 8,
    .input .public low, .bits (.reference low) 248,
    .input .public "%input_balanceC1X", .input .public "%input_balanceC1Y",
    .input .public "%input_balanceC2X", .input .public "%input_balanceC2Y",
    .input .public init, .boolean (.reference init),
    .input .public regFlag, .boolean (.reference regFlag),
    .input .public "%input_senderKey_x", .input .public "%input_senderKey_y",
    .input .public "%input_oldBalance_c1x", .input .public "%input_oldBalance_c1y",
    .input .public "%input_oldBalance_c2x", .input .public "%input_oldBalance_c2y",
    .testEq (.reference init) (imm 1) "%v243", .assert (.reference "%v243"),
    .testEq (.reference regFlag) (imm 1) "%v244", .assert (.reference "%v244"),
    .testEq (.reference "%input_senderKey_x") (.reference "%v237") "%v245",
    .assert (.reference "%v245"),
    .testEq (.reference "%input_senderKey_y") (.reference "%v238") "%v246",
    .assert (.reference "%v246"),
    .testEq (.reference "%input_oldBalance_c1x") (.reference "%input_balanceC1X") "%v247",
    .assert (.reference "%v247"),
    .testEq (.reference "%input_oldBalance_c1y") (.reference "%input_balanceC1Y") "%v248",
    .assert (.reference "%v248"),
    .testEq (.reference "%input_oldBalance_c2x") (.reference "%input_balanceC2X") "%v249",
    .assert (.reference "%v249"),
    .testEq (.reference "%input_oldBalance_c2y") (.reference "%input_balanceC2Y") "%v250",
    .assert (.reference "%v250")] ++
    Arguments.emit words ++ echo "%input_balanceC1X" ++ echo "%input_balanceC1Y" ++
    echo "%input_balanceC2X" ++ echo "%input_balanceC2Y" ++
    [dup, impact [imm 80, imm 1, marker, imm 5], impact [imm 12, imm 1, marker, .reference init],
     dup, impact [imm 80, imm 1, marker, imm 0], impact ([imm 16, imm 1] ++ words),
     impact [imm 24], .select (.reference regFlag) (imm 1) (imm 0) "%v251",
     impact [imm 12, imm 1, imm 1, .reference "%v251"],
     dup, impact ([imm 81, imm 1, marker, imm 0] ++ words),
     impact [imm 12, imm 2, marker, marker, .reference "%input_senderKey_x",
       .reference "%input_senderKey_y"],
     dup, impact ([imm 81, imm 1, marker, imm 1] ++ words),
     impact [imm 12, imm 4, marker, marker, marker, marker,
       .reference "%input_oldBalance_c1x", .reference "%input_oldBalance_c1y",
       .reference "%input_oldBalance_c2x", .reference "%input_oldBalance_c2y"]], 0, Bool.false⟩

def stored (w : Assignment) : Reads.Values :=
  ⟨w "%input_senderKey_x", w "%input_senderKey_y",
   w "%input_oldBalance_c1x", w "%input_oldBalance_c1y",
   w "%input_oldBalance_c2x", w "%input_oldBalance_c2y"⟩

def supplied (w : Assignment) : Reads.Values :=
  ⟨w "%v237", w "%v238", w "%input_balanceC1X", w "%input_balanceC1Y",
   w "%input_balanceC2X", w "%input_balanceC2Y"⟩

variable {hash : Hash} {w : Assignment} {streams : InputStreams}
  {observed : List (List Scalar)} {account : List Nat}

set_option maxHeartbeats 1000000 in
theorem required (sat : CircuitSatisfies hash fragment streams w observed) :
    w init = one ∧ w regFlag = one ∧ stored w = supplied w := by
  have eq (a : String) (b : Operand) (out : String)
      (test : Instruction.testEq (.reference a) b out ∈ fragment.instructions)
      (check : Instruction.assert (.reference out) ∈ fragment.instructions) :
      w a = b.read w :=
    test_eq_assert_sound _ _ (w out) (sat.instructions _ test) (sat.instructions _ check)
  refine ⟨eq init (imm 1) "%v243" (by decide) (by decide),
    eq regFlag (imm 1) "%v244" (by decide) (by decide), ?_⟩
  simp only [stored, supplied, Reads.Values.mk.injEq]
  exact ⟨eq _ (.reference "%v237") "%v245" (by decide) (by decide),
    eq _ (.reference "%v238") "%v246" (by decide) (by decide),
    eq _ (.reference "%input_balanceC1X") "%v247" (by decide) (by decide),
    eq _ (.reference "%input_balanceC1Y") "%v248" (by decide) (by decide),
    eq _ (.reference "%input_balanceC2X") "%v249" (by decide) (by decide),
    eq _ (.reference "%input_balanceC2Y") "%v250" (by decide) (by decide)⟩

def operations (w : Assignment) (account : List Nat) :=
  Reads.ops account (supplied w).keyFields (supplied w).balance

theorem groups (sat : CircuitSatisfies hash fragment streams w observed)
    (key : KeyAgreement w "accountId" account) :
    (operations w account).flatMap concreteGroups = observed := by
  obtain ⟨flag, reg, same⟩ := required sat
  have bit : w "%v251" = (if w regFlag = one then one else zero) :=
    (sat.instructions (.select (.reference regFlag) (imm 1) (imm 0) "%v251") (by decide)).2
  simp only [reg, ↓reduceIte] at bit
  obtain ⟨hi, lo⟩ := key
  change w high = _ at hi
  change w low = _ at lo
  simp only [stored, supplied, Reads.Values.mk.injEq] at same
  obtain ⟨x,y,a,b,c,d⟩ := same
  rw [← sat.groups]
  simp only [fragment, Arguments.emit, keyWords, impact, Program.groups,
    List.cons_append, List.nil_append, List.filterMap_cons, List.filterMap_nil,
    Operand.read, List.map_cons, List.map_nil, flag, bit, x,y,a,b,c,d]
  simp only [operations, Reads.ops, Reads.balanceRead, supplied, Reads.Values.keyFields,
    Reads.Values.balance, Arguments.keyOps, Arguments.echo, Registration.initialized,
    Registration.probe, Registration.loadKey, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, concreteGroups, ConfidentialTokenMintImpactGroups.push,
    ConfidentialTokenMintImpactGroups.indexFields, ConfidentialTokenMintImpactGroups.bytesFields,
    ← hi, ← lo]
  rfl

def successor (w : Assignment) := [w "%v239", w "%v240", w "%v241", w "%v242"]

/-- The two projections share one assignment. Read flags and record equalities
come from constraints, and the range checks rule out a wrapped debit. -/
theorem transcript {settlementStreams : InputStreams} {writes : List (List Scalar)}
    (sat : CircuitSatisfies hash fragment streams w observed)
    (settled : CircuitSatisfies hash Settlement.fragment settlementStreams w writes)
    (key : KeyAgreement w "accountId" account) :
    (operations w account ++ Settlement.ops (w "%input_oldSupply")
      (scalar ((w "%input_oldSupply").val - (w "%input_value").val)) account
      (successor w)).flatMap concreteGroups = observed ++ writes := by
  rw [List.flatMap_append, groups sat key, ← settled.groups]
  have total : w "%v252" = scalar ((w "%input_oldSupply").val - (w "%input_value").val) :=
    (Settlement.exact_debit settled).2.2
  obtain ⟨hi, lo⟩ := key
  change w high = _ at hi
  change w low = _ at lo
  rw [← total]
  simp only [Settlement.ops, List.flatMap_cons, List.flatMap_nil, concreteGroups,
    ConfidentialTokenMintImpactGroups.push, ConfidentialTokenMintImpactGroups.bytesFields,
    ← hi, ← lo]
  rfl

open ConfidentialTokenMintImpactMachine
open Settlement (Accounts Frame)

def prepare (w : Assignment) (account : List Nat) : EvalEnv :=
  Reads.inputs (w "%input_oldSupply").val (w "%input_value").val account (supplied w)
    ((w "%v239").val, (w "%v240").val) ((w "%v241").val, (w "%v242").val)

/-- The reconstructed operands run on precisely the matching entering records.
The entering supply and account identifier are bound independently. -/
theorem execute_iff {ctx : EvalContext} {r : Frame} {keys balances : Accounts}
    {settlementStreams : InputStreams} {writes : List (List Scalar)}
    (sat : CircuitSatisfies hash fragment streams w observed)
    (settled : CircuitSatisfies hash Settlement.fragment settlementStreams w writes)
    (modulus : ctx.modulus = Field.modulus) (root : r.keys = .map keys)
    (valid : byteKey account = Bool.true) (reads : List Cell) (final : Machine) :
    Reads.run ctx (prepare w account) (Settlement.start r balances (w "%input_oldSupply") reads) =
      some final ↔
      Reads.Ready r keys balances account (stored w).keyFields (stored w).balance ∧
      final = Settlement.start r (Settlement.replace balances account (successor w))
        (w "%v252") (Reads.trace reads account (stored w).keyFields (stored w).balance ++
          [.scalar (NativeState.field (w "%input_oldSupply"))]) := by
  have coord (x : Scalar) : scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have readsBound : Reads.Bound (prepare w account) Bool.true Bool.true (supplied w)
      (supplied w) := by constructor <;> rfl
  have writesBound : Settlement.Bindings (prepare w account) (w "%input_oldSupply").val
      (w "%input_value").val account (w "%v239") (w "%v240") (w "%v241") (w "%v242") := by
    refine ⟨rfl, rfl, rfl, valid, ?_, ?_, ?_, ?_⟩
    all_goals simp only [prepare, Reads.inputs, Settlement.operands, coord] <;> rfl
  obtain ⟨enough, bound, total⟩ := Settlement.exact_debit settled
  change w "%v252" = _ at total
  rw [(required sat).2.2, total]
  simpa only [coord, true_and, successor] using!
    (Reads.run_plan_iff (balances := balances) root reads final modulus bound enough
      readsBound writesBound)

/-- The public stream starts with the account limbs and argument coordinates.
The stored balance occurs again after the registered key. Supply comes last. -/
def publicTape (account : List Nat) (v : Reads.Values) (supply : Scalar) : List Scalar :=
  [scalar (NativeRelationJson.littleEndianValue (account.drop 31)),
   scalar (NativeRelationJson.littleEndianValue (account.take 31))] ++
  v.balance ++ [one, one] ++ v.keyFields ++ v.balance ++ [supply]

theorem public_inputs {settlementStreams : InputStreams} {writes : List (List Scalar)}
    (sat : CircuitSatisfies hash fragment streams w observed)
    (settled : CircuitSatisfies hash Settlement.fragment settlementStreams w writes)
    (key : KeyAgreement w "accountId" account) :
    streams.publicValues ++ settlementStreams.publicValues =
      publicTape account (supplied w) (w "%input_oldSupply") := by
  obtain ⟨flag, reg, same⟩ := required sat
  obtain ⟨hi, lo⟩ := key
  change w high = _ at hi
  change w low = _ at lo
  rw [← sat.publicInputs, ← settled.publicInputs]
  change [w high, w low] ++ (supplied w).balance ++ [w init, w regFlag] ++
    (stored w).keyFields ++ (stored w).balance ++ [w "%input_oldSupply"] = _
  rw [hi, lo, flag, reg, same]
  rfl

def checkRows (rows : Array Lean.Json) : Except String Unit := do
  unless rows.size == 516 do throw "unexpected direct burn length"
  let selected := rows.extract 0 4 ++ rows.extract 6 10 ++ rows.extract 450 460 ++
    rows.extract 462 503
  let expected ← NativeRelationJson.arrayField (NativeRelationJson.encode fragment) "instructions"
  unless selected == expected do throw "direct burn read projection differs"
  for i in [10:450] do
    let op ← NativeRelationJson.stringField rows[i]! "op"
    if op == "impact" || op == "public_input" then throw "unexpected public burn row"

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burn.zkir"
  let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let rows ← IO.ofExcept (NativeRelationJson.arrayField raw "instructions")
  IO.ofExcept (checkRows rows)
  let reject := fun (i : Nat) row => do
    if (checkRows (rows.set! i row)).isOk then
      throw (IO.userError s!"accepted modified burn read row {i}")
  for i in [:8] do
    reject (463 + 2*i) (rows[463 + 2*((i+1)%8)]!)
  reject 0 rows[2]!
  reject 10 rows[0]!
  reject 342 rows[478]!
  reject 495 (rows[495]!.setObjVal! "bit" (.str init))
  reject 502 rows[499]!
  IO.println "Direct burn read circuit verified 59 rows, 13 mutations rejected"

end OpenZeppelinPort.ConfidentialTokenBurn.ReadCircuit
