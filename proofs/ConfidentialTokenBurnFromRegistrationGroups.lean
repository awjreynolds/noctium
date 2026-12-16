import proofs.ConfidentialTokenBurnFromRegistration
import proofs.ConfidentialTokenBurnFromOwnerKey

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Registration

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactGroups (concreteGroups)
open NativeEscrow (Entries start KeyAgreement)
open ConfidentialTokenMintSupply MintTrace ConfidentialTokenOutputFrame

def inputs (full : InputStreams) : InputStreams :=
  ⟨(full.publicValues.drop 15).take 7, []⟩

def spenderValues (w : Assignment) := [w "%v264", w "%v265"]
def ownerValues (w : Assignment) := [w "%v1", w "%v2"]

variable {full streams : InputStreams} {w : Assignment} {hash : Hash}
  {observed : List (List Scalar)} {owner spender : List Nat}

theorem bind_inputs (bound : Streams.Bound full w)
    (checks : Streams.Checks hash fragment w observed) :
    CircuitSatisfies hash fragment (inputs full) w observed := by
  apply checks.bind
  simp only [Streams.Matches, inputs, bound.publicInputs]
  exact ⟨rfl, rfl⟩

theorem required (sat : CircuitSatisfies hash fragment streams w observed) :
    w initFlag = one ∧ w ownerFlag = one ∧ w spenderFlag = one ∧
    w sx = w "%v264" ∧ w sy = w "%v265" ∧ w ox = w "%v1" ∧ w oy = w "%v2" := by
  have eq (a : String) (b : Operand) (out : String)
      (test : Instruction.testEq (.reference a) b out ∈ fragment.instructions)
      (check : Instruction.assert (.reference out) ∈ fragment.instructions) :
      w a = b.read w :=
    test_eq_assert_sound _ _ (w out) (sat.instructions _ test) (sat.instructions _ check)
  exact ⟨eq initFlag (imm 1) "%v277" (by simp [fragment]) (by simp [fragment]),
    eq ownerFlag (imm 1) "%v278" (by simp [fragment]) (by simp [fragment]),
    eq spenderFlag (imm 1) "%v279" (by simp [fragment]) (by simp [fragment]),
    eq sx (.reference "%v264") "%v280" (by simp [fragment]) (by simp [fragment]),
    eq sy (.reference "%v265") "%v281" (by simp [fragment]) (by simp [fragment]),
    eq ox (.reference "%v1") "%v282" (by simp [fragment]) (by simp [fragment]),
    eq oy (.reference "%v2") "%v283" (by simp [fragment]) (by simp [fragment])⟩

theorem groups (sat : CircuitSatisfies hash fragment streams w observed)
    (ownerWire : KeyAgreement w "fromAddress" owner)
    (spenderWire : KeyAgreement w "spenderId" spender) :
    (ops owner spender (spenderValues w) (ownerValues w)).flatMap concreteGroups = observed := by
  obtain ⟨flag, ownerAt, spenderAt, a, b, c, d⟩ := required sat
  have selected (name dst : String) (yes : w name = one)
      (h : Instruction.select (.reference name) (imm 1) (imm 0) dst ∈ fragment.instructions) :
      w dst = one := by
    have val : w dst = (if w name = one then one else zero) := (sat.instructions _ h).2
    simpa [yes] using val
  have o := selected ownerFlag "%v295" ownerAt (by simp [fragment])
  have s := selected spenderFlag "%v296" spenderAt (by simp [fragment])
  obtain ⟨oh, ol⟩ := ownerWire
  obtain ⟨sh, sl⟩ := spenderWire
  change w "%input__noctium_bytes32_fromAddress_high" = _ at oh
  change w "%input__noctium_bytes32_fromAddress_low31" = _ at ol
  change w "%input__noctium_bytes32_spenderId_high" = _ at sh
  change w "%input__noctium_bytes32_spenderId_low31" = _ at sl
  rw [← sat.groups]
  simp only [ops, initialized, probe, loadKey, List.cons_append, List.nil_append,
    List.flatMap_cons, List.flatMap_nil, concreteGroups, ConfidentialTokenMintImpactGroups.indexFields,
    ConfidentialTokenMintImpactGroups.push, ConfidentialTokenMintImpactGroups.bytesFields,
    ← oh, ← ol, ← sh, ← sl]
  simp only [fragment, Program.groups, List.filterMap_cons, List.filterMap_nil,
    List.cons_append, List.nil_append, Operand.read, List.map_cons, List.map_nil,
    flag, o, s, a, b, c, d]
  rfl

theorem source_initialized {ctx : EvalContext} {env outputs : EvalEnv}
    {state next : LedgerState}
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    state.cells.lookup "initialized" = some (.bool Bool.true) := by
  obtain ⟨values, _, after, circuit, _, checks⟩ :=
    read_checks_from_run 2 (by with_unfolding_all rfl) ctx env outputs state next run
  have shape : burnFromEntry.effects.take 2 =
      [.readCell "initialized" "isInitialized" .bool,
       .require (.eq (.ref "isInitialized") (.bool Bool.true))] := by with_unfolding_all rfl
  rw [shape] at checks
  obtain ⟨_, _, readInit, rest⟩ := next_input (by simp [Effect.writeTarget]) checks
  obtain ⟨accepted, _⟩ := require_input rest
  simp only [runEffectWithEnv, bind_pure_comp] at readInit
  repeat' first | contradiction | mint_peel_success readInit | split at readInit
  rename_i raw stored _ value typed _ _
  change state.cells.lookup "initialized" = some raw at stored
  rw [stored]
  cases raw <;> simp [Value.as] at typed
  rw [typed]
  cases value
  · simp only [Expr.eval, List.lookup_cons_self, Value.pack, Value.as] at accepted
    change Except.ok Bool.false = (Except.ok Bool.true : Except String _root_.Bool) at accepted
    contradiction
  · rfl

def encodedKey (point : Nat × Nat) := [scalar point.1, scalar point.2]

/-- Local representation of the initialized cell and registered keys.
Canonical coordinates rule out aliases modulo the native field. -/
structure Encoded (state : LedgerState) (xs : Ledger) (keys : Entries) : Prop where
  root : xs[0]? = some (.map keys)
  flag : state.cells.lookup "initialized" = some (.bool Bool.true) →
    xs[5]? = some (.cell (fieldCell 1))
  registered : ∀ id (point : Nat × Nat) entries,
    state.trees.lookup "encryptionKeys" = some (.map entries) →
    entries.lookup (.bytes 32 id) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
      [.native point.1, .native point.2]) →
    point.1 < Field.modulus ∧ point.2 < Field.modulus ∧
    keys.lookup id = some (.cell (.record .jubjubKey (encodedKey point)))

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {xs : Ledger} {keys : Entries} {ownerKey : Nat × Nat}

theorem source_keys
    (fromKey : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderKey : env.lookup "spenderId" = some (.bytes 32 spender))
    (pk : env.lookup "ownerPk" = some (.jubjubPoint ownerKey.1 ownerKey.2))
    (source : burnFromEntry.run ctx env state = .ok (outputs, next))
    (encoded : Encoded state xs keys) :
    ∃ sk : Nat × Nat, outputs.lookup "result.spenderKeyX" = some (.native sk.1) ∧
      outputs.lookup "result.spenderKeyY" = some (.native sk.2) ∧
      xs[5]? = some (.cell (fieldCell 1)) ∧
      keys.lookup spender = some (.cell (.record .jubjubKey (encodedKey sk))) ∧
      keys.lookup owner = some (.cell (.record .jubjubKey (encodedKey ownerKey))) ∧
      sk.1 < Field.modulus ∧ sk.2 < Field.modulus ∧
      ownerKey.1 < Field.modulus ∧ ownerKey.2 < Field.modulus := by
  obtain ⟨sk, x, y, es, sRoot, s⟩ :=
    burnFrom_registered_spender_key ctx env outputs state next spender spenderKey source
  obtain ⟨eo, oRoot, o⟩ :=
    burnFrom_registered_owner_key ctx env outputs state next owner ownerKey fromKey pk source
  obtain ⟨a, b, ks⟩ := encoded.registered spender sk es sRoot s
  obtain ⟨c, d, ko⟩ := encoded.registered owner ownerKey eo oRoot o
  exact ⟨sk, x, y, encoded.flag (source_initialized source), ks, ko, a, b, c, d⟩

theorem source_iff
    (fromKey : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderKey : env.lookup "spenderId" = some (.bytes 32 spender))
    (pk : env.lookup "ownerPk" = some (.jubjubPoint ownerKey.1 ownerKey.2))
    (source : burnFromEntry.run ctx env state = .ok (outputs, next))
    (encoded : Encoded state xs keys) (w : Assignment) (reads : List Cell) :
    ∃ sk : Nat × Nat, outputs.lookup "result.spenderKeyX" = some (.native sk.1) ∧
      outputs.lookup "result.spenderKeyY" = some (.native sk.2) ∧
      ∀ final, (ops owner spender (spenderValues w) (ownerValues w)).foldlM applyOp
        (start xs reads) = some final ↔
        ((w "%v264").val, (w "%v265").val) = sk ∧
        ((w "%v1").val, (w "%v2").val) = ownerKey ∧
        final = start xs (trace reads (spenderValues w) (ownerValues w)) := by
  obtain ⟨sk, x, y, init, ks, ko, a, b, c, d⟩ :=
    source_keys fromKey spenderKey pk source encoded
  refine ⟨sk, x, y, fun final => ?_⟩
  rw [run_iff encoded.root, ks, ko]
  simp only [init, true_and, Option.some.injEq, Node.cell.injEq, Cell.record.injEq,
    encodedKey, spenderValues, ownerValues, List.cons.injEq, and_true, Prod.ext_iff,
    Fin.ext_iff, scalar_no_wrap _ a, scalar_no_wrap _ b, scalar_no_wrap _ c, scalar_no_wrap _ d]
  simp [eq_comm]

/-- Prefix rule for any continuation, including the escrow and counter
updates. The public input slice has the same order as the stored keys. -/
theorem checked {impact : EvalEnv}
    (fromKey : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderKey : env.lookup "spenderId" = some (.bytes 32 spender))
    (pk : env.lookup "ownerPk" = some (.jubjubPoint ownerKey.1 ownerKey.2))
    (source : burnFromEntry.run ctx env state = .ok (outputs, next))
    (encoded : Encoded state xs keys)
    (bound : Streams.Bound full w) (checks : Streams.Checks hash fragment w observed)
    (ownerWire : KeyAgreement w "fromAddress" owner)
    (spenderWire : KeyAgreement w "spenderId" spender)
    (fromAt : evaluate ctx impact (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderAt : evaluate ctx impact (.ref "spenderId") = some (.bytes 32 spender))
    (flag : evaluate ctx impact (.cast .native (.ref "isInitialized")) = some (.native 1))
    (o : evaluate ctx impact (.ref "ownerRegistered") = some (.bool Bool.true))
    (s : evaluate ctx impact (.ref "spenderRegistered") = some (.bool Bool.true))
    (storedS : fields ctx impact .jubjubKey (coords "storedSpenderKey") = some [w sx, w sy])
    (storedO : fields ctx impact .jubjubKey (coords "storedOwnerKey") = some [w ox, w oy])
    (reads : List Cell) :
    ∃ prefixOps, ∃ sk : Nat × Nat,
      evaluateOperations ctx impact schedule = some prefixOps ∧
      prefixOps.flatMap concreteGroups = observed ∧
      (inputs full).publicValues = [one, one, one] ++ spenderValues w ++ ownerValues w ∧
      outputs.lookup "result.spenderKeyX" = some (.native sk.1) ∧
      outputs.lookup "result.spenderKeyY" = some (.native sk.2) ∧
      ∀ (tail : List Concrete) final,
        (prefixOps ++ tail).foldlM applyOp (start xs reads) = some final ↔
        ((w "%v264").val, (w "%v265").val) = sk ∧
        ((w "%v1").val, (w "%v2").val) = ownerKey ∧
        tail.foldlM applyOp (start xs (trace reads (spenderValues w) (ownerValues w))) = some final := by
  have sat := bind_inputs bound checks
  obtain ⟨i, u, v, a, b, c, d⟩ := required sat
  rw [a, b] at storedS
  rw [c, d] at storedO
  obtain ⟨sk, x, y, exec⟩ := source_iff fromKey spenderKey pk source encoded w reads
  refine ⟨_, sk, evaluate_reads fromAt spenderAt flag o s storedS storedO,
    groups sat ownerWire spenderWire, ?_, x, y, ?_⟩
  · rw [← sat.publicInputs]
    change [w initFlag, w ownerFlag, w spenderFlag, w sx, w sy, w ox, w oy] = _
    rw [i, u, v, a, b, c, d]
    rfl
  · intro tail final
    rw [List.foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨middle, first, rest⟩
      obtain ⟨ks, ko, rfl⟩ := (exec middle).mp first
      exact ⟨ks, ko, rest⟩
    · rintro ⟨ks, ko, rest⟩
      exact ⟨_, (exec _).mpr ⟨ks, ko, rfl⟩, rest⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Registration
