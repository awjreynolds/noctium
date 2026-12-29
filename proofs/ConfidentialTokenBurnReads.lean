import proofs.ConfidentialTokenBurnSettlement
import proofs.ConfidentialTokenBurnFromArguments

namespace OpenZeppelinPort.ConfidentialTokenBurn.Reads

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Scheduled Term plain decodeOperation decodeGuard)
open ConfidentialTokenBurnFrom
open ConfidentialTokenBurnFrom.NativeEscrow (start)
open Settlement (Frame Accounts)

def vector (r : Frame) (balances : Accounts) (old : Scalar) : Ledger :=
  r.keys :: .map balances :: r.pending :: r.memos :: r.epochs ::
    r.status :: .cell (.scalar (NativeState.sized 16 old)) :: r.tail

def balanceRead (account : List Nat) (before : List Scalar) : List Concrete :=
  [.scalar .dup, .indexPath 1 Bool.false [account], .popeqFields .spendable before]

def ops (account : List Nat) (pk before : List Scalar) :=
  Arguments.keyOps account ++ (before.flatMap Arguments.echo ++
    (Registration.initialized ++ (Registration.probe account ++
      (Registration.loadKey account pk ++ balanceRead account before))))

def trace (reads : List Cell) (account : List Nat) (pk before : List Scalar) :=
  (reads ++ [.bytes32 account]) ++ before.map (fun v => Cell.scalar (NativeState.field v)) ++
    [bitCell Bool.true, bitCell Bool.true, .record .jubjubKey pk, .record .spendable before]

structure Ready (r : Frame) (keys balances : Accounts)
    (account : List Nat) (pk before : List Scalar) : Prop where
  initialized : r.status = .cell (bitCell Bool.true)
  registered : keys.lookup account = some (.cell (.record .jubjubKey pk))
  stored : balances.lookup account = some (.cell (.record .spendable before))

variable {r : Frame} {keys balances : Accounts} {old : Scalar}
  {account : List Nat} {pk before : List Scalar}

theorem run_iff (root : r.keys = .map keys) (reads : List Cell) (final : Machine) :
    (ops account pk before).foldlM applyOp (start (vector r balances old) reads) = some final ↔
      Ready r keys balances account pk before ∧
      final = start (vector r balances old) (trace reads account pk before) := by
  let xs := vector r balances old
  have slot0 : xs[0]? = some (.map keys) := congrArg some root
  have slot1 : xs[1]? = some (.map balances) := rfl
  have slot5 : xs[5]? = some r.status := rfl
  have first : (Arguments.keyOps account).foldlM applyOp (start xs reads) =
      some (start xs (reads ++ [.bytes32 account])) := by
    simp [Arguments.keyOps, start, applyOp, expand, step, guard]
  change (ops account pk before).foldlM applyOp (start xs reads) = some final ↔ _
  rw [ops, List.foldlM_append, first, Option.bind_eq_bind, Option.bind_some,
    List.foldlM_append, Arguments.echoes, Option.bind_eq_bind, Option.bind_some,
    Registration.chain (Registration.init_iff xs _),
    Registration.chain (Registration.probe_iff slot0 account _),
    Registration.loadKey, Registration.chain (Registration.record_iff 0 .jubjubKey (by decide) slot0 account pk _),
    balanceRead, Registration.record_iff 1 .spendable (by decide) slot1, slot5]
  simp only [Option.some.injEq, List.append_assoc, List.cons_append, List.nil_append, trace]
  constructor
  · rintro ⟨init, _, reg, stored, done⟩
    exact ⟨⟨init, reg, stored⟩, done⟩
  · rintro ⟨h, done⟩
    exact ⟨h.initialized, by simp [h.registered], h.registered, h.stored, done⟩

theorem full_run_iff (root : r.keys = .map keys) (reads : List Cell) (final : Machine)
    (total : Scalar) (after : List Scalar) :
    (ops account pk before ++ Settlement.ops old total account after).foldlM applyOp
        (Settlement.start r balances old reads) = some final ↔
      Ready r keys balances account pk before ∧
      final = Settlement.start r (Settlement.replace balances account after) total
        (trace reads account pk before ++ [.scalar (NativeState.sized 16 old)]) := by
  rw [show Settlement.start r balances old reads = start (vector r balances old) reads from rfl,
    Registration.chain (run_iff (old := old) (balances := balances)
    (account := account) (pk := pk) (before := before) root reads)]
  change (_ ∧ (Settlement.ops old total account after).foldlM applyOp
    (Settlement.start r balances old (trace reads account pk before)) = some final) ↔ _
  rw [Settlement.execute, Option.some.injEq, eq_comm]

def names : List String := ["balanceC1X", "balanceC1Y", "balanceC2X", "balanceC2Y"]
def storedNames : List String :=
  ["oldBalance_c1x", "oldBalance_c1y", "oldBalance_c2x", "oldBalance_c2y"]

def checks : List Term :=
  [.eq (.ref "isInitialized") (.bool Bool.true), .eq (.ref "registered") (.bool Bool.true),
   .eq (.ref "senderKey_x") (.ref "result.keyX"), .eq (.ref "senderKey_y") (.ref "result.keyY")] ++
  (storedNames.zip names).map (fun p => .eq (.ref p.1) (.ref p.2))

def schedule : List Scheduled :=
  Arguments.keyPlan "accountId" ++
  names.flatMap (fun n => Arguments.fieldPlan (.ref n, "", "")) ++
  [plain .dup, plain (.index 5 Bool.false),
    plain (.popeq (.bytes 1) (.cast .native (.ref "isInitialized")))] ++
  Registration.memberPlan "accountId" "registered" ++ Registration.keyPlan "accountId" "senderKey" ++
  [plain .dup, plain (.indexPath 1 Bool.false [.ref "accountId"]),
   plain (.popeqFields .spendable (storedNames.map Term.ref))]

structure Values where
  kx : Scalar
  ky : Scalar
  a : Scalar
  b : Scalar
  c : Scalar
  d : Scalar
  deriving DecidableEq

def Values.keyFields (v : Values) := [v.kx, v.ky]
def Values.balance (v : Values) := [v.a, v.b, v.c, v.d]

structure Bound (env : EvalEnv) (init registered : _root_.Bool) (stored supplied : Values) : Prop where
  initialized : env.lookup "isInitialized" = some (.bool init)
  memberFlag : env.lookup "registered" = some (.bool registered)
  sx : env.lookup "senderKey_x" = some (.native stored.kx.val)
  sy : env.lookup "senderKey_y" = some (.native stored.ky.val)
  x : env.lookup "result.keyX" = some (.native supplied.kx.val)
  y : env.lookup "result.keyY" = some (.native supplied.ky.val)
  sa : env.lookup "oldBalance_c1x" = some (.native stored.a.val)
  sb : env.lookup "oldBalance_c1y" = some (.native stored.b.val)
  sc : env.lookup "oldBalance_c2x" = some (.native stored.c.val)
  sd : env.lookup "oldBalance_c2y" = some (.native stored.d.val)
  a : env.lookup "balanceC1X" = some (.native supplied.a.val)
  b : env.lookup "balanceC1Y" = some (.native supplied.b.val)
  c : env.lookup "balanceC2X" = some (.native supplied.c.val)
  d : env.lookup "balanceC2Y" = some (.native supplied.d.val)

variable {env : EvalEnv} {ctx : EvalContext} {stored supplied : Values}
  {init registered : _root_.Bool}

def passes (context : EvalContext) (args : EvalEnv) :=
  checks.all fun term => decide (evaluate context args term = some (.bool Bool.true))

open ImpactScalarPrimitives (scalarType? scalarNumber? nativeLiteral)

set_option maxHeartbeats 1000000 in
theorem guards_iff (modulus : ctx.modulus = Field.modulus)
    (h : Bound env init registered stored supplied) :
    passes ctx env = Bool.true ↔
      init = Bool.true ∧ registered = Bool.true ∧ stored = supplied := by
  have eq : ∀ x y : Scalar, x.val = y.val ↔ x = y := fun _ _ => ⟨Fin.ext, congrArg Fin.val⟩
  simp [passes, checks, names, storedNames, evaluate, h.initialized, h.memberFlag, h.sx, h.sy,
    h.x, h.y, h.sa, h.sb, h.sc, h.sd, h.a, h.b, h.c, h.d, valid, validated, ImpactScalarPrimitives.canonical, modulus,
    ImpactScalarPrimitives.equal, scalarType?, guard, eq,
    show (Ty.bool == Ty.bool) = Bool.true from rfl,
    show (Ty.native == Ty.native) = Bool.true from rfl]
  cases stored
  cases supplied
  simp

set_option maxHeartbeats 1000000 in
theorem instantiate_reads (modulus : ctx.modulus = Field.modulus)
    (h : Bound env Bool.true Bool.true stored stored)
    (keyInput : env.lookup "accountId" = some (.bytes 32 account))
    (validKey : byteKey account = Bool.true) :
    evaluateOperations ctx env schedule = some (ops account stored.keyFields stored.balance) := by
  have coord (n : Scalar) : scalar n.val = n := Fin.ext (Nat.mod_eq_of_lt n.isLt)
  have keyOk : (account.length == 32 && account.all (· < 256)) = Bool.true := validKey
  have ready : NativeState.boolean Bool.true = NativeState.sized 1 one := rfl
  have fits : (NativeState.sized 1 one).Fits := by decide
  simp [schedule, Arguments.keyPlan, Arguments.fieldPlan, names, storedNames, Registration.memberPlan,
    Registration.keyPlan, Registration.coords, plain, evaluateOperations, evaluateScheduled,
    instantiate, evaluate, fields, key, aligned, ConfidentialTokenMintImpactPlan.RecordKind.fields,
    h.initialized, h.memberFlag, h.sx, h.sy, h.sa, h.sb, h.sc, h.sd, h.a, h.b, h.c, h.d,
    keyInput, keyOk, valid, validated, ImpactScalarPrimitives.canonical, modulus, ImpactScalarPrimitives.cast,
    scalarNumber?, nativeLiteral, show 1 < Field.modulus by decide, coord, guard, ready, fits,
    ops, Arguments.keyOps, Arguments.echo, Registration.initialized, Registration.probe,
    Registration.loadKey, balanceRead, Values.keyFields, Values.balance]

def program := schedule ++ Settlement.suffix.map plain

private theorem append_ops (ctx : EvalContext) (env : EvalEnv) (xs ys : List Scheduled) :
    evaluateOperations ctx env (xs ++ ys) = (do
      let left ← evaluateOperations ctx env xs
      let right ← evaluateOperations ctx env ys
      return left ++ right) := by
  induction xs with
  | nil => simp [evaluateOperations]
  | cons x xs ih =>
    cases h : evaluateScheduled ctx env x <;> cases l : evaluateOperations ctx env xs <;>
      cases r : evaluateOperations ctx env ys <;> simp [evaluateOperations, ih, h, l, r]

private theorem unguarded (ctx : EvalContext) (env : EvalEnv)
    (xs : List ConfidentialTokenMintImpactPlan.Operation) :
    evaluateOperations ctx env (xs.map plain) = xs.mapM (instantiate ctx env) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : instantiate ctx env x <;> simp [evaluateOperations, ih, plain, evaluateScheduled, h]

theorem resolve {initial cost : Nat} {a b c d : Scalar}
    (modulus : ctx.modulus = Field.modulus)
    (bound : initial ≤ ConfidentialTokenMintSupply.uint128Max) (enough : cost ≤ initial)
    (readings : Bound env Bool.true Bool.true stored stored)
    (writes : Settlement.Bindings env initial cost account a b c d) :
    passes ctx env = Bool.true ∧ evaluateOperations ctx env program =
      some (ops account stored.keyFields stored.balance ++
        Settlement.ops (scalar initial) (scalar (initial - cost)) account [a,b,c,d]) := by
  have selected := instantiate_reads modulus readings writes.key writes.validKey
  have settled := Settlement.evaluate_suffix modulus bound enough writes
  refine ⟨(guards_iff modulus readings).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
  rw [program, append_ops, selected, unguarded, settled]
  rfl

def run (context : EvalContext) (args : EvalEnv) (m : Machine) : Option Machine := do
  guard (passes context args)
  let concrete ← evaluateOperations context args program
  concrete.foldlM applyOp m

/-- With a canonical, funded supply operand, acceptance of the entire
operation stream depends on the flags, the supplied versus stored key and
balance, and their actual presence in the two entering maps. -/
theorem run_plan_iff (root : r.keys = .map keys) (reads : List Cell) (final : Machine)
    {initial cost : Nat} {a b c d : Scalar}
    (modulus : ctx.modulus = Field.modulus)
    (bound : initial ≤ ConfidentialTokenMintSupply.uint128Max) (enough : cost ≤ initial)
    (readings : Bound env init registered stored supplied)
    (writes : Settlement.Bindings env initial cost account a b c d) :
    run ctx env (Settlement.start r balances (scalar initial) reads) = some final ↔
      init = Bool.true ∧ registered = Bool.true ∧ stored = supplied ∧
      Ready r keys balances account stored.keyFields stored.balance ∧
      final = Settlement.start r (Settlement.replace balances account [a,b,c,d])
        (scalar (initial - cost)) (trace reads account stored.keyFields stored.balance ++
          [.scalar (NativeState.sized 16 (scalar initial))]) := by
  by_cases good : passes ctx env = Bool.true
  · obtain ⟨rfl, rfl, rfl⟩ := (guards_iff modulus readings).mp good
    have combined := (resolve modulus bound enough readings writes).2
    unfold run
    rw [good, combined]
    simp only [true_and]
    exact full_run_iff (balances := balances) (old := scalar initial)
      (account := account) (pk := stored.keyFields) (before := stored.balance)
      root reads final (scalar (initial - cost)) [a,b,c,d]
  · have fail := mt (guards_iff modulus readings).mpr good
    have stopped : run ctx env (Settlement.start r balances (scalar initial) reads) = none := by
      unfold run
      rw [Bool.eq_false_iff.mpr good]
      rfl
    rw [stopped]
    exact ⟨(by intro impossible; cases impossible), fun h => (fail ⟨h.1,h.2.1,h.2.2.1⟩).elim⟩

def checkPlan (operations guards : Array Lean.Json) : Except String Unit := do
  unless (← operations.toList.mapM decodeOperation) == program do throw "direct burn operations differ"
  unless (← guards.toList.mapM decodeGuard) == checks do throw "direct burn guards differ"

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burn.impact.json"
  let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let rows ← IO.ofExcept (raw.getObjVal? "operations" >>= Lean.Json.getArr?)
  let guards ← IO.ofExcept (raw.getObjVal? "guards" >>= Lean.Json.getArr?)
  IO.ofExcept (checkPlan rows guards)
  for i in [:guards.size] do
    if (checkPlan rows (guards.set! i guards[(i+1)%guards.size]!)).isOk then
      throw (IO.userError s!"accepted changed direct burn guard {i}")
  for i in [:24] do
    if (checkPlan (rows.set! i rows[(i+1)%24]!) guards).isOk then
      throw (IO.userError s!"accepted changed direct burn read {i}")
  IO.println "Direct burn verified 34 operations, 8 guards, 32 mutations rejected"

open ConfidentialTokenMintSupply ConfidentialTokenTransferConservation ConfidentialTokenTransferLedger

open MintTrace ConfidentialTokenOutputFrame

theorem source_initialized {ctx : EvalContext} {env outputs : EvalEnv}
    {state next : LedgerState}
    (run : burnEntry.run ctx env state = .ok (outputs, next)) :
    state.cells.lookup "initialized" = some (.bool Bool.true) := by
  obtain ⟨values, finalEnv, _, effects⟩ := run_steps ctx env outputs state next run
  obtain ⟨_, noGuards, aligned, _⟩ := burn_operations
  rw [runEffectsWithGuardsAndEnv, aligned, noGuards] at effects
  have completed : runEffectsWithEnv ctx burnEntry.effects
      (values ++ env) (initial state) = .ok (finalEnv, next) := by
    repeat' first | exact effects | mint_peel_success effects
  rw [← List.take_append_drop 2 burnEntry.effects] at completed
  unfold runEffectsWithEnv at completed
  rw [List.foldlM_append] at completed
  obtain ⟨after, checked, _⟩ := bind_ok completed
  have checks : runEffectsWithEnv ctx (burnEntry.effects.take 2)
      (values ++ env) (initial state) = .ok after := checked
  have shape : burnEntry.effects.take 2 =
      [.readCell "initialized" "isInitialized" .bool,
       .require (.eq (.ref "isInitialized") (.bool Bool.true))] := by with_unfolding_all rfl
  rw [shape] at checks
  obtain ⟨_, _, readInit, rest⟩ := next_input checks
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

def inputs (initial cost : Nat) (id : List Nat) (v : Values) (p q : Nat × Nat) : EvalEnv :=
  Settlement.operands initial cost id p q ++
  [("isInitialized", .bool Bool.true), ("registered", .bool Bool.true),
   ("senderKey_x", .native v.kx.val), ("senderKey_y", .native v.ky.val),
   ("result.keyX", .native v.kx.val), ("result.keyY", .native v.ky.val),
   ("oldBalance_c1x", .native v.a.val), ("oldBalance_c1y", .native v.b.val),
   ("oldBalance_c2x", .native v.c.val), ("oldBalance_c2y", .native v.d.val),
   ("balanceC1X", .native v.a.val), ("balanceC1Y", .native v.b.val),
   ("balanceC2X", .native v.c.val), ("balanceC2Y", .native v.d.val)]

/-- Only entering records are related to the source. The successful burn
determines the new ciphertext, supply and all observed reads. -/
theorem source_run {G : Type} (model : TransferJubjubModel ctx G)
    {state next : LedgerState} {outputs : EvalEnv} {supply cost : Nat}
    (reads : List Cell) (modulus : ctx.modulus = Field.modulus)
    (keyInput : env.lookup "accountId" = some (.bytes 32 account))
    (validKey : byteKey account = Bool.true)
    (valueInput : env.lookup "value" = some (.uint uint128Max cost))
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    (encoded : Registration.Encoded state (vector r balances (scalar supply)) keys)
    (encodedBalance : ∀ p q : Nat × Nat,
      spendableAt state account = some (spendableCiphertext p.1 p.2 q.1 q.2) →
      balances.lookup account = some (.cell (.record .spendable (Settlement.coordinates p q))))
    (success : burnEntry.run ctx env state = .ok (outputs, next)) :
    ∃ initial secret key old1 old2 p q,
      let v : Values := ⟨scalar key.1, scalar key.2, scalar old1.1, scalar old1.2,
        scalar old2.1, scalar old2.2⟩
      cost ≤ initial ∧ cost ≤ supply ∧ ctx.jubjub.mulGenerator secret = .ok key ∧
      spendableAt state account = some (spendableCiphertext old1.1 old1.2 old2.1 old2.2) ∧
      spendableAt next account = some (spendableCiphertext p.1 p.2 q.1 q.2) ∧
      model.base.decrypt secret old1 old2 = model.base.encode initial ∧
      model.base.decrypt secret p q = model.base.encode (initial - cost) ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - cost)) ∧
      run ctx (inputs supply cost account v p q) (Settlement.start r balances (scalar supply) reads) =
        some (Settlement.start r (Settlement.replace balances account (Settlement.coordinates p q))
          (scalar (supply - cost)) (trace reads account v.keyFields v.balance ++
            [.scalar (NativeState.sized 16 (scalar supply))])) := by
  obtain ⟨initial, secret, key, old1, old2, p, q, _, _, funds, enough, _, derived,
    ⟨entries, root, found⟩, prior, written, before, after, decreased, _⟩ :=
    burn_debit_matches_supply model env outputs state next account supply cost modulus keyInput
      valueInput supplyCell bound success
  let v : Values := ⟨scalar key.1, scalar key.2, scalar old1.1, scalar old1.2,
    scalar old2.1, scalar old2.2⟩
  let args := inputs supply cost account v p q
  have h : Bound args Bool.true Bool.true v v := by constructor <;> rfl
  have w : Settlement.Bindings args supply cost account
      (scalar p.1) (scalar p.2) (scalar q.1) (scalar q.2) :=
    ⟨rfl, rfl, rfl, validKey, rfl, rfl, rfl, rfl⟩
  have rootKeys : r.keys = .map keys := Option.some.inj encoded.root
  have ready : Ready r keys balances account v.keyFields v.balance :=
    ⟨Option.some.inj (encoded.flag (source_initialized success)),
      (encoded.registered account key entries root found).2.2, encodedBalance old1 old2 prior⟩
  refine ⟨initial, secret, key, old1, old2, p, q, funds, enough, derived, prior, written,
    before, after, decreased, ?_⟩
  exact (run_plan_iff (balances := balances) rootKeys reads _ modulus bound enough h w).mpr
    ⟨rfl, rfl, rfl, ready, rfl⟩

end OpenZeppelinPort.ConfidentialTokenBurn.Reads
