import proofs.ConfidentialTokenEscrowConservation

/-! The premises of `escrow_history_conservation` hold together for one context, and a
successful approval and delegated burn exist there. The group is addition modulo the
Jubjub scalar order. The hash is arithmetic. Neither describes the native curve or SHA-256. -/
namespace OpenZeppelinPort.ConfidentialTokenApprove.EscrowExample

open Noctium ConfidentialTokenMintSupply ConfidentialTokenTransferConservation
open ConfidentialTokenBurnFrom ConfidentialTokenEscrowMemo ConfidentialTokenTransferLedger
open ConfidentialTokenMintOracles (Laws)

abbrev order : Nat := Jubjub.scalarOrder

/-- The element `n` is the point `(n, 1)`, so `(0, 1)` is the identity. -/
def onCurve (p : Nat × Nat) : _root_.Bool := decide (p.1 < order) && p.2 == 1

def element (n : Nat) : Nat × Nat := (n % order, 1)

def oracle : JubjubOracle where
  pointValid p := if onCurve p then .ok () else .error "invalid point"
  fromCoordinates x y := if onCurve (x, y) then .ok (x, y) else .error "invalid point"
  mulGenerator n := .ok (element n)
  mul p n := .ok (element (n * p.1))
  add p q := .ok (element (p.1 + q.1))
  neg p := .ok (element (order - p.1 % order))

/-- The input as one number of 248 bits. -/
def number (input : List Nat) : Nat := input.foldl (fun n b => n * 257 + b + 1) 0 % 2 ^ 248

def digest (input : List Nat) : List Nat :=
  (List.range 32).map fun i => number input / 256 ^ i % 256

def context : EvalContext where
  modulus := Field.modulus
  poseidon2 _ _ _ := .error "unexpected Poseidon call"
  jubjub := oracle
  persistentHash32 input := .ok (digest input)

/-! ### The premises -/

private theorem positive : 0 < order := by decide

private theorem ok_iff {x y : Nat} {p : Nat × Nat} :
    context.jubjub.fromCoordinates x y = .ok p ↔ onCurve (x, y) = Bool.true ∧ p = (x, y) := by
  change (if onCurve (x, y) then Except.ok (x, y) else .error "invalid point") = .ok p ↔ _
  split
  · rename_i valid
    exact ⟨fun ok => ⟨valid, (Except.ok.inj ok).symm⟩, fun ok => by rw [ok.2]⟩
  · rename_i invalid
    exact ⟨nofun, fun ok => absurd ok.1 invalid⟩

private theorem valid_iff {p : Nat × Nat} :
    ConfidentialTokenMintNativeMeaning.ValidPoint context p ↔ p.1 < order ∧ p.2 = 1 := by
  have below : order < Field.modulus := by decide
  have shape : onCurve p = Bool.true ↔ p.1 < order ∧ p.2 = 1 := by simp [onCurve]
  change (_ ∧ _ ∧ (if onCurve p then Except.ok () else .error "invalid point") = .ok ()) ↔ _
  rw [← shape]
  constructor
  · rintro ⟨_, _, valid⟩
    split at valid
    · assumption
    · cases valid
  · intro valid
    have := shape.mp valid
    exact ⟨by omega, by omega, by rw [valid]; rfl⟩

def residue (n : Nat) : Fin order := ⟨n % order, Nat.mod_lt _ positive⟩

def group : MintGroup (Fin order) where
  zero := residue 0
  add a b := residue (a.val + b.val)
  neg a := residue (order - a.val)
  assoc a b c := Fin.ext (by simp [residue, Nat.add_assoc])
  comm a b := Fin.ext (by simp [residue, Nat.add_comm])
  add_zero a := Fin.ext (by simp [residue, Nat.mod_eq_of_lt a.isLt])
  add_neg a := Fin.ext (by
    simp only [residue, Nat.add_mod_mod, Nat.add_sub_cancel' (Nat.le_of_lt a.isLt), Nat.mod_self,
      Nat.zero_mod])

private theorem scaled (n : Nat) (a : Fin order) : group.scale n a = residue (n * a.val) := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [MintGroup.scale, ih]
    exact Fin.ext (by simp [group, residue, Nat.add_mul])

def model : TransferJubjubModel context (Fin order) where
  base := {
    group
    generator := residue 1
    point := fun p => residue p.1
    noShortPeriod := by
      intro n pos small same
      rw [scaled] at same
      have := congrArg Fin.val same
      change n * (1 % order) % order = 0 % order at this
      rw [Nat.mul_mod_mod, Nat.mul_one, Nat.mod_eq_of_lt small, Nat.zero_mod] at this
      exact Nat.ne_of_gt pos this
    coordinates := by
      intro x y p ok
      rw [(ok_iff.mp ok).2]
    generatorMul := by
      intro n p _ ok
      cases ok
      rw [scaled]
      exact Fin.ext (by simp [residue, element])
    pointMul := by
      intro p n q _ ok
      cases ok
      rw [scaled]
      exact Fin.ext (by simp [residue, element])
    pointAdd := by
      intro p q r ok
      cases ok
      exact Fin.ext (by simp [group, residue, element]) }
  pointNeg := by
    intro p q ok
    cases ok
    exact Fin.ext (by simp [group, residue, element])

theorem identity : model.base.point (0, 1) = model.base.group.zero := rfl

theorem laws : Laws context :=
  ⟨rfl, fun valid => ok_iff.mpr ⟨by simpa [onCurve] using valid_iff.mp valid, rfl⟩,
    fun ok => (ok_iff.mp ok).2⟩

theorem curve : MemoCurve model.base where
  mul _ _ := ⟨_, rfl, valid_iff.mpr ⟨Nat.mod_lt _ positive, rfl⟩⟩
  unique := by
    intro p q first second same
    obtain ⟨a, x⟩ := valid_iff.mp first
    obtain ⟨b, y⟩ := valid_iff.mp second
    have := congrArg Fin.val same
    change p.1 % order = q.1 % order at this
    rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at this
    exact Prod.ext this (x.trans y.symm)

/-! ### A ledger and two calls -/

def secret (n : Nat) : List Nat := List.replicate 32 n

def owner : List Nat := digest (secret 17)

def spender : List Nat := digest (secret 18)

/-- The encryption scalar that the source derives from a wallet secret. -/
def scalar (n : Nat) : Nat :=
  number ("ElGamal:secretToScalar".toList.map Char.toNat ++ List.replicate 10 0 ++ secret n)

def ownerKey : Nat × Nat := element (scalar 7)

def spenderKey : Nat × Nat := element (scalar 8)

def record (name : String) (points : List (Nat × Nat)) : LedgerValue :=
  .composite (.structure s!"OpenZeppelinPort.ConfidentialToken.{name}")
    (points.flatMap fun p => [.native p.1, .native p.2])

/-- An encryption of 12 to the owner. -/
def balance : (Nat × Nat) × (Nat × Nat) := (element 3, element (12 + 3 * scalar 7))

def state : LedgerState where
  cells := [("initialized", .bool Bool.true), ("totalSupply", .uint uint128Max 12)]
  trees := [
    ("encryptionKeys", .map [(.bytes 32 owner, record "JubjubKey" [ownerKey]),
      (.bytes 32 spender, record "JubjubKey" [spenderKey])]),
    ("balances", .map [(.bytes 32 owner, record "SpendableCiphertext" [balance.1, balance.2])]),
    ("escrow", .map []),
    ("escrowSpendEpochs", .map [])]

def point (p : Nat × Nat) : Value := .jubjubPoint p.1 p.2

def approval : EvalEnv := [
  ("accountId", .bytes 32 owner), ("spender", .bytes 32 spender), ("value", .uint uint128Max 5),
  ("spenderPk", point spenderKey), ("balanceC1", point balance.1), ("balanceC2", point balance.2),
  ("previousOwnerC1", point (0, 1)), ("previousOwnerC2", point (0, 1)),
  ("$helper8", .bytes 32 (secret 17)), ("$helper10", .bytes 32 (secret 7)),
  ("$helper20", .uint (2 ^ 248 - 1) 12), ("$helper25", .bytes 32 (secret 53))]

def approved : Except String (EvalEnv × LedgerState) := approveEntry.run context approval state

/-- The spender burns 2 of its allowance of 5. The approval returned the ciphertexts. -/
def spending (outputs : EvalEnv) : EvalEnv :=
  let returned (name : String) : Value :=
    match outputs.lookup s!"result.{name}X", outputs.lookup s!"result.{name}Y" with
    | some (.native x), some (.native y) => .jubjubPoint x y
    | _, _ => .jubjubPoint 0 1
  [("fromAddress", .bytes 32 owner), ("spenderId", .bytes 32 spender),
    ("value", .uint uint128Max 2), ("ownerPk", point ownerKey),
    ("spenderC1", returned "spenderCtC1"), ("spenderC2", returned "spenderCtC2"),
    ("ownerC1", returned "ownerCtC1"), ("ownerC2", returned "ownerCtC2"),
    ("spendEpoch", .uint (2 ^ 64 - 1) 1), ("$helper9", .bytes 32 (secret 18)),
    ("$helper11", .bytes 32 (secret 8)), ("$helper18", .uint (2 ^ 248 - 1) 5),
    ("$helper21", .bytes 32 (secret 54))]

def burned : Except String (EvalEnv × LedgerState) := do
  let (outputs, next) ← approved
  burnFromEntry.run context (spending outputs) next

theorem both_run : burned.isOk = Bool.true := by decide +kernel

/-- The conservation theorem applies to a history with a successful approval and burn. -/
theorem conserved : ∃ outputs next result final secret liquid,
    approveEntry.run context approval state = .ok (outputs, next) ∧
    burnFromEntry.run context (spending outputs) next = .ok (result, final) ∧
    final.cells.lookup "totalSupply" = some (.uint uint128Max 10) ∧
    EscrowAgreement model.base final owner spender secret 3 ∧
    LiquidAt model.base final owner secret liquid ∧ liquid + 3 + 2 = 12 := by
  have run := both_run
  unfold burned at run
  cases first : approved with
  | error _ => rw [first] at run; cases run
  | ok made =>
    obtain ⟨outputs, next⟩ := made
    rw [first] at run
    change (burnFromEntry.run context (spending outputs) next).isOk = Bool.true at run
    cases second : burnFromEntry.run context (spending outputs) next with
    | error _ => rw [second] at run; cases run
    | ok made =>
      obtain ⟨result, final⟩ := made
      obtain ⟨original, secret, total, _, _, history⟩ :=
        escrow_history_conservation model identity curve laws (state := state) (env := approval)
          (owner := owner) (spender := spender) (initialAmount := 5) (supply := 12)
          rfl (by decide) rfl rfl rfl first
      have total : original = 12 := (Value.uint.inj (Option.some.inj total)).2.symm
      obtain ⟨_, supply, agreement, _, liquid, stored, sum⟩ := history final (5 - 2) (0 + 2)
        (.burn .nil rfl rfl rfl second)
      exact ⟨outputs, next, result, final, secret, liquid, first, second, supply, agreement,
        stored, by omega⟩

end OpenZeppelinPort.ConfidentialTokenApprove.EscrowExample
