import proofs.SDKReceiptIdentity

/-! Public ScalarWitness receipts after strict decoding of the two JSON rows.
The driver supplies canonical hashes and heights. The local process binds
each worker and mode to its own disposable node before teardown. No host
label, attempt ID, session start or wall clock appears in the public pair.
This model assumes an authenticated ledger view. It proves no RPC, consensus,
hash, proof system, SDK implementation or process isolation property. -/
namespace Noctium.SDKDeploymentReceipt

open SDKReceiptIdentity SDKRecovery

structure Inclusion where
  event : String
  transaction : String
  address : String
  snapshot : Finality
  extrinsicHash : String
  extrinsicIndex : UInt32
  deriving DecidableEq

structure Row where
  included : Inclusion
  head : Head
  deriving DecidableEq

structure Pair where
  deployment : Row
  call : Row
  deriving DecidableEq

def project (r : Reply) (head : Head) (event hash : String) (index : UInt32) : Row :=
  ⟨⟨event, r.target.transaction, r.target.address, r.snapshot, hash, index⟩, head⟩

/-- A published SDK receipt supplies the target, inclusion and consistent head.
The event and extrinsic still require independent authentication. -/
theorem published_projection (t : Target) (o c : Native) (r : Reply)
    (issued : published t o c = some r) (event hash : String) (index : UInt32) :
    project r c.head event hash index =
      ⟨⟨event, t.transaction, t.address, o.status.receipt.snapshot, hash, index⟩, o.head⟩ ∧
    consistent o := by
  obtain ⟨ident, snapshot⟩ := published_identity t o c r issued
  obtain ⟨seen, _, _, head, _⟩ := (published_iff t o c r).mp issued
  exact ⟨by simp [project, ident, snapshot, head], seen.2⟩

theorem attempt_erased (r : Reply) (head : Head) (event hash attempt : String) (index : UInt32) :
    project { r with target := { r.target with attempt } } head event hash index =
      project r head event hash index := rfl

def deployedState := "affbcd6f2b192893bb0d5b777a01446dffdb097b48af27f5aa0f2539a9cbfd4e"
def calledState := "f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600"

abbrev Shape (r : Row) (event digest : String) : Prop :=
  r.included.event = event ∧ r.included.snapshot.stateHash = digest ∧
  0 < r.included.snapshot.height ∧ r.included.snapshot.height ≤ r.head.height ∧
  (r.included.snapshot.height = r.head.height ↔ r.included.snapshot.blockHash = r.head.blockHash)

abbrev Local (p : Pair) : Prop :=
  Shape p.deployment "Deploy" deployedState ∧ Shape p.call "Call" calledState ∧
  p.deployment.included.address = p.call.included.address ∧
  p.deployment.head.height < p.call.included.snapshot.height ∧
  p.deployment.included.transaction ≠ p.call.included.transaction ∧
  p.deployment.included.extrinsicHash ≠ p.call.included.extrinsicHash ∧
  p.deployment.included.snapshot.blockHash ≠ p.call.included.snapshot.blockHash ∧
  p.deployment.included.snapshot.blockHash ≠ p.call.head.blockHash ∧
  p.deployment.head.blockHash ≠ p.call.included.snapshot.blockHash ∧
  p.deployment.head.blockHash ≠ p.call.head.blockHash

/-- Trusted inputs on a pinned development chain. The finalized branch maps
heights to hashes. The independent native verifier supplies the unique successful
action for a transaction, including its exact indexed extrinsic and inclusion.
Cold reads return byte length and SHA-256 by contract address and block hash. -/
structure Node where
  tip : UInt64
  block : UInt64 → Option String
  verified : String → Option Inclusion
  cold : String → String → Option (Nat × String)

abbrev Reads (n : Node) (r : Row) (digest : String) : Prop :=
  n.cold r.included.address r.included.snapshot.blockHash = some (1482, digest) ∧
  n.cold r.included.address r.head.blockHash = some (1482, digest)

abbrev Authenticated (n : Node) (r : Row) : Prop :=
  n.verified r.included.transaction = some r.included ∧
  n.block r.included.snapshot.height = some r.included.snapshot.blockHash ∧
  n.block r.head.height = some r.head.blockHash ∧
  Reads n r r.included.snapshot.stateHash

abbrev Bound (n : Node) (p : Pair) : Prop :=
  p.call.head.height ≤ n.tip ∧ Authenticated n p.deployment ∧ Authenticated n p.call

def audit (n : Node) (p : Pair) : Bool := decide (Local p ∧ Bound n p)

theorem audit_iff (n : Node) (p : Pair) : audit n p = true ↔ Local p ∧ Bound n p :=
  decide_eq_true_iff

/-- The Deploy event comes from the verified transaction. Freshness relative
to a process launch additionally requires a trusted start bound. -/
theorem accepted_pair (n : Node) (p : Pair) (ok : audit n p = true) :
    p.deployment.included.event = "Deploy" ∧ p.call.included.event = "Call" ∧
    p.deployment.included.address = p.call.included.address ∧
    0 < p.deployment.included.snapshot.height ∧
    p.deployment.included.snapshot.height ≤ p.deployment.head.height ∧
    p.deployment.head.height < p.call.included.snapshot.height ∧
    p.call.included.snapshot.height ≤ p.call.head.height ∧ p.call.head.height ≤ n.tip ∧
    Reads n p.deployment deployedState ∧ Reads n p.call calledState := by
  obtain ⟨⟨d, c, addr, order, _⟩, tip, dep, call⟩ := (audit_iff n p).mp ok
  exact ⟨d.1, c.1, addr, d.2.2.1, d.2.2.2.1, order, c.2.2.2.1, tip,
    d.2.1 ▸ dep.2.2.2, c.2.1 ▸ call.2.2.2⟩

theorem after_start (n : Node) (p : Pair) (ok : audit n p = true) (start : UInt64)
    (fresh : start < p.deployment.included.snapshot.height) :
    start < p.deployment.head.height ∧ start < p.call.included.snapshot.height ∧
    start < p.call.head.height := by
  obtain ⟨⟨d, c, _, order, _⟩, _⟩ := (audit_iff n p).mp ok
  have hd := UInt64.lt_of_lt_of_le fresh d.2.2.2.1
  have hc := UInt64.lt_trans hd order
  exact ⟨hd, hc, UInt64.lt_of_lt_of_le hc c.2.2.2.1⟩

/-- Holding the transaction fixed rules out every mixed inclusion field,
including the event, address, state digest and indexed extrinsic. -/
theorem inclusion_fixed (n : Node) (r s : Row) (a : Authenticated n r) (b : Authenticated n s)
    (same : r.included.transaction = s.included.transaction) : r.included = s.included := by
  exact Option.some.inj (a.1.symm.trans ((congrArg n.verified same).trans b.1))

theorem head_fixed_at_height (n : Node) (r s : Row)
    (a : Authenticated n r) (b : Authenticated n s) (same : r.head.height = s.head.height) :
    r.head.blockHash = s.head.blockHash := by
  exact Option.some.inj (a.2.2.1.symm.trans ((congrArg n.block same).trans b.2.2.1))

/-- An authentic pair from another worker passes on this node exactly when
the same public observations hold here. The local fields alone never bind
a host. A different canonical head with the same cold state and valid order
also passes. The pair cannot prove which head the worker first observed. -/
theorem reassignment_iff (source other : Node) (p : Pair) (ok : audit source p = true) :
    audit other p = true ↔ Bound other p := by
  rw [audit_iff, and_iff_right ((audit_iff source p).mp ok).1]

theorem crossed_node_rejected (n : Node) (p : Pair)
    (missing : n.verified p.deployment.included.transaction = none ∨
      n.verified p.call.included.transaction = none) : audit n p = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, _, d, c⟩ := (audit_iff n p).mp ok
  rcases missing with absent | absent
  · cases absent.symm.trans d.1
  · cases absent.symm.trans c.1

/-- Fresh targets and proofs draw independent entropy. Distinct hashes are
a measured guard on the collected runs, never a consequence of randomness.
Neither addresses nor block heights need differ across isolated ledgers. -/
def keys (key : Inclusion → String) (p : Pair) : List String :=
  [key p.deployment.included, key p.call.included]

abbrev Unique (runs : List Pair) : Prop :=
  (runs.flatMap (keys Inclusion.transaction)).Nodup ∧
  (runs.flatMap (keys Inclusion.extrinsicHash)).Nodup

theorem distinct_runs (runs : List Pair) (ok : Unique runs) :
    runs.Pairwise (fun p q =>
      (∀ x ∈ keys Inclusion.transaction p, ∀ y ∈ keys Inclusion.transaction q, x ≠ y) ∧
      (∀ x ∈ keys Inclusion.extrinsicHash p, ∀ y ∈ keys Inclusion.extrinsicHash q, x ≠ y)) :=
  (List.pairwise_flatMap.mp ok.1).2.and (List.pairwise_flatMap.mp ok.2).2

theorem duplicate_rejected (runs : List Pair) (ok : Unique runs) : runs.Nodup := by
  apply (distinct_runs runs ok).imp
  intro p q separate eq
  subst q
  exact separate.1 _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) rfl

/-- A permutation of complete reports preserves both uniqueness checks.
Attribution to a particular host or mode needs the external worker binding. -/
theorem relabelling_invisible (runs other : List Pair) (swap : runs.Perm other) :
    Unique runs ↔ Unique other :=
  and_congr (swap.flatMap_right (keys Inclusion.transaction)).nodup_iff
    (swap.flatMap_right (keys Inclusion.extrinsicHash)).nodup_iff

def heights (p : Pair) : UInt64 × UInt64 :=
  (p.call.included.snapshot.height, p.call.head.height)

/-- The caller decodes exactly one pair per normal/dropped and Node/browser
slot, using the same fixed order for the separately retained call heights.
Offline validation has no access to the four live authorities. -/
abbrev Corpus (runs : List Pair) (heads : List (UInt64 × UInt64)) : Prop :=
  runs.length = 4 ∧ (∀ p ∈ runs, Local p) ∧ Unique runs ∧ runs.map heights = heads

/-- The retained audit detects a permutation exactly when some slot changes
its call inclusion or finalized height. Equal-height swaps escape offline. -/
theorem corpus_permutation_iff (runs other : List Pair) (heads : List (UInt64 × UInt64))
    (ok : Corpus runs heads) (swap : runs.Perm other) :
    Corpus other heads ↔ other.map heights = runs.map heights := by
  obtain ⟨size, valid, unique, rfl⟩ := ok
  exact ⟨fun checked => checked.2.2.2, fun aligned =>
    ⟨swap.length_eq.symm.trans size, fun p mem => valid p (swap.mem_iff.mpr mem),
      (relabelling_invisible runs other swap).mp unique, aligned⟩⟩

end Noctium.SDKDeploymentReceipt
