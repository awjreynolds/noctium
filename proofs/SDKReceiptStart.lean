import proofs.SDKDeploymentReceipt

/-! The fresh ScalarWitness audit joins two finalized node views to one
decoded public pair. The controller supplies the first view before launching
the worker and the second on the same disposable ledger after completion.
We assume canonical RPC decoding, authenticated node views and the verified
actions of SDKDeploymentReceipt. An equal block at the captured height does
not prove process identity, clock time, consensus or worker attribution. -/
namespace Noctium.SDKReceiptStart

open SDKDeploymentReceipt SDKReceiptIdentity

def genesis := "823383ec0302be8417cfcbcc62f21df08f4047bca37aaea89e3f54b550ebae1d"

abbrev Start (h : Head) : Prop := h.height = 0 ↔ h.blockHash = genesis

/-- The first read binds the reported start to the canonical finalized tip. -/
abbrev Captured (before : Node) (h : Head) : Prop :=
  before.block 0 = some genesis ∧ h.height = before.tip ∧
    before.block h.height = some h.blockHash ∧ Start h

def hashes (p : Pair) : List String :=
  [p.deployment.included.snapshot.blockHash, p.deployment.head.blockHash,
   p.call.included.snapshot.blockHash, p.call.head.blockHash]

/-- The offline fields exclude genesis and the starting block from every
inclusion and head. The bound is strict at deployment inclusion. -/
abbrev Window (h : Head) (p : Pair) : Prop :=
  Start h ∧ h.height < p.deployment.included.snapshot.height ∧
  h.blockHash ∉ hashes p ∧ genesis ∉ hashes p

/-- The later ledger view includes a second canonical lookup of the start
height. The node's tip is already decoded from the checked finalized head. -/
def fresh (before after : Node) (h : Head) (p : Pair) : Bool :=
  decide (Captured before h ∧ Window h p ∧ after.block 0 = some genesis ∧
    after.block h.height = some h.blockHash ∧ audit after p = true)

/-- Derive the lower bound from the captured tip, then use the authenticated
deployment/call order. In particular an already finalized deployment cannot
qualify by replacing its observation head with a later canonical head. -/
theorem fresh_window (before after : Node) (h : Head) (p : Pair)
    (ok : fresh before after h p = true) :
    before.block before.tip = some h.blockHash ∧
    after.block before.tip = some h.blockHash ∧
    before.tip < p.deployment.included.snapshot.height ∧
    before.tip < p.deployment.head.height ∧
    before.tip < p.call.included.snapshot.height ∧
    before.tip < p.call.head.height ∧ p.call.head.height ≤ after.tip := by
  obtain ⟨⟨_, tip, prior, _⟩, ⟨_, lower, _⟩, _, later, verified⟩ :=
    of_decide_eq_true ok
  obtain ⟨deploy, call, head⟩ := after_start after p verified h.height lower
  rw [← tip]
  exact ⟨prior, later, lower, deploy, call, head, ((audit_iff after p).mp verified).2.1⟩

/-- Reject any changed or missing starting lookup, even if the same pair
would pass an independent historical audit against the later ledger. -/
theorem crossed_start_rejected (before after : Node) (h : Head) (p : Pair)
    (changed : before.block before.tip ≠ after.block before.tip) :
    fresh before after h p = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨prior, later, _⟩ := fresh_window before after h p ok
  exact changed (prior.trans later.symm)

structure Slot where
  start : Head
  included : UInt64
  acknowledged : Option UInt64
  observed : UInt64

/-- Decode normal Node/browser, then dropped Node/browser in that order.
Each slot retains its own start. Only normal slots carry an acknowledgement. -/
abbrev Schedule (slots : List Slot) : Prop :=
  slots.map (fun s => s.acknowledged.isSome) = [true, true, false, false] ∧
    ∀ s ∈ slots, s.acknowledged.all (fun n => decide (s.included ≤ n ∧ n < s.observed))

abbrev Windows (runs : List Pair) (slots : List Slot) : Prop :=
  ∀ item ∈ runs.zip slots, Window item.2.start item.1

abbrev Offline (runs : List Pair) (slots : List Slot) : Prop :=
  Schedule slots ∧ Corpus runs (slots.map (fun s => (s.included, s.observed))) ∧
    Windows runs slots

/-- With the starts and host heights held fixed, the new offline checks
distinguish exactly those additional swaps which break a slot's window.
Shared genesis and equal heights can still leave reassignment invisible. -/
theorem offline_permutation_iff (runs other : List Pair) (slots : List Slot)
    (valid : Offline runs slots) (swap : runs.Perm other) :
    Offline other slots ↔ other.map heights = runs.map heights ∧ Windows other slots := by
  obtain ⟨schedule, corpus, _⟩ := valid
  exact ⟨fun accepted => ⟨(corpus_permutation_iff runs other _ corpus swap).mp accepted.2.1,
    accepted.2.2⟩, fun aligned => ⟨schedule,
    (corpus_permutation_iff runs other _ corpus swap).mpr aligned.1, aligned.2⟩⟩

end Noctium.SDKReceiptStart
