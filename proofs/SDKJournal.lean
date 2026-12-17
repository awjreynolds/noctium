import Std

/-! Atomic CAS for the development SDK stores. Each step concerns one namespace.
The store authenticates the accepted record and its digest before a fresh CAS.
The cache is indexed by attempt across namespaces. We assume digest binding,
atomic persistence and no receipt eviction. This model starts after decoding.
It makes no claim about a network receipt or cryptographic secrecy. -/
namespace Noctium.SDKJournal

structure Identity where
  attempt : String
  transaction : String
  base : String
  digest : String
  deriving DecidableEq, Repr

structure Receipt where
  identity : Identity
  revision : Nat
  committed : Bool
  deriving DecidableEq, Repr

structure Request where
  identity : Identity
  space : String
  /-- The durable record matches the request bytes and has full acceptance. -/
  accepted : Bool
  writes : List (String × String)
  deriving Repr

structure Store where
  revision : String → Nat
  cache : String → Option Receipt
  /-- Logical history of applied batches, including empty writes. -/
  applied : List (String × List (String × String))

structure Step where
  store : Store
  reply : Option Receipt
  appliedNow : Bool

def token (revision : Nat) := "r" ++ toString revision

def record (s : Store) (q : Request) (commit : Bool) : Step :=
  let rev := s.revision q.space + if commit then 1 else 0
  let receipt : Receipt := ⟨q.identity, rev, commit⟩
  let next : Store := {
    revision := if commit then fun k => if k = q.space then rev else s.revision k else s.revision
    cache := fun k => if k = q.identity.attempt then some receipt else s.cache k
    applied := if commit then (q.space, q.writes) :: s.applied else s.applied }
  ⟨next, some receipt, commit⟩

def exchange (s : Store) (q : Request) : Step :=
  match s.cache q.identity.attempt with
  | some old =>
    ⟨s, if old.identity = q.identity then some old else none, false⟩
  | none =>
    if !q.accepted then ⟨s, none, false⟩
    else if q.identity.base ≠ token (s.revision q.space) then record s q false
    else if s.revision q.space < 2^64 - 1 then record s q true
    else ⟨s, none, false⟩

def run (s : Store) (qs : List Request) :=
  qs.foldl (fun acc q => (exchange acc q).store) s

theorem fresh_write_iff (s : Store) (q : Request) :
    (exchange s q).appliedNow = true ↔
      s.cache q.identity.attempt = none ∧ q.accepted = true ∧
      q.identity.base = token (s.revision q.space) ∧ s.revision q.space < 2^64 - 1 := by
  unfold exchange
  split <;> simp_all [record] <;> (repeat' split) <;> simp_all

theorem retain {s : Store} {key : String} {r : Receipt}
    (seen : s.cache key = some r) (q : Request) :
    (exchange s q).store.cache key = some r := by
  unfold exchange
  split
  · exact seen
  · rename_i missing
    have ne : key ≠ q.identity.attempt := by
      intro h
      rw [h, missing] at seen
      contradiction
    (repeat' split) <;> simp [record, ne, seen]

theorem retain_all {s : Store} {key : String} {r : Receipt}
    (seen : s.cache key = some r) (qs : List Request) :
    (run s qs).cache key = some r := by
  induction qs generalizing s with
  | nil => exact seen
  | cons q qs ih => exact ih (retain seen q)

/-- Even a cached conflict is final. Duplicate requests do not inspect the
current revision. Crossing the transaction, base or digest produces no reply. -/
theorem delayed_retry {s : Store} {r : Receipt} (q : Request)
    (seen : s.cache q.identity.attempt = some r) (later : List Request) :
    exchange (run s later) q =
      ⟨run s later, if r.identity = q.identity then some r else none, false⟩ := by
  simp [exchange, retain_all seen later]

theorem stale_conflict (s : Store) (q : Request)
    (fresh : s.cache q.identity.attempt = none) (ok : q.accepted = true)
    (stale : q.identity.base ≠ token (s.revision q.space)) (later : List Request) :
    let next := (exchange s q).store
    next.revision = s.revision ∧ next.applied = s.applied ∧
    exchange (run next later) q =
      ⟨run next later, some ⟨q.identity, s.revision q.space, false⟩, false⟩ := by
  have eq : exchange s q = record s q false := by simp [exchange, fresh, ok, stale]
  rw [eq]
  refine ⟨rfl, rfl, ?_⟩
  have seen : (record s q false).store.cache q.identity.attempt =
      some ⟨q.identity, s.revision q.space, false⟩ := by simp [record]
  simpa using delayed_retry q seen later

theorem applied_once (s : Store) (q : Request)
    (success : (exchange s q).appliedNow = true) (later : List Request) :
    let next := (exchange s q).store
    next.applied = (q.space, q.writes) :: s.applied ∧
    next.revision q.space = s.revision q.space + 1 ∧
    exchange (run next later) q =
      ⟨run next later, some ⟨q.identity, s.revision q.space + 1, true⟩, false⟩ := by
  obtain ⟨fresh, ok, base, room⟩ := (fresh_write_iff s q).mp success
  have eq : exchange s q = record s q true := by simp [exchange, fresh, ok, base, room]
  rw [eq]
  refine ⟨rfl, ?_, ?_⟩
  · simp [record]
  · have seen : (record s q true).store.cache q.identity.attempt =
        some ⟨q.identity, s.revision q.space + 1, true⟩ := by simp [record]
    simpa using delayed_retry q seen later

/-- The observer sees refusal, conflict or commit and the returned revision.
The two runs need the same acceptance decisions, revision and cache match
pattern. They need not share a digest, attempt ID, write count or value. -/
def observe (step : Step) : Option (Bool × Nat) :=
  step.reply.map fun r => (r.committed, r.revision)

inductive Lookup where
  | fresh
  | crossed
  | known (committed : Bool) (revision : Nat)
  deriving DecidableEq

def lookup (s : Store) (q : Request) : Lookup :=
  match s.cache q.identity.attempt with
  | none => .fresh
  | some old => if old.identity = q.identity then .known old.committed old.revision else .crossed

def visible (found : Lookup) (accepted matchesBase : Bool) (rev : Nat) : Option (Bool × Nat) :=
  match found with
  | .crossed => none
  | .known committed revision => some (committed, revision)
  | .fresh =>
    if !accepted then none
    else if !matchesBase then some (false, rev)
    else if rev < 2^64 - 1 then some (true, rev + 1)
    else none

theorem observer_projection (s : Store) (q : Request) :
    observe (exchange s q) = visible (lookup s q) q.accepted
      (decide (q.identity.base = token (s.revision q.space))) (s.revision q.space) := by
  cases h : s.cache q.identity.attempt with
  | some old =>
    by_cases same : old.identity = q.identity <;> simp [exchange, h, lookup, same, observe, visible]
  | none =>
    cases accepted : q.accepted <;>
      by_cases base : q.identity.base = token (s.revision q.space) <;>
      by_cases room : s.revision q.space < 2^64 - 1 <;>
      simp [exchange, h, lookup, accepted, base, room, observe, visible, record]

theorem two_run (s t : Store) (q r : Request)
    (cache : lookup s q = lookup t r)
    (acceptance : q.accepted = r.accepted)
    (revision : s.revision q.space = t.revision r.space)
    (base : (q.identity.base = token (s.revision q.space)) ↔
      (r.identity.base = token (t.revision r.space))) :
    observe (exchange s q) = observe (exchange t r) := by
  rw [observer_projection, observer_projection, cache, acceptance]
  rw [revision] at base
  simp only [revision, base]

/-- The alternate run uses an injective renaming of opaque digests. This
preserves equality tests across retries without assuming equal private writes.
The operation schedule, acceptance, transaction, namespace and base stay fixed. -/
def renameIdentity (f : String → String) (i : Identity) : Identity :=
  {i with digest := f i.digest}

def renameReceipt (f : String → String) (r : Receipt) : Receipt :=
  {r with identity := renameIdentity f r.identity}

def aligned (f : String → String) (s t : Store) : Prop :=
  s.revision = t.revision ∧ ∀ k, t.cache k = (s.cache k).map (renameReceipt f)

def paired (f : String → String) (q r : Request) : Prop :=
  r.identity = renameIdentity f q.identity ∧ r.space = q.space ∧ r.accepted = q.accepted

private theorem same_identity (f : String → String) (inj : ∀ x y, f x = f y → x = y)
    (a b : Identity) : renameIdentity f a = renameIdentity f b ↔ a = b := by
  cases a
  cases b
  simp [renameIdentity]
  grind

private theorem record_aligned (f : String → String) (s t : Store) (q r : Request)
    (stores : aligned f s t) (requests : paired f q r) (commit : Bool) :
    aligned f (record s q commit).store (record t r commit).store := by
  obtain ⟨rev, cache⟩ := stores
  obtain ⟨ident, space, _⟩ := requests
  constructor
  · simp [record, rev, space]
  · intro k
    simp [record, cache, rev, space, ident, renameIdentity]
    split <;> rfl

theorem aligned_step (f : String → String) (inj : ∀ x y, f x = f y → x = y)
    (s t : Store) (q r : Request) (stores : aligned f s t) (requests : paired f q r) :
    observe (exchange s q) = observe (exchange t r) ∧
    aligned f (exchange s q).store (exchange t r).store := by
  have key : r.identity.attempt = q.identity.attempt := by rw [requests.1]; rfl
  have base : r.identity.base = q.identity.base := by rw [requests.1]; rfl
  have rev := stores.1
  have cache := stores.2 q.identity.attempt
  have space := requests.2.1
  have accepted := requests.2.2
  constructor
  · apply two_run
    · unfold lookup
      rw [key, cache]
      cases s.cache q.identity.attempt with
      | none => rfl
      | some old =>
        simp [requests.1, renameReceipt, same_identity f inj]
    · exact accepted.symm
    · rw [rev, space]
    · rw [base, rev, space]
  · unfold exchange
    rw [key, cache]
    cases s.cache q.identity.attempt with
    | some old => exact stores
    | none =>
      simp only [Option.map_none, accepted, base, rev, space]
      (repeat' split) <;> first | exact stores | exact record_aligned f s t q r stores requests _

def observations (s : Store) : List Request → List (Option (Bool × Nat))
  | [] => []
  | q :: qs => observe (exchange s q) :: observations (exchange s q).store qs

inductive PairedHistory (f : String → String) : List Request → List Request → Prop where
  | nil : PairedHistory f [] []
  | cons {q r qs rs} : paired f q r → PairedHistory f qs rs → PairedHistory f (q :: qs) (r :: rs)

theorem history_two_run (f : String → String) (inj : ∀ x y, f x = f y → x = y)
    (s t : Store) (qs rs : List Request) (stores : aligned f s t)
    (requests : PairedHistory f qs rs) :
    observations s qs = observations t rs ∧ aligned f (run s qs) (run t rs) := by
  induction requests generalizing s t with
  | nil => exact ⟨rfl, stores⟩
  | cons pair _ ih =>
    obtain ⟨head, next⟩ := aligned_step f inj _ _ _ _ stores pair
    obtain ⟨tail, last⟩ := ih _ _ next
    exact ⟨by simp only [observations, head, tail], last⟩

theorem crossed_rejected (s : Store) (q : Request) (old : Receipt)
    (cached : s.cache q.identity.attempt = some old)
    (crossed : old.identity ≠ q.identity) :
    exchange s q = ⟨s, none, false⟩ := by
  simp [exchange, cached, crossed]

theorem exhausted (s : Store) (q : Request)
    (fresh : s.cache q.identity.attempt = none) (ok : q.accepted = true)
    (base : q.identity.base = token (s.revision q.space))
    (full : s.revision q.space = 2^64 - 1) :
    exchange s q = ⟨s, none, false⟩ := by
  simp [exchange, fresh, ok, base, full]

theorem before_acceptance (s : Store) (q : Request)
    (fresh : s.cache q.identity.attempt = none) (early : q.accepted = false) :
    exchange s q = ⟨s, none, false⟩ := by
  simp [exchange, fresh, early]

/-- Exercise the same ordering as the directory and IndexedDB fixtures. -/
private def fixture (attempt base value : String) : Request :=
  ⟨⟨attempt, "tx", base, attempt⟩, "fixture", true, [("key", value)]⟩

private def empty : Store := ⟨fun _ => 0, fun _ => none, []⟩

example :
    let a := fixture "a" "r0" "first"
    let b := fixture "b" "r0" "stale"
    let c := fixture "c" "r1" "later"
    let s := run empty [a, b, c]
    observe (exchange s a) = some (true, 1) ∧
    observe (exchange s b) = some (false, 1) ∧
    observe (exchange s {b with identity := {b.identity with base := "r2"}}) = none ∧
    (run s [a, b]).revision "fixture" = 2 ∧
    (run s [a, b]).applied = [(c.space, c.writes), (a.space, a.writes)] := by
  decide

/-- A secret-dependent acceptance guard changes the observer. -/
example :
    let a := fixture "a" "r0" "value"
    observations empty [a] ≠ observations empty [{a with accepted := false}] := by
  decide

/-- Collapsing distinct digests turns a crossed request into a cached hit. -/
example :
    let a := fixture "a" "r0" "first"
    let b := {a with identity := {a.identity with digest := "different"}}
    observations empty [a, b] ≠ observations empty [a, a] := by
  decide

end Noctium.SDKJournal
