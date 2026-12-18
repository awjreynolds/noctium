import proofs.SDKPersistenceDriver

/-! Fresh clients for the same signed transaction have all received the initial
journal acknowledgement, possibly on retry. They present the same revision
and Submitted bytes to a serialized journal. Delivery describes the response
to an accepted write. A refusal cannot be converted into a successful reply.
Explicit recovery from a newly loaded revision is outside this schedule. -/
namespace Noctium.SDKPersistence.SubmissionRace

open Driver

structure Client where
  retried : Bool
  delivery : Reply

def trace (c : Client) (barrier : Reply) : Trace :=
  run .submit (if c.retried then .missing else .ok) .ok barrier

def compete (expected : Nat) (bytes : Bytes) (store : Entry) :
    List Client → Entry × List Trace
  | [] => (store, [])
  | c :: rest =>
    let decision := persistSubmitted true store (some expected) bytes
    let next := match decision with
      | .written entry => entry
      | _ => store
    let reply := match decision with
      | .refused => Reply.stale
      | _ => c.delivery
    let later := compete expected bytes next rest
    (later.1, trace c reply :: later.2)

def observed (retried handed : Bool) : Trace :=
  ⟨if retried then .automatic else .none, if handed then .handoff else .submittedError⟩

theorem trace_exact (c : Client) (reply : Reply) :
    trace c reply = observed c.retried (decide (reply = .ok)) := by
  cases c with
  | mk retried delivery => cases retried <;> cases reply <;> rfl

/-- After the first advance, no stale client writes or reaches the chain.
This also holds for a different proposed payload. -/
theorem stale_tail (expected : Nat) (bytes : Bytes) (store : Entry)
    (stale : expected ≠ store.revision) (rest : List Client) :
    compete expected bytes store rest =
      (store, rest.map (fun c => observed c.retried false)) := by
  have refused : persistSubmitted true store (some expected) bytes = .refused := by
    simp [persistSubmitted, stale, persist]
  induction rest with
  | nil => rfl
  | cons c cs ih => simp [compete, refused, ih, trace_exact]

/-- The first durable transition wins even when its response is lost.
Only successful delivery to that client allows a handoff. -/
theorem race (old : Entry) (bytes : Bytes) (changed : bytes ≠ old.bytes)
    (room : old.revision < maxRevision) (first : Client) (rest : List Client) :
    compete old.revision bytes old (first :: rest) =
      (⟨old.revision + 1, bytes⟩, observed first.retried (decide (first.delivery = .ok)) ::
        rest.map (fun c => observed c.retried false)) := by
  have wrote := (submitted_race old bytes changed room).1
  rw [compete, wrote]
  have later := stale_tail old.revision bytes ⟨old.revision + 1, bytes⟩ (by simp) rest
  simp only [later, trace_exact]

/-- The driver observer learns the retry flags in order and whether the
winning acknowledgement succeeded. It sees neither payload nor revision. -/
private theorem same_observation (a b : Entry) (x y : Bytes) (cx : x ≠ a.bytes) (cy : y ≠ b.bytes)
    (ra : a.revision < maxRevision) (rb : b.revision < maxRevision)
    (p q : Client) (ps qs : List Client)
    (winner : p.retried = q.retried) (delivery : p.delivery = .ok ↔ q.delivery = .ok)
    (tails : ps.map Client.retried = qs.map Client.retried) :
    (compete a.revision x a (p :: ps)).2 = (compete b.revision y b (q :: qs)).2 := by
  rw [race a x cx ra, race b y cy rb]
  have flags := congrArg (List.map (fun flag => observed flag false)) tails
  simp only [List.map_map, Function.comp_def] at flags
  simp [winner, delivery, flags]

theorem two_run_iff (a b : Entry) (x y : Bytes) (cx : x ≠ a.bytes) (cy : y ≠ b.bytes)
    (ra : a.revision < maxRevision) (rb : b.revision < maxRevision)
    (p q : Client) (ps qs : List Client) :
    (compete a.revision x a (p :: ps)).2 = (compete b.revision y b (q :: qs)).2 ↔
      p.retried = q.retried ∧ (p.delivery = .ok ↔ q.delivery = .ok) ∧
        ps.map Client.retried = qs.map Client.retried := by
  constructor
  · rw [race a x cx ra, race b y cy rb]
    simp only [List.cons.injEq]
    rintro ⟨head, tail⟩
    have flags := congrArg (List.map (fun t : Trace => decide (t.retry = .automatic))) tail
    have decode (r h : Bool) : decide ((observed r h).retry = .automatic) = r := by
      cases r <;> rfl
    have first := congrArg (fun t : Trace => decide (t.retry = .automatic)) head
    have delivered := congrArg (fun t : Trace => t.stop = .handoff) head
    simp only [List.map_map, Function.comp_def, decode] at flags first
    refine ⟨first, ?_, flags⟩
    simpa [observed] using delivered
  · rintro ⟨winner, delivery, tails⟩
    exact same_observation a b x y cx cy ra rb p q ps qs winner delivery tails

end Noctium.SDKPersistence.SubmissionRace
