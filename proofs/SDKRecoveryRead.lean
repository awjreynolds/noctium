import proofs.SDKRecovery

/-!
A single synchronous recovery-transport read with reentrant recovery callbacks.
The initial sample represents authorization admission. A schedule gives the
recovery actions during the initial signal check, each provider call, and each
cell decode. A newer start invalidates the admitted read even if recovery
later restores the same pin. Cell data, provider exceptions, cancellation
and JavaScript evaluation order inside each boundary are outside this model.
-/
namespace Noctium.SDKRecoveryRead
open SDKRecovery

inductive RecoveryAction where
  | begin
  | settle (token : Nat) (cancelled : Bool) (reply : Reply)

def step (target : Target) (s : Session) : RecoveryAction → Session
  | .begin => start s
  | .settle token cancelled reply => (finish target s token cancelled reply).1

def advance (target : Target) (s : Session) (actions : List RecoveryAction) : Session :=
  actions.foldl (step target) s

structure Admission where
  generation : Nat
  pin : Finality

def authorized (s : Session) (read : Admission) : Bool :=
  s.latest == read.generation && readPin s == some read.pin

structure Cell where
  name : String
  provider : List RecoveryAction := []
  decode : List RecoveryAction := []

inductive Observation where
  | dispatch (name : String) (pin : Finality)
  | decode (name : String)
  | unavailable
  | release
  deriving DecidableEq

def guardedRead (target : Target) (read : Admission) (s : Session) :
    List Cell → List Observation
  | [] => if authorized s read then [.release] else [.unavailable]
  | cell :: rest =>
    if authorized s read then
      let afterProvider := advance target s cell.provider
      .dispatch cell.name read.pin ::
        if authorized afterProvider read then
          .decode cell.name ::
            guardedRead target read (advance target afterProvider cell.decode) rest
        else [.unavailable]
    else [.unavailable]

def run (target : Target) (initial : Session) (before : List RecoveryAction) (cells : List Cell) :
    List Observation :=
  match readPin initial with
  | none => [.unavailable]
  | some pin => guardedRead target ⟨initial.latest, pin⟩ (advance target initial before) cells

theorem step_latest (target : Target) (s : Session) (action : RecoveryAction) :
    (step target s action).latest =
      s.latest + (match action with | .begin => 1 | .settle .. => 0) := by
  cases action with
  | begin => rfl
  | settle token cancelled reply =>
    simp only [step, finish, Nat.add_zero]
    repeat' split
    all_goals rfl

def starts : List RecoveryAction → Nat
  | [] => 0
  | .begin :: rest => starts rest + 1
  | .settle .. :: rest => starts rest

theorem latest_counts_starts (target : Target) (s : Session) (actions : List RecoveryAction) :
    (advance target s actions).latest = s.latest + starts actions := by
  induction actions generalizing s with
  | nil => rfl
  | cons action rest ih =>
    change (advance target (step target s action) rest).latest = _
    rw [ih, step_latest]
    cases action <;> simp [starts] <;> omega

theorem revoked_after_start (target : Target) (read : Admission) (s : Session)
    (actions : List RecoveryAction) (admitted : read.generation ≤ s.latest)
    (competing : 0 < starts actions) :
    authorized (advance target s actions) read = false := by
  have changed : (advance target s actions).latest ≠ read.generation := by
    rw [latest_counts_starts]
    omega
  simp [authorized, changed]

theorem blocked_after_start (target : Target) (read : Admission) (s : Session)
    (actions : List RecoveryAction) (cells : List Cell)
    (admitted : read.generation ≤ s.latest) (competing : 0 < starts actions) :
    guardedRead target read (advance target s actions) cells = [.unavailable] := by
  cases cells <;> simp [guardedRead, revoked_after_start target read s actions admitted competing]

theorem start_before_dispatch (target : Target) (s : Session)
    (before : List RecoveryAction) (cells : List Cell) (competing : 0 < starts before) :
    run target s before cells = [.unavailable] := by
  cases h : readPin s with
  | none => simp [run, h]
  | some pin =>
    simpa [run, h] using
      blocked_after_start target ⟨s.latest, pin⟩ s before cells (Nat.le_refl _) competing

theorem start_in_provider (target : Target) (read : Admission) (s : Session)
    (cell : Cell) (rest : List Cell) (admitted : authorized s read = true)
    (competing : 0 < starts cell.provider) :
    guardedRead target read s (cell :: rest) = [.dispatch cell.name read.pin, .unavailable] := by
  have h : s.latest = read.generation := by simp [authorized] at admitted; exact admitted.1
  simp [guardedRead, admitted, revoked_after_start target read s cell.provider (by omega) competing]

theorem start_in_decode (target : Target) (read : Admission) (s : Session)
    (cell : Cell) (rest : List Cell) (admitted : authorized s read = true)
    (afterProvider : authorized (advance target s cell.provider) read = true)
    (competing : 0 < starts cell.decode) :
    guardedRead target read s (cell :: rest) =
      [.dispatch cell.name read.pin, .decode cell.name, .unavailable] := by
  have h : (advance target s cell.provider).latest = read.generation := by
    simp [authorized] at afterProvider
    exact afterProvider.1
  simp [guardedRead, admitted, afterProvider,
    blocked_after_start target read (advance target s cell.provider) cell.decode rest (by omega) competing]

def uninterrupted (names : List String) : List Cell :=
  names.map fun name => { name }

theorem read_without_interruption (target : Target) (read : Admission) (s : Session)
    (names : List String) (admitted : authorized s read = true) :
    guardedRead target read s (uninterrupted names) =
      (names.flatMap fun name => [.dispatch name read.pin, .decode name]) ++ [.release] := by
  induction names with
  | nil => simp [uninterrupted, guardedRead, admitted]
  | cons name rest ih =>
    simp [uninterrupted, guardedRead, admitted, advance] at ih ⊢
    exact ih

/-- The old read path admits once and then dispatches and releases without
consulting session authorization again. -/
def capturePinOnly (s : Session) (cells : List Cell) : List Observation :=
  match readPin s with
  | none => [.unavailable]
  | some pin => (cells.flatMap fun cell => [.dispatch cell.name pin, .decode cell.name]) ++ [.release]

private def target : Target := ⟨"attempt", "transaction", "contract"⟩
private def pin : Finality := ⟨7, "block", "state"⟩
private def initial : Session := ⟨1, some pin, true⟩
private def retry : List RecoveryAction := [.begin, .settle 2 false ⟨target, pin⟩]
private def twoCells : List Cell := [{name := "first", decode := retry}, {name := "second"}]

theorem same_pin_counterexample :
    readPin (advance target initial retry) = some pin ∧
    capturePinOnly initial twoCells =
      [.dispatch "first" pin, .decode "first", .dispatch "second" pin, .decode "second", .release] ∧
    run target initial [] twoCells = [.dispatch "first" pin, .decode "first", .unavailable] := by
  decide

theorem competing_start_counterexample :
    let cells : List Cell := [{name := "first", provider := [.begin]}, {name := "second"}]
    capturePinOnly initial cells =
      [.dispatch "first" pin, .decode "first", .dispatch "second" pin, .decode "second", .release] ∧
    run target initial [] cells = [.dispatch "first" pin, .unavailable] := by
  decide

theorem final_cell_revokes_release :
    let cells : List Cell := [{name := "last", decode := [.begin]}]
    capturePinOnly initial cells = [.dispatch "last" pin, .decode "last", .release] ∧
    run target initial [] cells = [.dispatch "last" pin, .decode "last", .unavailable] := by
  decide

end Noctium.SDKRecoveryRead
