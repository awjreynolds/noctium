import Noctium.Verification.EntryTactic

open Noctium Noctium.Verification.Entry

namespace EntryRuleRefusalTests

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem unproved : False := sorry

variable {ctx : EvalContext} {env next : EvalEnv} {state after : LedgerState}

theorem reads_anything {name destination : String} {keys : List PathKey}
    (_ran : runEffectWithEnv ctx (.counterRead name destination keys) env state =
      .ok (next, after)) : False :=
  unproved

/--
error: reads_anything cannot be an entry rule: its proof depends on sorryAx
-/
#guard_msgs in
attribute [entry_rule] reads_anything

axiom promised : False

theorem reads_by_promise {name destination : String} {keys : List PathKey}
    (_ran : runEffectWithEnv ctx (.counterRead name destination keys) env state =
      .ok (next, after)) : False :=
  promised

/--
error: reads_by_promise cannot be an entry rule: its proof depends on EntryRuleRefusalTests.promised
-/
#guard_msgs in
attribute [entry_rule] reads_by_promise

/--
error: reads_directly cannot be an entry rule: its proof depends on sorryAx
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[entry_rule] theorem reads_directly {name destination : String} {keys : List PathKey}
    (_ran : runEffectWithEnv ctx (.counterRead name destination keys) env state =
      .ok (next, after)) : False := by
  sorry

def counting : Entrypoint where
  name := "counting"
  circuit := {name := "counting"}
  effects := [.counterRead "visits" "seen" []]

/--
error: open_entry stops at step 1 of 1, 'counterRead' of 'visits' as 'seen': no rule opens the effect 'counterRead'.
-/
#guard_msgs (error, substring := true) in
example (h : counting.run ctx env state = .ok (next, after)) : False := by
  open_entry h

end EntryRuleRefusalTests
