import Noctium.Verification.EntryAcceptTactic

open Noctium Noctium.Verification.Entry

def twoAssertions : Constructor where
  actions := [.step (.require (.bool true)) none, .step (.require (.ref "ready")) none]

example (ctx : EvalContext) : twoAssertions.run ctx [("ready", .bool true)] [] = .ok {} := by
  accept_constructor

example (ctx : EvalContext) : twoAssertions.run ctx [("ready", .bool false)] [] =
    .error "state transition guard failed" := by
  simp [twoAssertions, Constructor.run, Constructor.runActions, Constructor.defaults,
    runEffectsWithGuardsAndEnv, runEffectsWithEnv, runEffectWithEnv, Expr.eval, Value.as, canonical_eq,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl
