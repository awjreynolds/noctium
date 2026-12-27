import proofs.SDKInitializerPolicy
import proofs.SDKInitializerRelation

namespace Noctium.SDKInitializerVerification

open Lean Verification NativeState NativeRelation SDKInitializerRelation
open SDKConstructorInspectVerification (ledger)

/-- Source cell writes prepend to an association list. Resolve cells by name
and compare the two slots, in the bytes of their types, in declaration order. -/
def MatchesState (source : LedgerState) (host : Machine) : Prop :=
  ∃ (n : Fin 65536) (spent : _root_.Bool),
    source.cells.lookup "initialAmount" = some (.uint 65535 n.val) ∧
    source.cells.lookup "spent" = some (.bool spent) ∧
    host = ⟨[.vector [.cell (sized 2 (scalar n.val)), .cell (boolean spent)]], []⟩

theorem slots_match (n : Fin 65536) : MatchesState (ledger n Bool.false) (slots n) :=
  ⟨n, Bool.false, rfl, rfl, rfl⟩

/-- Any successful host-model initialization determines a canonical argument,
a successful source run, and the exact state observed by inspect. -/
def Soundness : Prop :=
  ∀ (raw : Json), checked raw = Bool.true →
    ∀ (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (args : Arguments) (host : Machine), initializeState raw args = some host →
    ∃ n : Fin 65536, args = arguments n.val ∧
      evaluate ctx n.val = .ok (ledger n Bool.false) ∧
      MatchesState (ledger n Bool.false) host ∧ host = slots n

/-- Every successful source initialization gives a successful host-model run
on its canonical decimal argument, including both UInt16 endpoints. -/
def Completeness : Prop :=
  ∀ (raw : Json), checked raw = Bool.true →
    ∀ (ctx : EvalContext), ctx.modulus = Field.modulus →
    ∀ (seed : Nat) (source : LedgerState), evaluate ctx seed = .ok source →
    ∃ n : Fin 65536, seed = n.val ∧ source = ledger n Bool.false ∧
      initializeState raw (arguments seed) = some (slots n) ∧ MatchesState source (slots n)

end Noctium.SDKInitializerVerification
