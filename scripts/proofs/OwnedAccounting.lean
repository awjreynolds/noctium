import Proof
import proofs.EffectCallDecides

namespace Noctium.OwnedAccounting

open Verification EffectCall Mine.Accounting

variable {ctx : EvalContext} {state : LedgerState} {env : EvalEnv} {out : Outcome} {book : Book}
  {issued : Nat}

theorem transfer_called (sound : Sound state book issued)
    (called : CalledWith Mine.state transfer ctx state env out) :
    ∃ next a b n book', encodeState Mine.state next = some out.state ∧
      sender.eval ctx env = .ok a ∧ receiver.eval ctx env = .ok b ∧
      amount.eval ctx env = .ok n ∧ a ≠ b ∧ n ≤ balance book a ∧ Sound next book' issued ∧
      balance book' a = balance book a - n ∧ balance book' b = balance book b + n ∧
      ∀ who, who ≠ a → who ≠ b → balance book' who = balance book who := by
  obtain ⟨_, _, _, next, _, ran, _, _, _, _, after, _⟩ := called
  obtain ⟨a, b, n, book', moves⟩ := transferMoves sound ran
  exact ⟨next, a, b, n, book', after, moves⟩

theorem mint_called (sound : Sound state book issued)
    (called : CalledWith Mine.state mint ctx state env out) :
    ∃ next s owner n book', encodeState Mine.state next = some out.state ∧
      secret.eval ctx env = .ok s ∧ ctx.persistentHash32 s = .ok owner ∧
      state.cells.lookup "owner" = some (.bytes 32 owner) ∧ amount.eval ctx env = .ok n ∧
      Sound next book' (issued + n) := by
  obtain ⟨_, _, _, next, _, ran, _, _, _, _, after, _⟩ := called
  obtain ⟨s, owner, given, hashed, stored⟩ := mintAuthorized ran
  obtain ⟨book', n, asked, kept⟩ := mintSound sound ran
  exact ⟨next, s, owner, n, book', after, given, hashed, stored, asked, kept⟩

end Noctium.OwnedAccounting
