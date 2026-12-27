import Noctium.Frontend
import Noctium.Verification.Payout

/-! The payout rule covers the calls of one entry, so no other entry may write its two states. -/

open scoped Noctium
open Noctium

noctium_circuit request where
  public account : UInt 8
  private base : UInt 8
  private bonus : UInt 8
  output amount : UInt 16 := disclose(add(base, bonus))
end

set_option hygiene false in
local macro "payout_contract " name:ident " where " other:nlstatement* " done" : command => `(
  noctium_contract $name where
    cell reserve : UInt 16
    map balances : UInt 8 => UInt 16
    constructor() where
      initialize reserve := 100
    end
    entry claim uses request where
      read reserve as left
      assert amount > 0, "empty claim"
      assert amount <= left, "reserve too low"
      member balances[account] as claimed
      assert eq(claimed, false), "already claimed"
      insert balances[account] := amount
      when amount <= left write reserve := sub(left, amount)
    end
    entry other uses request where
      $other*
    end
  end)

payout_contract WritesReserve where write reserve := 0 done
payout_contract WritesReserveInBranch where
  if amount > 0 then { checkpoint } else { write reserve := amount } done
payout_contract RemovesBalance where remove balances[account] done
payout_contract ResetsBalances where reset balances done
payout_contract WritesNeither where read reserve as left  assert amount <= left, "over the reserve" done

/-- entry 'other' also writes 'reserve', and payout_rule counts only the payouts of 'claim' -/
#guard_msgs (substring := true) in
payout_rule WritesReserve claim := fun _ old paid next _ _ => next + paid = old

/-- entry 'other' also writes 'reserve', and payout_rule counts only the payouts of 'claim' -/
#guard_msgs (substring := true) in
payout_rule WritesReserveInBranch claim := fun _ old paid next _ _ => next + paid = old

/-- entry 'other' also writes 'balances', and payout_rule counts only the payouts of 'claim' -/
#guard_msgs (substring := true) in
payout_rule RemovesBalance claim := fun _ old paid next _ _ => next + paid = old

/-- entry 'other' also writes 'balances', and payout_rule counts only the payouts of 'claim' -/
#guard_msgs (substring := true) in
payout_rule ResetsBalances claim := fun _ old paid next _ _ => next + paid = old

payout_rule WritesNeither claim := fun _ old paid next _ _ => next + paid = old

theorem payout : WritesNeither.claim.obligation := by
  apply WritesNeither.claim.prove
  intro account old paid prior updated positive covered fresh credited
  exact Nat.sub_add_cancel covered
