import Contract
import Noctium.Testing

open Noctium.Testing OpenZeppelinPort
set_option maxRecDepth 100000
test_interface ConfidentialToken

private def rep (n : Nat) := List.replicate 32 n
private def ida : List Nat := [75, 176, 111, 142, 78, 58, 119, 21, 210, 1, 213, 115, 208, 170, 66, 55, 98, 229, 93, 171, 214, 26, 44, 2, 39, 143, 165, 108, 198, 210, 148, 224]
private def idb : List Nat := [37, 120, 204, 248, 100, 91, 45, 29, 193, 12, 70, 94, 255, 132, 53, 133, 151, 15, 58, 126, 34, 41, 106, 146, 202, 213, 93, 72, 154, 39, 32, 114]
private def pka : Nat × Nat := (10657055177202132974269275343927088819089927928950130209030635261657980650760, 42309371171259980894755465518719195536408325019762853986020327571332570272040)
private def pkb : Nat × Nat := (18094430770326694639137269700832128873034578611710888751790283346084218639957, 45032070703863689291517085210448529750816195838754910580164390374505580476013)

private def account := List.replicate 32 7

#guard match (ConfidentialToken.deploy "Crédit\x00" "CRD" 6 (Wallet_accountSecret := account) (Wallet_encryptionSecret := List.replicate 32 19)).run' #[] with
  | .error reason => reason == "constructor input 1 'name_': Midnight refuses a text that ends with a zero byte. Remove the zero byte at the end."
  | .ok _ => false

def tests : List Test := [
  unit "deployment preserves UTF-8 metadata and starts with zero supply" do
    let s ← ConfidentialToken.deploy "Crédit" "CRD" 6 (Wallet_accountSecret := account) (Wallet_encryptionSecret := List.replicate 32 19)
    unless ConfidentialToken.name s == some "Crédit" && ConfidentialToken.symbol s == some "CRD" &&
        ConfidentialToken.decimals s == some 6 do throw "wrong token metadata"
    let viewed ← call s ConfidentialToken.totalSupply
    unless ConfidentialToken.totalSupply.supply viewed == some 0 do throw "unexpected initial supply",
  unit "an unknown account has no registration or balance" do
    let s ← ConfidentialToken.deploy "Crédit" "CRD" 6 (Wallet_accountSecret := account) (Wallet_encryptionSecret := List.replicate 32 19)
    let r ← call s (ConfidentialToken.isRegistered account)
    unless ConfidentialToken.isRegistered.value r == some false do throw "unexpected registration"
    let b ← call r (ConfidentialToken.balanceOf account)
    unless ConfidentialToken.balanceOf.c1 b == some (0, 1) &&
        ConfidentialToken.balanceOf.c2 b == some (0, 1) do throw "unexpected balance",
  unit "registered owners spend only the swept supply and delegates spend escrow" do
    let alice ← ConfidentialToken.deploy "Crédit" "CRD" 6 (Wallet_accountSecret := rep 7) (Wallet_encryptionSecret := rep 19)
    let bob ← ConfidentialToken.deploy "Crédit" "CRD" 6 (Wallet_accountSecret := rep 8) (Wallet_encryptionSecret := rep 23)
    let v ← call alice (ConfidentialToken.computeAccountId (rep 7))
    unless ConfidentialToken.computeAccountId.accountId v == some ida do throw "wrong owner"
    discard (refuse v "accountId does not match derivedAccountId" (ConfidentialToken.registerWithKey idb pka))
    let a ← call v (ConfidentialToken.registerWithKey ida pka)
    let b ← call { a with wallet := bob.wallet } (ConfidentialToken.registerWithKey idb pkb)
    let owner := { b with wallet := alice.wallet }
    let m ← call owner (expectWallet [[]] (ConfidentialToken.mint ida 5000000 pka 0 1 0 1 1 (rep 3)))
    unless ConfidentialToken.state_totalSupply m == some 5000000 do throw "mint supply"
    discard (refuse m "actualEpoch does not match expectedEpoch" (ConfidentialToken.clearMemos ida 2))
    let cleared ← call m (ConfidentialToken.clearMemos ida 1)
    let pending ← call cleared (ConfidentialToken.pendingOf ida)
    let some (e, f) := ConfidentialToken.pendingOf.c1 pending | throw "missing pending first point"
    let some (g, h) := ConfidentialToken.pendingOf.c2 pending | throw "missing pending second point"
    let w ← call pending (ConfidentialToken.sweep ida 0 1 0 1 e f g h)
    let funded ← call w (ConfidentialToken.balanceOf ida)
    let some (x, y) := ConfidentialToken.balanceOf.c1 funded | throw "missing balance first point"
    let some (u, v) := ConfidentialToken.balanceOf.c2 funded | throw "missing balance second point"
    let opening := [("c1", Noctium.Value.jubjubPoint x y), ("c2", Noctium.Value.jubjubPoint u v)]
    let burned ← call funded (expectWallet [[], opening] (ConfidentialToken.burn ida 2000000 x y u v (rep 4) 5000000))
    unless ConfidentialToken.state_totalSupply burned == some 3000000 do throw "burn supply"
    let sent ← call funded (expectWallet [[], opening] (ConfidentialToken.transfer ida idb 1250000 pkb x y u v 0 1 0 1 1 (rep 5) 5000000))
    let moved ← call funded (expectWallet [[], opening] (ConfidentialToken._move ida idb 1250000 pkb x y u v 0 1 0 1 1 (rep 5) 5000000))
    unless ConfidentialToken.pending_c2x sent idb == ConfidentialToken.pending_c2x moved idb &&
        ConfidentialToken.pending_c2x sent idb != some 0 do throw "recipient credit"
    let approved ← call funded (expectWallet [opening, []] (ConfidentialToken.approve ida idb 2000000 pkb (x,y) (u,v) (0,1) (0,1) 5000000 (rep 6)))
    let view ← call approved (ConfidentialToken.allowance ida idb)
    let some s1 := ConfidentialToken.allowance.spenderC1 view | throw "missing spender first point"
    let some s2 := ConfidentialToken.allowance.spenderC2 view | throw "missing spender second point"
    let some o1 := ConfidentialToken.allowance.ownerC1 view | throw "missing owner first point"
    let some o2 := ConfidentialToken.allowance.ownerC2 view | throw "missing owner second point"
    let delegate := { view with wallet := bob.wallet }
    let escrow := [("c1", Noctium.Value.jubjubPoint s1.1 s1.2), ("c2", Noctium.Value.jubjubPoint s2.1 s2.2)]
    let debit ← call delegate (expectWallet [escrow, []] (ConfidentialToken.burnFrom ida idb 750000 pka s1 s2 o1 o2 1 2000000 (rep 9)))
    unless ConfidentialToken.state_totalSupply debit == some 4250000 do throw "delegated burn supply"
    let spent ← call delegate (expectWallet [escrow, [], []] (ConfidentialToken.transferFrom ida idb idb 750000 pka s1 s2 o1 o2 1 pkb (0,1) (0,1) 1 2000000 (rep 10) (rep 11)))
    unless ConfidentialToken.state_totalSupply spent == some 5000000 && ConfidentialToken.pending_c2x spent idb != some 0 do throw "delegated transfer"
]
