import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Escrow

private def key (n : Nat) := List.replicate 32 n

private def account (n : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((key n).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def start := Escrow.deploy (account 1) (account 2) (account 3)
private def release (n : Nat) := Escrow.release (secret := key n)
private def refund (n : Nat) := Escrow.refund (secret := key n)

private def books (s : Snapshot Escrow) (left : Nat) (buyer seller : Option Nat) : Check Unit := do
  unless Escrow.locked s == some left do throw "wrong locked amount"
  unless Escrow.credits s (account 1) == buyer do throw "wrong buyer credit"
  unless Escrow.credits s (account 2) == seller do throw "wrong seller credit"
  unless Escrow.credits s (account 3) == none do throw "arbiter paid"

def tests : List Test := [
  unit "buyer is seller" do Escrow.refuseDeploy (account 1) (account 1) (account 3),
  unit "buyer is arbiter" do Escrow.refuseDeploy (account 1) (account 2) (account 1),
  unit "seller is arbiter" do Escrow.refuseDeploy (account 1) (account 2) (account 2),
  unit "buyer releases at 99" do
    let s ← start
    books s 100 none none
    warp 99
    let a ← refuse s "refund too early" (refund 1)
    let b ← refuse a "wrong releaser" (release 2)
    let c ← refuse b "wrong releaser" (release 4)
    books c 100 none none
    let d ← call c (release 1)
    books d 0 none (some 100)
    let e ← refuse d "closed" (release 3)
    warp 100
    books (← refuse e "closed" (refund 1)) 0 none (some 100),
  unit "arbiter releases at 99" do
    warp 99
    books (← call (← start) (release 3)) 0 none (some 100),
  unit "refund at 100" do
    warp 100
    let a ← refuse (← start) "release expired" (release 1)
    let b ← refuse a "wrong buyer" (refund 3)
    let c ← refuse b "wrong buyer" (refund 2)
    let d ← refuse c "wrong buyer" (refund 4)
    books d 100 none none
    let e ← call d (refund 1)
    books e 0 (some 100) none
    let f ← refuse e "closed" (refund 1)
    books (← refuse f "closed" (release 3)) 0 (some 100) none,
  unit "refund at 101" do
    warp 101
    let a ← refuse (← start) "release expired" (release 3)
    books (← call a (refund 1)) 0 (some 100) none
]
