import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Escrow

private def key (n : Nat) := List.replicate 32 n

private def account (n : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((key n).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def deadline : Nat := 1893456000
private def deployAt (d : Nat) := Escrow.deploy (account 1) (account 2) (account 3) d
private def start := deployAt deadline
private def release (n : Nat) := Escrow.release (secret := key n)
private def refund (n : Nat) := Escrow.refund (secret := key n)

private def books (s : Snapshot Escrow) (left : Nat) (buyer seller : Option Nat) : Check Unit := do
  unless Escrow.locked s == some left do throw "wrong locked amount"
  unless Escrow.credits s (account 1) == buyer do throw "wrong buyer credit"
  unless Escrow.credits s (account 2) == seller do throw "wrong seller credit"
  unless Escrow.credits s (account 3) == none do throw "arbiter paid"

def tests : List Test := [
  unit "buyer is seller" do Escrow.refuseDeploy (account 1) (account 1) (account 3) deadline,
  unit "buyer is arbiter" do Escrow.refuseDeploy (account 1) (account 2) (account 1) deadline,
  unit "seller is arbiter" do Escrow.refuseDeploy (account 1) (account 2) (account 2) deadline,
  unit "lower deadline bound" do
    Escrow.refuseDeploy (account 1) (account 2) (account 3) 1700000000,
  unit "upper deadline bound" do
    Escrow.refuseDeploy (account 1) (account 2) (account 3) 100000000000,
  unit "release long before deadline" do
    warp (deadline - 31536000)
    books (← call (← start) (release 1)) 0 none (some 100),
  unit "refund long after deadline" do
    warp (deadline + 31536000)
    books (← call (← start) (refund 1)) 0 (some 100) none,
  unit "earliest deadline" do
    warp 1700000001
    books (← call (← deployAt 1700000001) (refund 1)) 0 (some 100) none,
  unit "latest deadline" do
    warp 99999999998
    books (← call (← deployAt 99999999999) (release 3)) 0 none (some 100),
  unit "buyer releases one second before" do
    let s ← start
    books s 100 none none
    warp (deadline - 1)
    let a ← refuse s "refund too early" (refund 1)
    let b ← refuse a "wrong releaser" (release 2)
    let c ← refuse b "wrong releaser" (release 4)
    books c 100 none none
    let d ← call c (release 1)
    books d 0 none (some 100)
    let e ← refuse d "already credited" (release 3)
    warp deadline
    books (← refuse e "closed" (refund 1)) 0 none (some 100),
  unit "arbiter releases one second before" do
    warp (deadline - 1)
    books (← call (← start) (release 3)) 0 none (some 100),
  unit "refund at deadline" do
    warp deadline
    let a ← refuse (← start) "release expired" (release 1)
    let b ← refuse a "wrong buyer" (refund 3)
    let c ← refuse b "wrong buyer" (refund 2)
    let d ← refuse c "wrong buyer" (refund 4)
    books d 100 none none
    let e ← call d (refund 1)
    books e 0 (some 100) none
    let f ← refuse e "already credited" (refund 1)
    books (← refuse f "closed" (release 3)) 0 (some 100) none,
  unit "refund one second after" do
    warp (deadline + 1)
    let a ← refuse (← start) "release expired" (release 3)
    books (← call a (refund 1)) 0 (some 100) none
]
