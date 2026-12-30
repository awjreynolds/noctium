import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Ballot

private def key (b : Nat) := List.replicate 32 b
private def digest (bs : List Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨(bs.map UInt8.ofNat).toArray⟩).map UInt8.toNat
private def acct (b : Nat) := digest (key b)
private def roster := digest (acct 1 ++ acct 2)
private def start := Ballot.deploy roster 1893456000
private def voteDigest (voter salt choice : Nat) :=
  digest (acct voter ++ key salt ++ [choice] ++ List.replicate 31 0)
private def submit (secret voter sibling salt choice : Nat) (commitment : List Nat) :=
  Ballot.vote (secret := key secret) (voter := acct voter) (sibling := acct sibling)
    (salt := key salt) (choice := choice) (commitment := commitment)
private def vote (voter sibling salt choice : Nat) :=
  submit voter voter sibling salt choice (voteDigest voter salt choice)
private def firstVote (sibling : Nat) := vote 1 sibling 5 1
private def secondVote := vote 2 1 6 0
private def countPair (left right choiceA choiceB saltB total : Nat) :=
  Ballot.tally (left := acct left) (right := acct right) (saltA := key 5) (saltB := key saltB)
    (choiceA := choiceA) (choiceB := choiceB) (total := total)

private def tally := countPair 1 2

def tests : List Test := [
  unit "last second" do
    warp 1893455999
    let s ← call (← start) (firstVote 2)
    warp 1893456000
    discard (refuse s "expired" secondVote),
  unit "wrong sibling" do
    warp 1893455999
    let s ← refuse (← start) "bad path" (firstVote 3)
    let s ← call s (firstVote 2)
    discard (refuse s "voted" (firstVote 2)),
  unit "withheld opening" do
    warp 1893455999
    let s ← call (← start) (firstVote 2)
    let s ← call s secondVote
    let s ← refuse s "too early" (tally 1 0 6 1)
    warp 1893456000
    let s ← refuse s "opening B" (tally 1 0 9 1)
    unless Ballot.counted s == some false do throw "count without opening"
    let s ← refuse s "opening A" (tally 0 0 6 0)
    let s ← refuse s "opening B" (tally 1 1 6 2)
    let s ← refuse s "wrong total" (tally 1 0 6 2)
    let s ← call s (tally 1 0 6 1)
    unless Ballot.counted s == some true do throw "missing count"
    unless Ballot.yesCount s == some 1 do throw "wrong count"
    discard (refuse s "counted" (tally 1 0 6 1)),
  unit "zero yes votes" do
    warp 1893455999
    let s ← call (← start) (vote 1 2 5 0)
    let s ← call s secondVote
    warp 1893456000
    let s ← call s (tally 0 0 6 0)
    unless Ballot.counted s == some true && Ballot.yesCount s == some 0 do throw "uncounted zero"
    discard (refuse s "counted" (tally 0 0 6 0)),
  unit "date bounds" do
    Ballot.refuseDeploy roster 1700000000
    Ballot.refuseDeploy roster 100000000000
    Ballot.refuseDeploy roster 1893456000000
    discard (Ballot.deploy roster 1700000001)
    discard (Ballot.deploy roster 99999999999),
  unit "wrong secret" do
    warp 1800000000
    let s ← refuse (← start) "identity" (submit 3 1 2 5 1 (voteDigest 1 5 1))
    discard (call s (firstVote 2)),
  unit "early vote and late count" do
    warp 1800000000
    let s ← call (← start) (firstVote 2)
    let s ← call s secondVote
    warp 1900000000
    discard (call s (tally 1 0 6 1)),
  unit "bad commitment and retry" do
    warp 1893455999
    let s ← call (← start) (firstVote 2)
    let s ← refuse s "choice" (vote 2 1 6 2)
    let s ← refuse s "commitment" (submit 2 2 1 6 0 (key 0))
    let s ← refuse s "commitment" (submit 2 2 1 5 1 (voteDigest 1 5 1))
    let s ← refuse s "commitment" (submit 2 2 1 6 0 (voteDigest 2 6 1))
    let s ← call s secondVote
    warp 1893456000
    let s ← refuse s "choice A" (tally 2 0 6 2)
    let s ← refuse s "choice B" (tally 1 2 6 3)
    discard (call s (tally 1 0 6 1)),
  unit "missing voter" do
    warp 1893455999
    let s ← call (← start) (firstVote 2)
    warp 1893456000
    discard (refuse s "missingKey" (tally 1 0 6 1)),
  unit "swapped roster" do
    warp 1893455999
    let s ← call (← start) (firstVote 2)
    let s ← call s secondVote
    warp 1893456000
    discard (refuse s "roster" (countPair 2 1 0 1 5 1)),
  unit "same leaf twice" do
    warp 1893455999
    let s ← Ballot.deploy (digest (acct 1 ++ acct 1)) 1893456000
    let s ← call s (firstVote 1)
    warp 1893456000
    discard (refuse s "same voter" (countPair 1 1 1 1 5 2))
]
