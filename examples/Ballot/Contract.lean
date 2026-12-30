import Noctium
open scoped Noctium

/-! A yes or no vote of two members with a deadline.

Who may call: before the deadline, whoever knows the secret of a member votes once for that member.
From the deadline, anyone with both openings (each salt and choice) may count, and only once.

What an observer learns: the root, the deadline, who voted, the commitments and the count of yes
votes. A choice stays hidden behind its commitment only while its salt is random and secret. A count
of 0 or 2 publishes both choices, and after a count of 1 each voter knows the choice of the other.

What can go wrong: one voter can stop the count for ever, by no vote, a lost salt or an opening that
is held back. There is no reset and no second deadline. The constructor cannot see the current time:
a deadline in the past deploys and allows no vote. It cannot see behind the root: two equal members
deploy too, and then no count succeeds. -/

/-- One vote: the secret, the salt and the choice stay private.
The voter hash, the hash of the other member and the commitment are public. -/
noctium_circuit voteArgs where
  private secret : Bytes32
  private salt : Bytes32
  private choice : UInt 8
  public voter : Bytes32
  public sibling : Bytes32
  public commitment : Bytes32
end

/-- The opening of both votes: the two voter hashes and the total are public.
Whoever proves the count learns both choices and both salts. -/
noctium_circuit tallyArgs where
  public left : Bytes32
  public right : Bytes32
  private saltA : Bytes32
  private saltB : Bytes32
  private choiceA : UInt 8
  private choiceB : UInt 8
  public total : UInt 8
end

/-- A yes or no vote of two members with a deadline. Each member votes at most once. -/
noctium_contract Ballot where
  /-- SHA-256 of the two voter hashes, left then right. Fixed. -/
  sealed cell root : Bytes32
  /-- First Unix second at which a vote is refused and the count is allowed. Fixed. -/
  sealed cell cutoff : UInt 64
  /-- One commitment for each voter: SHA-256 of the voter hash, the salt and the choice. -/
  map votes : Bytes32 => Bytes32
  /-- False until the count succeeds, then true for ever. -/
  cell counted : Bool
  /-- Number of yes votes, from 0 to 2. It means nothing while `counted` is false. -/
  cell yesCount : UInt 8
  /-- Fixes the root and the deadline. Refuses a deadline that is no date in seconds. -/
  constructor(rootHash : Bytes32, second : UInt 64) where
    assert second > 1700000000, "deadline too early"
    assert second < 100000000000, "deadline too late"
    initialize root := rootHash
    initialize cutoff := second
    initialize counted := false
    initialize yesCount := 0
  end
  /-- Whoever knows the secret of a member may store one commitment for that member before the
  deadline, and may repeat a refused vote. Refuses a block at or after the deadline, a wrong secret,
  a voter outside the root, a second vote, a choice above 1, and a commitment that the salt and the
  choice do not open. -/
  entry vote uses voteArgs where
    read cutoff as deadline
    blockTimeBefore(deadline) as live
    assert live, "expired"
    read root as expectedRoot
    assert eq(persistentHash32(secret), voter), "identity"
    assert boolOr(eq(persistentHashVector32([voter, sibling]), expectedRoot), eq(persistentHashVector32([sibling, voter]), expectedRoot)), "bad path"
    assert missing(votes[voter]), "voted"
    assert choice <= 1, "choice"
    assert eq(persistentHashVector32([voter, salt, toBytes(choice, 32)]), commitment), "commitment"
    insert votes[voter] := commitment
  end
  /-- Anyone with both openings may publish the number of yes votes, once, from the deadline.
  Refuses a block before the deadline, equal or swapped members, a second count, a missing vote,
  a wrong opening, a choice above 1 and a wrong total. -/
  entry tally uses tallyArgs where
    read cutoff as deadline
    blockTimeAtOrAfter(deadline) as due
    assert due, "too early"
    read root as expectedRoot
    assert boolNot(eq(left, right)), "same voter"
    assert eq(persistentHashVector32([left, right]), expectedRoot), "roster"
    read counted as alreadyCounted
    assert boolNot(alreadyCounted), "counted"
    assert choiceA <= 1, "choice A"
    assert choiceB <= 1, "choice B"
    read votes[left] as commitmentA
    read votes[right] as commitmentB
    assert eq(persistentHashVector32([left, saltA, toBytes(choiceA, 32)]), commitmentA), "opening A"
    assert eq(persistentHashVector32([right, saltB, toBytes(choiceB, 32)]), commitmentB), "opening B"
    assert eq(add(choiceA, choiceB), total), "wrong total"
    write yesCount := total
    write counted := true
  end
end
