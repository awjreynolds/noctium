"""The inputs and complete expected application states of the usual contracts.

Run as a program it prints the refusals and the counts of each entry that the plan expects.
"""
from hashlib import sha256
import json

SOURCES = {name: f"examples/{folder}/Contract.lean" for name, folder in (
    ("Token", "Token"), ("Mine", "Owned"), ("Vault", "Vault"),
    ("Escrow", "Escrow"), ("Ballot", "Ballot"))}
SOURCES["Pausable"] = "tests/compact/usual/Pausable/Contract.lean"
REFUSALS = {"R.delay": "release expired"}
SENT_AGAIN = {"R.replay"}


def secret(first):
    return bytes(range(first, first + 32))


def digest(*parts):
    return sha256(b"".join(parts)).digest()


def native(value):
    if isinstance(value, bytes):
        return {"kind": "bytes", "values": list(value)}
    if isinstance(value, dict):
        return [[native(k), native(v)] for k, v in value.items()]
    return value if isinstance(value, bool) else str(value)


def plan(deadline):
    rows = []
    contracts = {}

    def step(name, inputs, state, *, contract=None, entry=None, lane=None):
        lane = lane or name.split(".")[0]
        if contract:
            contracts[lane] = contract
        rows.append(dict(id=name, lane=lane, contract=contracts[lane],
                         entry=entry or ("" if contract else name.split(".")[1]),
                         inputs={k: native(v) for k, v in inputs.items()},
                         state={k: native(v) for k, v in state.items()}))

    def escrow(lane, seeds):
        b, s, a = (digest(secret(i)) for i in seeds)
        initial = dict(buyer=b, seller=s, arbiter=a, deadline=deadline, locked=100, credits={})
        step(lane, dict(b=b, s=s, a=a, d=deadline), initial, contract="Escrow")
        return initial

    release = escrow("ER", (97, 129, 161))
    refund = escrow("EF", (193, 17, 49))
    left, right = (digest(secret(i)) for i in (81, 113))
    a, b = secret(145), secret(177)
    root = digest(left, right)
    votes = {}
    ballot = dict(root=root, cutoff=deadline, votes=votes, counted=False, yesCount=0)
    step("B", dict(rootHash=root, second=deadline), ballot, contract="Ballot")
    step("ER.release", dict(secret=secret(161)), release | dict(locked=0, credits={release["seller"]: 100}))
    for label, first, salt, choice, voter, sibling in (
            ("A", 81, a, 0, left, right), ("B", 113, b, 1, right, left)):
        votes[voter] = digest(voter, salt, choice.to_bytes(32, "little"))
        step("B.vote" + label, dict(secret=secret(first), salt=salt, choice=choice,
                                     voter=voter, sibling=sibling, commitment=votes[voter]),
             ballot, entry="vote")
    step("R.delay", dict(secret=secret(49)), refund, lane="EF", entry="release")
    step("EF.refund", dict(secret=secret(193)), refund | dict(locked=0, credits={refund["buyer"]: 100}))
    step("B.tally", dict(left=left, right=right, saltA=a, saltB=b, choiceA=0, choiceB=1, total=1),
         ballot | dict(counted=True, yesCount=1))
    step("T", dict(owner=17, supply=971), dict(balances={17: 971}), contract="Token")
    step("T.debit", dict(account=17, amount=127), dict(balances={17: 844}))
    owner, sender, receiver = (digest(secret(i)) for i in (1, 33, 65))
    step("M", dict(ownerHash=owner), dict(owner=owner, supply=0, balances={}), contract="Mine")
    mint = dict(secret=secret(1), to=sender, amount=521)
    issued = dict(owner=owner, supply=521, balances={sender: 521})
    step("M.mint", mint, issued)
    step("R.replay", mint, issued, lane="M", entry="mint")
    step("M.transfer", dict(secret=secret(33), sender=sender, receiver=receiver, amount=137),
         issued | dict(balances={sender: 384, receiver: 137}))
    step("V", dict(cap=349), dict(limit=349, total=0, balances={}), contract="Vault")
    for entry, amount, total in (("deposit", 211, 211), ("withdraw", 67, 144)):
        step(f"V.{entry}", dict(account=23, amount=amount),
             dict(limit=349, total=total, balances={23: total}))
    guardian = digest(secret(209))
    account = dict(guardian=guardian, paused=False, balances={31: 619})
    step("P", dict(guardianHash=guardian, holder=31, supply=619), account, contract="Pausable")
    step("P.balanceOf", dict(account=31), account)
    step("P.pause", dict(secret=secret(209)), account | dict(paused=True))
    return rows


def counts():
    """Return how many calls of each entry a ledger finalizes, refuses and gets a second time."""
    entries = {}
    for step in plan(1):
        if step["entry"]:
            count = entries.setdefault(f"{step['contract']}.{step['entry']}",
                                       dict(accepted=0, refused=0, sentAgain=0))
            kind = ("refused" if step["id"] in REFUSALS
                    else "sentAgain" if step["id"] in SENT_AGAIN else "accepted")
            count[kind] += 1
    return entries


if __name__ == "__main__":
    print(json.dumps(dict(refusals=REFUSALS, counts=counts())))
