import { createHash } from 'node:crypto';

const uint = bits => ({ largest: 2n ** BigInt(bits) - 1n });
const field = {
  largest: 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000n,
};
const bytes32 = { length: 32 };

const key = number => number.toString(16).padStart(2, '0').repeat(32);

const digest = (...parts) =>
  createHash('sha256').update(Buffer.from(parts.join(''), 'hex')).digest('hex');

const account = number => digest(key(number));
const DEADLINE = 1893456000;

const powers = (...widths) => widths.map(width => 2n ** BigInt(width));
const literal = hex => `Bytes[${[...Buffer.from(hex, 'hex')].join(', ')}]`;
const numbers = type => ({ missing: `(9 as ${type})`, other: `(10 as ${type})` });

const dates = {
  breaks: {
    'deadline too early': { d: 1700000000n },
    'deadline too late': { d: 100000000000n },
  },
  limits: [1700000001n, 99999999999n].map(d => ({ d })),
};
const bounded = (text, name, reason) => ['zero', 'the largest value'].map(edge => (
  { text, plant: `${edge} refused in ${name}`, reason }));
const LATE = 'The two checks of the date refuse this value before.';
const renamed = (changes, name) => ({ [name]: changes.d });

const token = {
  name: 'Token',
  noctium: 'examples/Token/Contract.lean',
  keys: numbers('Field'),
  constructor: {
    types: { owner: field, supply: uint(32) },
    good: { owner: 7n, supply: 20n },
    breaks: {},
    limits: [],
  },
  entries: {
    debit: {
      types: { account: field, amount: uint(32) },
      inputs: { account: 7n, amount: 12n },
      before: [],
      breaks: {
        'unknown account': { inputs: { account: 3n } },
        'insufficient balance': { inputs: { amount: 21n } },
      },
      limits: [
        ...[19n, 20n, 21n].map(amount => ({ inputs: { amount } })),
        ...[4294967294n, 4294967295n].map(amount => (
          { deploy: { supply: 4294967295n }, inputs: { amount } })),
        { deploy: { owner: field.largest }, inputs: { account: field.largest } },
      ],
      missing: [{ inputs: { account: 3n, amount: 0n } }],
      filled: [10n, 9n].map(owner => ({ deploy: { owner }, inputs: { account: 9n } })),
      holds: ({ account: owner, amount: supply }) => ({ deploy: { owner, supply } }),
      wide: powers(8, 16, 31).map(power => (
        { deploy: { supply: power + 1n }, inputs: { amount: 1n } })),
    },
  },
  random: pick => ({
    entry: 'debit',
    inputs: { account: pick([7n, 7n, 7n, 3n]), amount: BigInt(pick([0, 1, 2, 3, 5, 9])) },
  }),
};

const mint = (signer, to, amount) => (
  { entry: 'mint', inputs: { secret: key(signer), to: account(to), amount } });
const transfer = (signer, sender, receiver, amount) => ({
  entry: 'transfer',
  inputs: { secret: key(signer), sender: account(sender), receiver: account(receiver), amount },
});

const owned = {
  name: 'Mine',
  twin: 'Owned',
  noctium: 'examples/Owned/Contract.lean',
  keys: { missing: literal(account(4)), other: literal(account(5)) },
  constructor: {
    types: { ownerHash: bytes32 },
    good: { ownerHash: account(1) },
    breaks: {},
    limits: [],
  },
  entries: {
    mint: {
      types: { secret: bytes32, to: bytes32, amount: uint(32) },
      inputs: mint(1, 2, 40n).inputs,
      before: [mint(1, 2, 5n)],
      breaks: {
        'not the owner': { inputs: { secret: key(2) } },
        'supply overflow': { extra: [mint(1, 3, 4294967290n)] },
      },
      limits: [4294967289n, 4294967290n, 4294967291n].map(amount => ({ inputs: { amount } })),
      missing: [{ inputs: { to: account(4) } }],
      filled: [[], [mint(1, 4, 9n)]].map(more => (
        { extra: [mint(1, 5, 30n), ...more], inputs: { to: account(4) } })),
      holds: () => ({ replaced: [] }),
      wide: powers(8, 16, 31).flatMap(power => [2, 3].map(person => (
        { extra: [mint(1, person, power - 1n)], inputs: { amount: 1n } }))),
    },
    transfer: {
      types: { secret: bytes32, sender: bytes32, receiver: bytes32, amount: uint(32) },
      inputs: transfer(2, 2, 3, 15n).inputs,
      before: [mint(1, 2, 40n), mint(1, 3, 1n)],
      breaks: {
        'wrong spender': { inputs: { secret: key(3) } },
        'same account': { inputs: { receiver: account(2) } },
        'insufficient balance': { inputs: { amount: 41n } },
      },
      limits: [39n, 40n, 41n].map(amount => ({ inputs: { amount } })),
      missing: [
        { inputs: { secret: key(4), sender: account(4) } },
        { inputs: { receiver: account(4) } },
        transfer(3, 3, 2, 1n),
      ],
      filled: [[], [mint(1, 4, 9n)]].flatMap(more => [[4, 3], [2, 4]].map(([from, to]) => (
        { extra: [mint(1, 5, 30n), ...more], inputs: transfer(from, from, to, 1n).inputs }))),
      holds: ({ amount }) => ({ replaced: [mint(1, 2, amount)] }),
      wide: powers(8, 16, 31).flatMap(power => [2, 3].map(person => (
        { extra: [mint(1, person, power)], inputs: { amount: 1n } }))),
    },
  },
  random: pick => {
    const person = () => pick([2, 3, 4]);
    const amount = BigInt(pick([0, 1, 5, 40, 41, 4294967255]));
    if (pick([true, false])) return mint(pick([1, 1, 1, 2]), person(), amount);
    const sender = person();
    return transfer(pick([sender, sender, sender, 1]), sender, person(), amount);
  },
};

const move = (entry, number, amount) => ({ entry, inputs: { account: number, amount } });

const beside = [[], [move('deposit', 9n, 4n)]].map(more => (
  { extra: [move('deposit', 10n, 3n), ...more], inputs: { account: 9n, amount: 1n } }));
const open = { cap: 65535n };

const vault = {
  name: 'Vault',
  noctium: 'tests/compact/usual/Vault/Contract.lean',
  keys: numbers('Uint<8>'),
  silent: [{
    text: 'total = (sum + added) as Uint<32>;', plant: 'number in a cast narrowed to 31 bits',
    reason: 'The 256 accounts hold at most 65535 each, so the total never needs more than 24 bits.',
  }, {
    text: 'total = (sum + added) as Uint<32>;', plant: 'zero refused in amount',
    reason: 'The contract refuses a deposit of 0 before.',
  }],
  constructor: {
    types: { cap: uint(16) },
    good: { cap: 20n },
    breaks: {},
    limits: [],
  },
  entries: {
    deposit: {
      types: { account: uint(8), amount: uint(16) },
      inputs: move('deposit', 7n, 5n).inputs,
      before: [move('deposit', 7n, 12n)],
      breaks: {
        'empty deposit': { inputs: { amount: 0n } },
        'deposit exceeds the limit': { inputs: { amount: 21n } },
      },
      limits: [
        ...[0n, 1n, 2n, 19n, 20n, 21n].map(amount => ({ inputs: { amount } })),
        ...[65522n, 65523n, 65524n].map(amount => (
          { deploy: { cap: 65535n }, inputs: { amount } })),
      ],
      missing: [{ inputs: { account: 9n } }],
      filled: beside,
      holds: () => ({ deploy: open, replaced: [] }),
      wide: [
        ...powers(8, 16).map(power => ({
          deploy: open, replaced: [move('deposit', 0n, power - 1n)],
          inputs: { account: 1n, amount: 1n },
        })),
        ...powers(8, 15).map(power => ({
          deploy: open, replaced: [move('deposit', 1n, power - 1n)],
          inputs: { account: 1n, amount: 1n },
        })),
      ],
    },
    withdraw: {
      types: { account: uint(8), amount: uint(16) },
      inputs: move('withdraw', 7n, 5n).inputs,
      before: [move('deposit', 7n, 12n), move('deposit', 8n, 3n)],
      breaks: { 'insufficient balance': { inputs: { amount: 13n } } },
      limits: [11n, 12n, 13n].map(amount => ({ inputs: { amount } })),
      missing: [{ inputs: { account: 9n, amount: 1n } }, { inputs: { account: 9n, amount: 0n } }],
      filled: beside,
      holds: ({ account: number }) => (
        { deploy: open, replaced: [move('deposit', number, 65535n)] }),
      wide: [{
        deploy: open, replaced: [0n, 1n].map(number => move('deposit', number, 65535n)),
        inputs: { account: 1n, amount: 1n },
      }],
    },
  },
  random: pick => move(pick(['deposit', 'withdraw']), pick([7n, 8n]),
    BigInt(pick([0, 1, 4, 9, 20, 21]))),
};

const settle = (entry, signer, time) => ({ entry, inputs: { secret: key(signer) }, time });
const deadlines = [-1, 0, 1].map(offset => ({ time: DEADLINE + offset }));

const escrow = {
  name: 'Escrow',
  silent: [{
    text: 'assert(amount > 0, "closed");', plant: 'limit one higher',
    reason: 'The contract locks 100 and then 0, so no call meets 1.',
  }, ...bounded('locked = 100;', 'd', LATE)],
  noctium: 'examples/Escrow/Contract.lean',
  keys: { missing: literal(account(4)), other: literal(account(3)) },
  constructor: {
    types: { b: bytes32, s: bytes32, a: bytes32, d: uint(64) },
    good: { b: account(1), s: account(2), a: account(3), d: BigInt(DEADLINE) },
    breaks: {
      'buyer is seller': { s: account(1) },
      'buyer is arbiter': { a: account(1) },
      'seller is arbiter': { a: account(2) },
      ...dates.breaks,
    },
    limits: dates.limits,
  },
  entries: {
    release: {
      types: { secret: bytes32 },
      inputs: { secret: key(1) },
      time: DEADLINE - 1,
      before: [],
      breaks: {
        'already credited': { extra: [settle('release', 3, DEADLINE - 1)] },
        closed: { extra: [settle('refund', 1, DEADLINE)], time: DEADLINE },
        'release expired': { time: DEADLINE },
        'wrong releaser': { inputs: { secret: key(2) } },
      },
      limits: deadlines,
      missing: [{ inputs: { secret: key(3) } }, { inputs: { secret: key(4) } }],
      filled: [{ deploy: { s: account(4) } }],
      wide: [],
    },
    refund: {
      types: { secret: bytes32 },
      inputs: { secret: key(1) },
      time: DEADLINE,
      before: [],
      breaks: {
        'already credited': { extra: [settle('refund', 1, DEADLINE)] },
        closed: { extra: [settle('release', 1, DEADLINE - 1)] },
        'refund too early': { time: DEADLINE - 1 },
        'wrong buyer': { inputs: { secret: key(3) } },
      },
      limits: deadlines,
      missing: [{ inputs: { secret: key(2) } }, { inputs: { secret: key(4) } }],
      filled: [{ deploy: { b: account(4) }, inputs: { secret: key(4) } }],
      wide: [],
    },
  },
  random: pick => ({
    entry: pick(['release', 'refund']), inputs: { secret: key(pick([1, 2, 3, 4])) },
  }),
};

const commit = (voter, salt, choice) =>
  digest(account(voter), key(salt), choice.toString(16).padStart(2, '0'), '00'.repeat(31));
const vote = (voter, sibling, salt, choice, time = DEADLINE - 1) => ({
  entry: 'vote',
  inputs: {
    secret: key(voter), salt: key(salt), choice: BigInt(choice), voter: account(voter),
    sibling: account(sibling), commitment: commit(voter, salt, choice),
  },
  time,
});
const bothVotes = [vote(1, 2, 5, 1), vote(2, 1, 6, 0)];
const count = {
  left: account(1), right: account(2), saltA: key(5), saltB: key(6),
  choiceA: 1n, choiceB: 0n, total: 1n,
};

const ballot = {
  name: 'Ballot',
  silent: [...bounded('yesCount = 0;', 'second', LATE), {
    text: 'votes.insert(who, disclose(commitment));', plant: 'the largest value refused in choice',
    reason: 'The contract takes only 0 and 1.',
  }, ...['choiceA', 'choiceB', 'total'].map(name => ({
    text: 'counted = true;', plant: `the largest value refused in ${name}`,
    reason: 'The contract takes only 0 and 1 for each choice, so the total is at most 2.',
  }))],
  noctium: 'examples/Ballot/Contract.lean',
  keys: { missing: literal(account(1)), other: literal(account(2)) },
  constructor: {
    types: { rootHash: bytes32, second: uint(64) },
    good: { rootHash: digest(account(1), account(2)), second: BigInt(DEADLINE) },
    breaks: Object.fromEntries(Object.entries(dates.breaks)
      .map(([text, change]) => [text, renamed(change, 'second')])),
    limits: dates.limits.map(change => renamed(change, 'second')),
  },
  entries: {
    vote: {
      types: {
        secret: bytes32, salt: bytes32, choice: uint(8), voter: bytes32, sibling: bytes32,
        commitment: bytes32,
      },
      inputs: vote(1, 2, 5, 1).inputs,
      time: DEADLINE - 1,
      before: [vote(2, 1, 6, 0)],
      breaks: {
        expired: { time: DEADLINE },
        identity: { inputs: { secret: key(3) } },
        'bad path': { inputs: { sibling: account(3) } },
        voted: { extra: [vote(1, 2, 5, 1)] },
        choice: { inputs: { choice: 2n, commitment: commit(1, 5, 2) } },
        commitment: { inputs: { commitment: key(0) } },
      },
      limits: [
        ...deadlines,
        ...[0, 1, 2].map(choice => (
          { inputs: { choice: BigInt(choice), commitment: commit(1, 5, choice) } })),
      ],
      missing: [{ inputs: vote(3, 1, 5, 1).inputs }],
      filled: bothVotes.map(first => ({ replaced: [first] })),
      others: [vote(1, 2, 7, 0).inputs],
      wide: [],
    },
    tally: {
      types: {
        left: bytes32, right: bytes32, saltA: bytes32, saltB: bytes32, choiceA: uint(8),
        choiceB: uint(8), total: uint(8),
      },
      inputs: count,
      time: DEADLINE,
      before: bothVotes,
      breaks: {
        'too early': { time: DEADLINE - 1 },
        'same voter': {
          deploy: { rootHash: digest(account(1), account(1)) }, inputs: { right: account(1) },
        },
        roster: { inputs: { left: account(2), right: account(1) } },
        counted: { extra: [{ entry: 'tally', inputs: count, time: DEADLINE }] },
        'choice A': { inputs: { choiceA: 2n, total: 2n } },
        'choice B': { inputs: { choiceB: 2n, total: 3n } },
        'opening A': { inputs: { saltA: key(6) } },
        'opening B': { inputs: { saltB: key(5) } },
        'wrong total': { inputs: { total: 2n } },
      },
      limits: [
        ...deadlines,
        ...[0, 1].flatMap(a => [0, 1].map(b => ({
          replaced: [vote(1, 2, 5, a), vote(2, 1, 6, b)],
          inputs: { choiceA: BigInt(a), choiceB: BigInt(b), total: BigInt(a + b) },
        }))),
      ],
      missing: [[], bothVotes.slice(0, 1), bothVotes.slice(1)].map(replaced => ({ replaced })),
      filled: [bothVotes, bothVotes.slice(0, 1), bothVotes.slice(1)].map(replaced => ({
        replaced, deploy: { rootHash: digest(account(2), account(1)) },
        inputs: {
          left: count.right, right: count.left, saltA: count.saltB, saltB: count.saltA,
          choiceA: count.choiceB, choiceB: count.choiceA,
        },
      })),
      wide: [],
    },
  },
  random: pick => {
    const rarely = value => pick([undefined, undefined, undefined, undefined, value]);
    const wrong = names => Object.fromEntries(names.map(name => [name, rarely(key(9))])
      .filter(([, value]) => value));
    if (pick([true, false])) {
      return { entry: 'tally', inputs: { ...count, ...wrong(['saltA', 'left']) } };
    }
    const [voter, sibling, salt, choice] = pick([[1, 2, 5, 1], [2, 1, 6, 0], [3, 1, 5, 1]]);
    const { entry, inputs } = vote(voter, sibling, salt, choice);
    return { entry, inputs: { ...inputs, ...wrong(['secret', 'commitment']) } };
  },
};

const ask = number => ({ entry: 'balanceOf', inputs: { account: number } });
const pause = signer => ({ entry: 'pause', inputs: { secret: key(signer) } });

const pausable = {
  name: 'Pausable',
  noctium: 'tests/compact/usual/Pausable/Contract.lean',
  keys: numbers('Uint<8>'),
  constructor: {
    types: { guardianHash: bytes32, holder: uint(8), supply: uint(32) },
    good: { guardianHash: account(1), holder: 7n, supply: 300n },
    breaks: {},
    limits: [],
  },
  entries: {
    balanceOf: {
      types: { account: uint(8) },
      inputs: ask(7n).inputs,
      before: [],
      breaks: { 'unknown account': { inputs: { account: 9n } } },
      limits: [0n, 1n, 4294967294n, 4294967295n].map(supply => ({ deploy: { supply } })),
      missing: [{ inputs: { account: 0n } }],
      filled: [10n, 9n].map(holder => ({ deploy: { holder }, inputs: { account: 9n } })),
      holds: ({ account: holder }) => ({ deploy: { holder } }),
      wide: powers(8, 16, 31).map(supply => ({ deploy: { supply } })),
    },
    pause: {
      types: { secret: bytes32 },
      inputs: pause(1).inputs,
      before: [ask(7n)],
      breaks: {
        'not the guardian': { inputs: { secret: key(2) } },
        'already paused': { extra: [pause(1)] },
      },
      limits: [],
      missing: [],
      filled: [],
      wide: [],
    },
  },
  random: pick => pick([ask(7n), ask(9n), pause(2), pause(1)]),
};

export const CONTRACTS = [token, owned, vault, escrow, ballot, pausable];
export { DEADLINE, commit, account, key };
