import assert from 'node:assert/strict';
import { withCompact } from './support/compiler.mjs';

const zero = 'default<Bytes<32>>';
const refusals = {
  blockTimeLessThan: 'assert(kernel.blockTimeLessThan(1), "x");',
  blockTimeGreaterThan: 'assert(kernel.blockTimeGreaterThan(1), "x");',
  self: 'kernel.self();',
  checkpoint: 'kernel.checkpoint();',
  claimContractCall: `kernel.claimContractCall(${zero}, ${zero}, 0 as Field);`,
  claimUnshieldedCoinSpend: `kernel.claimUnshieldedCoinSpend(left<Bytes<32>, Bytes<32>>(${zero}),
    left<ContractAddress, UserAddress>(default<ContractAddress>), 1);`,
  claimZswapCoinReceive: `kernel.claimZswapCoinReceive(${zero});`,
  claimZswapCoinSpend: `kernel.claimZswapCoinSpend(${zero});`,
  claimZswapNullifier: `kernel.claimZswapNullifier(${zero});`,
  mintShielded: `kernel.mintShielded(${zero}, 1);`,
  mintUnshielded: `kernel.mintUnshielded(${zero}, 1);`,
  incUnshieldedInputs: `receiveUnshielded(${zero}, 1);`,
};
const contract = (statement, declarations = '') =>
  `export ledger total: Uint<64>; export ledger count: Counter; ${declarations}
  constructor() { ${statement} } export circuit f(): [] { count += 1; }`;

await withCompact('constructor-refusals', async ({ accepted, refused, load, runtime }) => {
  for (const [name, statement] of Object.entries(refusals)) {
    refused(name, contract(statement), `constructor cannot call kernel.${name} but does so`);
  }
  refused('through-circuit', contract('helper();', 'circuit helper(): [] { kernel.checkpoint(); }'),
    'called via constructor -> helper -> kernel.checkpoint');
  refused('event', contract(`emit(ShieldedSpend { nullifier: ${zero} });`),
    'constructor cannot');
  refused('contract-call', 'contract Other { circuit go(): []; } export ledger total: Uint<64>;'
    + 'constructor(other: Other) { disclose(other).go(); } export circuit f(): [] { total = 1; }',
  'constructor cannot call circuit go from external contract Other');

  accepted('other-operations', contract(`count += 2; count -= 1; members.insert(5); members.remove(5);
    amounts.insert(1, 2); amounts.insert(3, 4); amounts.remove(1); members.insert(6);
    assert(members.member(6) && amounts.lookup(3) == 4 && total == 0, "state"); members.resetToDefault();`,
  'ledger members: Set<Uint<8>>; ledger amounts: Map<Uint<8>, Uint<8>>;'));

  const { Contract, ledger } = await load(accepted('allowed', contract(
    'total = disclose(amount()); count += 5; assert(!kernel.caller().is_some, "a caller");',
    'witness amount(): Uint<64>;')));
  const deployed = new Contract({ amount: ({ privateState }) => [privateState, 7n] });
  const { currentContractState } = await deployed.initialState(
    runtime.createConstructorContext(null, '00'.repeat(32)));
  const state = ledger(currentContractState.data);
  assert.deepEqual([state.total, state.count], [7n, 5n]);
  return { refused: Object.keys(refusals).length + 3, allowed: ['witness', 'counter', 'caller', 'other operations'] };
});
