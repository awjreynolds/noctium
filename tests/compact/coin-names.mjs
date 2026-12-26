import assert from 'node:assert/strict';
import { withCompact } from './support/compiler.mjs';

const coin = 'x: ShieldedCoinInfo';
const here = 'right<ZswapCoinPublicKey, ContractAddress>(kernel.self())';
const storage = [
  ['cell', 'ShieldedCoinInfo', 'cell.writeCoin', `disclose(x), ${here}`, 'cell.write(disclose(x))'],
  ['coins', 'Set<ShieldedCoinInfo>', 'coins.insertCoin', `disclose(x), ${here}`,
    'coins.insert(disclose(x))'],
  ['purses', 'Map<Field, ShieldedCoinInfo>', 'purses.insertCoin', `1, disclose(x), ${here}`,
    'purses.insert(1 as Field, disclose(x))'],
  ['queue', 'List<ShieldedCoinInfo>', 'queue.pushFrontCoin', `disclose(x), ${here}`,
    'queue.pushFront(disclose(x))'],
];

await withCompact('coin-names', async ({ accepted, refused, load, runtime }) => {
  for (const [field, type, name, inputs] of storage) {
    refused(name, `export ledger ${field}: ${type};
      export circuit store(${coin}): [] { ${name}(${inputs}); }`,
    `operation ${name.split('.')[1]} undefined for ledger field type`);
  }
  for (const name of ['sendImmediateShielded', 'mergeCoinImmediate']) {
    refused(name, `export circuit use(${coin}): [] { ${name}(disclose(x), disclose(x)); }`,
      `unbound identifier ${name}`);
  }
  refused('QualifiedShieldedCoinInfo', 'export ledger held: QualifiedShieldedCoinInfo;',
    'unbound identifier QualifiedShieldedCoinInfo');

  const output = accepted('ordinary', `
    ${storage.map(([field, type]) => `export ledger ${field}: ${type};`).join('\n')}
    export circuit store(${coin}): [] { ${storage.map(entry => `${entry[4]};`).join(' ')} }`);
  const { Contract, ledger } = await load(output);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const held = { nonce: new Uint8Array(32).fill(1), color: new Uint8Array(32).fill(2), value: 7n };
  const { currentContractState } =
    await contract.initialState(runtime.createConstructorContext(null, wallet));
  const { context } = await contract.circuits.store(runtime.createCircuitContext({
    circuitId: 'store', contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data, privateState: null,
  }), held);
  const after = ledger(context.callContext.currentQueryContext.state);
  assert.deepEqual([after.cell, [...after.coins], after.purses.lookup(1n), [...after.queue]],
    [held, [held], held, [held]]);
  return { refused: storage.length + 3, storedWithTheOrdinaryOperation: storage.length };
});
