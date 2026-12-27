import assert from 'node:assert/strict';
import { withCompact } from './support/compiler.mjs';

const layouts = [['numbers', 'Field'], ['rows', 'Row'], ['sets', 'Set<Field>'],
  ['lists', 'List<Field>'], ['counters', 'Counter'], ['trees', 'MerkleTree<2, Field>']];
const field = ([name, value]) => `export ledger ${name}:
  Map<Bytes<32>, Map<Bytes<32>, Map<Bytes<32>, ${value}>>>;`;
const open = ([name]) => `${name}.insertDefault(a); ${name}.lookup(a).insertDefault(b);
  ${name}.lookup(a).lookup(b).insertDefault(c);`;

await withCompact('three-key-values', async ({ accepted, load, runtime }) => {
  const output = accepted('nested', `struct Row { amount: Field; }
    ${layouts.map(field).join('\n')}
    export circuit open(x: Bytes<32>, y: Bytes<32>, z: Bytes<32>): [] {
      const a = disclose(x); const b = disclose(y); const c = disclose(z);
      ${layouts.map(open).join('\n')}
    }
    export circuit fill(x: Bytes<32>, y: Bytes<32>, z: Bytes<32>, n: Field): [] {
      const a = disclose(x); const b = disclose(y); const c = disclose(z); const v = disclose(n);
      numbers.lookup(a).lookup(b).insert(c, v);
      rows.lookup(a).lookup(b).insert(c, Row { amount: v });
      sets.lookup(a).lookup(b).lookup(c).insert(v);
      lists.lookup(a).lookup(b).lookup(c).pushFront(v);
      counters.lookup(a).lookup(b).lookup(c).increment(1);
      trees.lookup(a).lookup(b).lookup(c).insert(v);
    }`);
  const { Contract, ledger } = await load(output);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const [a, b, c, other] = [1, 2, 3, 4].map(byte => new Uint8Array(32).fill(byte));
  let state = (await contract.initialState(runtime.createConstructorContext(null, wallet)))
    .currentContractState.data;
  const call = async (name, ...inputs) => {
    const { context } = await contract.circuits[name](runtime.createCircuitContext({
      circuitId: name, contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet, contractState: state, privateState: null,
    }), ...inputs);
    state = context.callContext.currentQueryContext.state;
  };
  await call('open', a, b, c);
  await call('open', other, b, c);
  await call('fill', a, b, c, 7n);
  await assert.rejects(call('fill', a, other, c, 8n));
  const at = (name, owner) => ledger(state)[name].lookup(owner).lookup(b).lookup(c);
  assert.deepEqual([at('numbers', a), at('numbers', other)], [7n, 0n]);
  assert.deepEqual([at('rows', a), at('rows', other)], [{ amount: 7n }, { amount: 0n }]);
  assert.deepEqual([[...at('sets', a)], [...at('sets', other)]], [[7n], []]);
  assert.deepEqual([[...at('lists', a)], [...at('lists', other)]], [[7n], []]);
  assert.deepEqual([at('counters', a).read(), at('counters', other).read()], [1n, 0n]);
  assert.deepEqual([at('trees', a).firstFree(), at('trees', other).firstFree()], [1n, 0n]);
  return { valuesUnderThreeKeys: layouts.map(([, value]) => value) };
});
