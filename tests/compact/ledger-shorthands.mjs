import assert from 'node:assert/strict';
import { readFileSync, readdirSync } from 'node:fs';
import { join } from 'node:path';
import { withCompact } from './support/compiler.mjs';

const contract = (write, increment, decrement, read) => `
  export ledger total: Uint<64>; export ledger count: Counter;
  export circuit write(x: Uint<64>): [] { ${write} }
  export circuit increment(): [] { ${increment} }
  export circuit decrement(): [] { ${decrement} }
  export circuit read(): Uint<64> { return ${read}; }
  export circuit readCount(): Uint<64> { return ${read.replace('total', 'count')}; }`;

await withCompact('ledger-shorthands', async ({ accepted, refused, load, runtime }) => {
  const short = accepted('short',
    contract('total = disclose(x);', 'count += 5;', 'count -= 2;', 'total'));
  const long = accepted('long', contract('total.write(disclose(x));', 'count.increment(5);',
    'count.decrement(2);', 'total.read()'));
  const circuits = readdirSync(join(short, 'zkir'));
  assert.deepEqual(circuits.toSorted(),
    ['decrement.zkir', 'increment.zkir', 'read.zkir', 'readCount.zkir', 'write.zkir']);
  for (const name of circuits) {
    assert.equal(readFileSync(join(short, 'zkir', name), 'utf8'),
      readFileSync(join(long, 'zkir', name), 'utf8'), name);
  }
  refused('assign-counter', 'export ledger count: Counter;'
    + 'export circuit f(): [] { count = 1; }',
  'operation = undefined for ledger field type Counter');

  const { Contract, ledger } = await load(short);
  const module = new Contract({});
  const wallet = '00'.repeat(32);
  let state = (await module.initialState(runtime.createConstructorContext(null, wallet)))
    .currentContractState.data;
  const call = async (name, ...inputs) => {
    const { context, result } = await module.circuits[name](runtime.createCircuitContext({
      circuitId: name, contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet, contractState: state, privateState: null,
    }), ...inputs);
    state = context.callContext.currentQueryContext.state;
    return result;
  };
  await call('write', 9n);
  await call('increment');
  await call('decrement');
  assert.deepEqual([ledger(state).total, ledger(state).count], [9n, 3n]);
  assert.deepEqual([await call('read'), await call('readCount')], [9n, 3n]);
  return { equalCircuits: circuits.length };
});
