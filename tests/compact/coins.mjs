import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath, mode] = process.argv.slice(2);
assert.ok(compactc && runtimePath && [undefined, '--write'].includes(mode),
  'usage: node tests/compact/coins.mjs <compactc-0.38.0> <compact-runtime-0.23.0> [--write]');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }), /^0\.38\.0 \(d542da7d7/);
const runtime = await import(pathToFileURL(join(runtimePath, 'dist/index.js')));
assert.equal(runtime.versionString, '0.23.0');

const fixture = new URL('../fixtures/coins/compact-0.38.0.json', import.meta.url);
const scratch = mkdtempSync(join(tmpdir(), 'noctium-coins-'));
try {
  const generated = join(scratch, 'compact');
  const source = fileURLToPath(new URL('./Coins.compact', import.meta.url));
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);
  const link = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(link), { recursive: true });
  symlinkSync(runtimePath, link, 'dir');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')));

  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const own = '04'.repeat(32);
  const bytes = (byte) => new Uint8Array(32).fill(byte);
  const toHex = (value) => Buffer.from(value).toString('hex');
  const serialized = (data) => {
    const snapshot = new runtime.ContractState();
    snapshot.data = data;
    return toHex(snapshot.serialize());
  };
  const { currentContractState } =
    await contract.initialState(runtime.createConstructorContext(null, wallet));
  const states = { start: currentContractState.data };
  const call = (circuitId, before, args) =>
    contract.circuits[circuitId](runtime.createCircuitContext({
      circuitId, contractAddress: own, coinPublicKeyOrZswapState: wallet,
      contractState: states[before], privateState: null,
    }), ...args);
  const plain = (value) => value instanceof Uint8Array ? toHex(value)
    : typeof value === 'bigint' ? value.toString()
    : value && typeof value === 'object'
      ? Object.fromEntries(Object.entries(value).map(([name, item]) => [name, plain(item)]))
      : value;
  const cases = [];
  const run = async (name, circuitId, before, ...args) => {
    const { result, context } = await call(circuitId, before, args);
    const { state, effects } = context.callContext.currentQueryContext;
    states[name] = state;
    cases.push({
      name, circuit: circuitId, before, arguments: args.map(plain), state: serialized(state),
      nullifiers: [...effects.claimedNullifiers].sort(),
      receives: [...effects.claimedShieldedReceives].sort(),
      spends: [...effects.claimedShieldedSpends].sort(),
      result: /^(pay|mergeReceived$)/.test(circuitId) ? plain(result) : null,
    });
  };

  const coin = (nonce, color, value) => ({ nonce: bytes(nonce), color: bytes(color), value });
  await run('one', 'deposit', 'start', coin(2, 0, 5n), bytes(7));
  await run('two', 'deposit', 'one', coin(3, 0, 7n), bytes(8));
  await run('foreign', 'store', 'two', coin(4, 1, (1n << 104n) + 1n));
  for (const [name, isContract, recipient] of [['self', true, 4], ['other', true, 9], ['user', false, 4]]) {
    for (const amount of [0n, 2n, 5n]) {
      if (name !== 'self') {
        await run(`${name}-${amount}`, 'pay', 'two', bytes(7), bytes(1), amount, isContract, bytes(recipient));
      }
      await run(`anyone-${name}-${amount}`, 'payAnyone', 'two',
        bytes(7), bytes(1), bytes(2), amount, isContract, bytes(recipient));
      await run(`received-${name}-${amount}`, 'payReceived', 'two',
        coin(6, 0, 5n), bytes(1), bytes(2), amount, isContract, bytes(recipient));
    }
  }
  for (const amount of [0n, 2n, 5n]) {
    await run(`two-parts-${amount}`, 'inTwoParts', 'two',
      coin(5, 0, 3n), coin(6, 0, 5n), amount, bytes(9));
    await run(`split-${amount}`, 'split', 'two', bytes(7), bytes(1), bytes(2), amount);
    for (const through of ['throughCell', 'throughMap', 'throughList']) {
      await run(`${through}-${amount}`, through, 'two', coin(6, 0, 5n), amount, bytes(9));
    }
  }
  await run('merged', 'merge', 'two', bytes(7), bytes(8), bytes(9));
  await run('merged-reversed', 'merge', 'two', bytes(8), bytes(7), bytes(9));
  await run('merged-received', 'mergeReceived', 'two', coin(6, 0, 7n), bytes(7));
  await run('read-back', 'readBack', 'two', coin(5, 0, 5n), bytes(9));
  await run('minted', 'mint', 'start', bytes(5), bytes(2), 12n);

  const refusals = [];
  for (const [circuitId, before, message, ...args] of [
    ['deposit', 'two', 'unexpected color', coin(5, 1, 5n), bytes(1)],
    ['deposit', 'two', 'used key', coin(5, 0, 5n), bytes(7)],
    ['readBack', 'two', 'used key', coin(5, 0, 5n), bytes(7)],
    ['pay', 'two', 'result of subtraction would be negative', bytes(7), bytes(1), 6n, true, bytes(9)],
    ...[true, false].map((isContract) => [
      'payAnyone', 'two', 'result of subtraction would be negative',
      bytes(7), bytes(1), bytes(2), 6n, isContract, bytes(4)]),
    ...[[true, 4], [true, 9], [false, 4]].map(([isContract, recipient]) => [
      'payReceived', 'two', 'result of subtraction would be negative',
      coin(6, 0, 5n), bytes(1), bytes(2), 6n, isContract, bytes(recipient)]),
    ['merge', 'two', 'index out of bounds', bytes(7), bytes(7), bytes(9)],
    ['mergeReceived', 'two', 'cast from Field or Uint value to smaller Uint value failed',
      coin(6, 0, (1n << 128n) - 5n), bytes(7)],
    ['mergeReceived', 'two', 'Can only merge coins of the same color',
      coin(6, 1, 7n), bytes(7)],
  ]) {
    await assert.rejects(call(circuitId, before, args), (error) => {
      assert.ok(String(error).includes(message), `${circuitId}: ${error}`);
      return true;
    });
    refusals.push({ circuit: circuitId, before, arguments: args.map(plain) });
  }

  const output = `${JSON.stringify({
    compiler: '0.38.0', runtime: runtime.versionString, start: serialized(states.start), cases, refusals,
  }, null, 2)}\n`;
  if (mode === '--write') {
    mkdirSync(new URL('.', fixture), { recursive: true });
    writeFileSync(fixture, output);
  } else {
    assert.equal(output, readFileSync(fixture, 'utf8'));
  }
  console.log(`coins: ${cases.length} calls and ${refusals.length} refusals match`);
} finally {
  rmSync(scratch, { recursive: true });
}
