import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/discarded-witness-order.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
assert.equal(JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8')).version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const generated = mkdtempSync(join(experiments, 'discarded-witness-order-'));
try {
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk',
    join(projectRoot, 'tests/compact/DiscardedWitnessOrder.compact'), generated]);
  const info = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  const circuit = info.circuits.find(({ name }) => name === 'ordered');
  assert.deepEqual(circuit.arguments.map(({ type }) => type), [{ 'type-name': 'Uint', maxval: 255 }]);
  assert.deepEqual(circuit['result-type'], { 'type-name': 'Uint', maxval: 255 });

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const wallet = '00'.repeat(32);
  const replies = [];
  const contract = new Contract({
    observe: ({ privateState }, value) => {
      replies.push(value.toString());
      return [[...privateState, value.toString()], value + 20n];
    },
  });
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext([], wallet));
  const context = () => runtime.createCircuitContext({
    circuitId: 'ordered',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: [],
  });
  const result = await contract.circuits.ordered(context(), 7n);
  assert.equal(result.result, 7n);
  assert.deepEqual(replies, ['7', '8']);
  assert.deepEqual(result.context.callContext.currentPrivateState, ['7', '8']);

  const rejectedCalls = [];
  const notAField = /observe return value .*; expected value of type Field but received -1n$/;
  const invalid = new Contract({
    observe: ({ privateState }, value) => {
      rejectedCalls.push(value.toString());
      return [privateState, -1n];
    },
  });
  await assert.rejects(invalid.circuits.ordered(context(), 7n), notAField);
  assert.deepEqual(rejectedCalls, ['7'], 'bad first Field reply stops before the second request');

  const rejectedSecondCalls = [];
  const invalidSecond = new Contract({
    observe: ({ privateState }, value) => {
      rejectedSecondCalls.push(value.toString());
      return [privateState, rejectedSecondCalls.length === 1 ? 27n : -1n];
    },
  });
  await assert.rejects(invalidSecond.circuits.ordered(context(), 7n), notAField);
  assert.deepEqual(rejectedSecondCalls, ['7', '8'], 'bad second Field reply follows both requests in order');

  console.log('discarded witness order: observe(7), observe(8), typed Uint8 result 7; invalid replies reject after their request');
} finally {
  rmSync(generated, { recursive: true, force: true });
}
