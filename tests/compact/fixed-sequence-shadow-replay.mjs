import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/fixed-sequence-shadow-replay.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/2168-fixed-sequence-shadow-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/FixedSequenceShadowReplay.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const info = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  const runInfo = info.circuits.find(({ name }) => name === 'run');
  assert.deepEqual(runInfo.arguments, []);
  assert.deepEqual(runInfo['result-type'], { 'type-name': 'Field' });

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const calls = [];
  const replies = [];
  let failSecond = false;
  let privateCompletions = 0;
  const contract = new Contract({
    shadowItems: ({ privateState }, seed) => {
      calls.push(['shadowItems', seed.toString()]);
      replies.push(['shadowItems', ['4', '5']]);
      return [privateState, [4n, 5n]];
    },
    shadowVisit: ({ privateState }, item, outer) => {
      calls.push(['shadowVisit', item.toString(), outer.toString()]);
      const value = failSecond && item === 5n ? 0n : item + outer;
      replies.push(['shadowVisit', value.toString()]);
      return [privateState, value];
    },
  });
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext([], wallet));
  const invoke = () => contract.circuits.run(runtime.createCircuitContext({
    circuitId: 'run',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: [],
  }));

  const acceptedResult = (await invoke()).result;
  privateCompletions += 1;
  assert.equal(acceptedResult, 7n);
  assert.deepEqual(calls, [['shadowItems', '7'], ['shadowVisit', '4', '7'], ['shadowVisit', '5', '7']]);
  assert.deepEqual(replies, [['shadowItems', ['4', '5']], ['shadowVisit', '11'], ['shadowVisit', '12']]);
  const accepted = { calls: [...calls], replies: [...replies], result: acceptedResult.toString() };

  failSecond = true;
  calls.length = 0;
  replies.length = 0;
  let diagnostic;
  try {
    await invoke();
    privateCompletions += 1;
    assert.fail('zero second reply must reject before circuit completion');
  } catch (error) {
    assert.match(String(error), /sequence shadow value/);
    diagnostic = String(error).split('\n')[0];
  }
  assert.equal(privateCompletions, 1);
  assert.deepEqual(calls, [['shadowItems', '7'], ['shadowVisit', '4', '7'], ['shadowVisit', '5', '7']]);
  assert.deepEqual(replies, [['shadowItems', ['4', '5']], ['shadowVisit', '11'], ['shadowVisit', '0']]);
  const rejected = { calls: [...calls], replies: [...replies], diagnostic, privateCompletion: false };

  console.log(JSON.stringify({ compiler, runtime: runtime.versionString, accepted, rejected }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
