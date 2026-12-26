import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/finite-range-shadow-replay.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/2155-finite-range-shadow-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/FiniteRangeShadowReplay.compact');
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
  const contract = new Contract({
    visit: ({ privateState }, index, offset) => {
      const value = index + offset + (failSecond && calls.length === 1 ? 1n : 0n);
      calls.push([index.toString(), offset.toString()]);
      replies.push(value.toString());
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
  assert.equal(acceptedResult, 7n);
  assert.deepEqual(calls, [['1', '11'], ['2', '11'], ['7', '11']]);
  assert.deepEqual(replies, ['12', '13', '18']);
  const accepted = { calls: [...calls], replies: [...replies], result: acceptedResult.toString() };

  failSecond = true;
  calls.length = 0;
  replies.length = 0;
  let diagnostic;
  try {
    await invoke();
    assert.fail('second reply 14 must fail before the third callback');
  } catch (error) {
    assert.match(String(error), /shadow value/);
    diagnostic = String(error).split('\n')[0];
  }
  assert.deepEqual(calls, [['1', '11'], ['2', '11']]);
  assert.deepEqual(replies, ['12', '14']);
  const rejected = { calls: [...calls], replies: [...replies], diagnostic };

  console.log(JSON.stringify({ compiler, runtime: runtime.versionString, accepted, rejected }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
