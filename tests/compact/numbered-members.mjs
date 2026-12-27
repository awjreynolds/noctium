import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/numbered-members.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimeArgument);
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/NumberedMembers.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'numbered-members-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtimeUrl = pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href;
  const contractUrl = pathToFileURL(join(generated, 'contract/index.js')).href;
  const { createCircuitContext, createConstructorContext, dummyContractAddress } = await import(runtimeUrl);
  const { Contract, ledger } = await import(contractUrl);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
  const initial = currentContractState.data;
  const invoke = async (name, state, n) => {
    const context = createCircuitContext({
      circuitId: name,
      contractAddress: dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: state,
      privateState: null,
    });
    const call = await contract.circuits[name](context, ...(n === undefined ? [] : [n]));
    return [call.result, call.context.callContext.currentQueryContext.state];
  };

  let state = initial;
  const step = async (name, key) => {
    const [result, next] = await invoke(name, state, key);
    state = next;
    return result;
  };
  const members = () => ledger(state).members;
  assert.equal(members().isEmpty(), true);
  await assert.rejects(() => step('add', 256n), /Uint|uint|255/, /expected a cell, received null/);
  await step('add', 7n);
  await step('add', 7n);
  await step('keep', 8n);
  await step('keep', 9n);
  await step('keep', 7n);
  assert.deepEqual(await step('inspect', 7n), [1n, 0n, true, false, 3n, true]);
  assert.deepEqual(new Map(members()), new Map([[7n, 0n], [8n, 1n], [9n, 1n]]));
  assert.deepEqual(await step('change', 7n), [5n, 4n, 12n, 9n]);
  assert.equal(members().member(7n), false);
  assert.equal(members().lessThan(9n), false);
  await assert.rejects(() => step('inspect', 7n), /expected a cell, received null/);
  await step('clear');
  assert.equal(members().read(), 0n);
  assert.deepEqual([...members()], []);
  console.log('NumberedSet passed all 15 operations, duplicate keys, shared numbers and missing lookup');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
