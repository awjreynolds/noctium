import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/selected-record-assertion.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.36\.1 \(7fa3a117c/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1603-selected-record-assertion-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(projectRoot, 'tests/compact/SelectedRecordAssertion.compact');
  execFileSync(compactc, ['--skip-zk', source, generated], { encoding: 'utf8' });
  const info = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  assert.equal(info['compiler-commit'], '7fa3a117c5e7efe9d2c51da04263e5f0b3509144');
  assert.deepEqual(info.circuits.find((circuit) => circuit.name === 'compare').arguments, [
    { name: 'choice', type: { 'type-name': 'Boolean' } },
    { name: 'firstAllowed', type: { 'type-name': 'Boolean' } },
    { name: 'secondAllowed', type: { 'type-name': 'Boolean' } },
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.21.0');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const effects = [];
  const contract = new Contract({
    markLeft: ({ privateState }) => {
      effects.push('left');
      return [privateState, 7n];
    },
    markRight: ({ privateState }) => {
      effects.push('right');
      return [privateState, 9n];
    },
  });
  const walletKey = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, walletKey));
  const context = () => runtime.createCircuitContext({
    circuitId: 'compare',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: currentContractState.data,
    privateState: null,
  });
  const compare = (choice, first, second) =>
    contract.circuits.compare(context(), choice, first, second);

  assert.equal((await compare(true, true, false)).result, 7n);
  assert.deepEqual(effects.splice(0), ['left']);
  assert.equal((await compare(false, false, true)).result, 9n);
  assert.deepEqual(effects.splice(0), ['right']);
  await assert.rejects(compare(true, false, true), /left record denied/);
  assert.deepEqual(effects.splice(0), []);
  await assert.rejects(compare(false, true, false), /right record denied/);
  assert.deepEqual(effects.splice(0), []);
  console.log(JSON.stringify({
    compiler: compilerVersion,
    runtime: runtime.versionString,
    accepted: ['left returns 7, only left effect', 'right returns 9, only right effect'],
    rejected: ['selected left assertion', 'selected right assertion'],
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
