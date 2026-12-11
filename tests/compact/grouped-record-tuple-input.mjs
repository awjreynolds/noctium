import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/grouped-record-tuple-input.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');

const runtimeDirectory = resolve(runtimeArgument);
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.36\.1 \(7fa3a117c/, `unexpected Compact compiler: ${compilerVersion}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1604-grouped-record-tuple-'));

try {
  const generated = join(scratch, 'compact');
  const source = join(projectRoot, 'tests/compact/GroupedRecordTupleInput.compact');
  execFileSync(compactc, ['--skip-zk', source, generated], { encoding: 'utf8' });
  const info = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  assert.equal(info['compiler-commit'], '7fa3a117c5e7efe9d2c51da04263e5f0b3509144');
  const compare = info.circuits.find((circuit) => circuit.name === 'compare');
  assert.deepEqual(compare.arguments, [{
    name: 'pair',
    type: {
      'type-name': 'Tuple',
      types: [
        {
          'type-name': 'Struct',
          name: 'Packet',
          elements: [
            { name: 'enabled', type: { 'type-name': 'Boolean' } },
            { name: 'values', type: {
              'type-name': 'Vector', length: 2, type: { 'type-name': 'Uint', maxval: 255 },
            } },
          ],
        },
        { 'type-name': 'Uint', maxval: 255 },
      ],
    },
  }]);

  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.21.0');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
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

  const baseline = { enabled: false, values: [0n, 0n] };
  const replacement = { enabled: true, values: [0n, 255n] };
  for (const pair of [[baseline, 0n], [replacement, 7n]]) {
    const result = await contract.circuits.compare(context(), pair);
    assert.deepEqual(result.result, [baseline, pair]);
  }
  await assert.rejects(contract.circuits.compare(context(), [replacement]));
  await assert.rejects(contract.circuits.compare(context(), [
    { enabled: true, values: [0n] }, 7n,
  ]));
  console.log(JSON.stringify({
    compiler: compilerVersion,
    runtime: runtime.versionString,
    accepted: ['all default', 'enabled=true, values=[0,255], suffix=7'],
    rejected: ['short tuple', 'short vector'],
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
