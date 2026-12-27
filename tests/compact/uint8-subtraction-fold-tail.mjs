import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/uint8-subtraction-fold-tail.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const scratchRoot = join(root, 'build/experiments');
mkdirSync(scratchRoot, { recursive: true });
const scratch = mkdtempSync(join(scratchRoot, 'uint8-subtraction-fold-tail-'));
try {
  const source = join(root, 'tests/compact/Uint8SubtractionFoldTail.compact');
  const generated = join(scratch, 'compact');
  const compiled = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {
    cwd: root, encoding: 'utf8',
  });
  assert.equal(compiled.status, 0, compiled.stderr || compiled.stdout);
  assert.equal(existsSync(generated), true);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const wallet = '00'.repeat(32);
  const events = [];
  let items = [];
  const contract = new Contract({
    foldItems: ({ privateState }) => {
      events.push('foldItems');
      return [privateState, items];
    },
    afterFold: ({ privateState }, expected) => {
      events.push(['afterFold', expected]);
      return [privateState, []];
    },
  });
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const context = () => runtime.createCircuitContext({
    circuitId: 'run',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });
  const run = async (values) => {
    items = values.map(BigInt);
    events.length = 0;
    return contract.circuits.run(context());
  };

  assert.equal((await run([3, 4])).result, 0n);
  assert.deepEqual(events, ['foldItems', ['afterFold', 0n]]);
  assert.equal((await run([0, 0])).result, 7n);
  assert.deepEqual(events, ['foldItems', ['afterFold', 7n]]);
  for (const values of [[3, 5], [8, 0]]) {
    await assert.rejects(run(values), (error) => {
      assert.equal(error.message, 'failed assert: result of subtraction would be negative');
      return true;
    });
    assert.deepEqual(events, ['foldItems'], `afterFold must not run for ${values}`);
  }
  console.log(JSON.stringify({ version, success: ['[3,4] -> 0', '[0,0] -> 7'],
    failures: ['[3,5] -> second subtraction', '[8,0] -> first subtraction'],
    tailRequests: [1, 1, 0, 0] }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
