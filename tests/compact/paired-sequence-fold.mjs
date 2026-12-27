import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/paired-sequence-fold.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimePath);
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }), /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/PairedSequenceFold.compact');
const scratchRoot = join(root, 'build/experiments');
mkdirSync(scratchRoot, { recursive: true });
const scratch = mkdtempSync(join(scratchRoot, 'paired-sequence-fold-'));
try {
  const generated = join(scratch, 'generated');
  const compiled = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { cwd: root, encoding: 'utf8' });
  assert.equal(compiled.status, 0, `Compact compilation failed:\n${compiled.stderr || compiled.stdout}`);

  const unequalSource = join(scratch, 'unequal.compact');
  writeFileSync(unequalSource, `${readFileSync(source, 'utf8')}\n
export circuit unequal(): Field {
  return disclose(fold((acc, left, right) => acc + (left as Field) + (right as Field),
    foldSeed(), foldLeft(), [3 as Uint<8>]));
}\n`);
  const unequalOutput = join(scratch, 'unequal');
  const unequal = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', unequalSource, unequalOutput],
    { cwd: root, encoding: 'utf8' });
  assert.ifError(unequal.error);
  assert.ok(unequal.status > 0, 'unequal sequence lengths must fail at source compilation');
  assert.match(`${unequal.stderr}${unequal.stdout}`.trim(),
    /^Exception: unequal\.compact line 17 char 19:\r?\n  mismatch in fold-argument vector lengths$/);
  assert.equal(existsSync(unequalOutput), false, 'unequal fold must not emit output');

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const order = [];
  const contract = new Contract({
    foldSeed: ({ privateState }) => {
      order.push('seed');
      return [privateState, 7n];
    },
    foldLeft: ({ privateState }) => {
      order.push('left');
      return [privateState, [1n, 2n]];
    },
    foldRight: ({ privateState }) => {
      order.push('right');
      return [privateState, [3n, 4n]];
    },
  });
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext([], wallet));
  const { result } = await contract.circuits.run(runtime.createCircuitContext({
    circuitId: 'run',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: [],
  }));
  assert.equal(result, 758n);
  assert.deepEqual(order, ['seed', 'left', 'right']);
  console.log(JSON.stringify({ result: result.toString(), order, unequalLengths: 'rejected' }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
