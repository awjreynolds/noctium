import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/guarded-two-checkpoints.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments/1622');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'compact-two-checkpoints-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(projectRoot, 'tests/compact/GuardedTwoCheckpoints.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const key = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, key));
  const context = () => runtime.createCircuitContext({
    circuitId: 'apply', contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: key, contractState: currentContractState.data, privateState: null,
  });

  for (const firstEnabled of [false, true]) {
    for (const secondEnabled of [false, true]) {
      const { result, context: after } = await contract.circuits.apply(
        context(), firstEnabled, secondEnabled,
      );
      assert.equal(result, 3n);
      const values = ledger(after.callContext.currentQueryContext.state);
      assert.deepEqual(
        [values.firstMark, values.middleMark, values.lastMark], [1n, 2n, 3n],
      );
      let writes = 0;
      const ordered = after.callProofDataTrace.at(-1).publicTranscript.flatMap((op) => {
        if (op === 'ckpt') return ['checkpoint'];
        if (typeof op === 'object' && 'ins' in op) return [`write${++writes}`];
        return [];
      });
      assert.deepEqual(ordered, [
        'write1', ...(firstEnabled ? ['checkpoint'] : []),
        'write2', ...(secondEnabled ? ['checkpoint'] : []), 'write3',
      ]);
    }
  }
  console.log('Compact 0.38.0 matched all four ordered two-checkpoint traces and final states');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
