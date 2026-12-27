import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/zero-width-list-size.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'zero-width-list-size-'));
try {
  const source = join(root, 'tests/compact/ZeroWidthListSize.compact');
  const output = join(scratch, 'compact');
  const compiled = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, output], { encoding: 'utf8' });
  assert.equal(compiled.status, 0, compiled.stderr || compiled.stdout);

  const runtimeLink = join(output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(output, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  let state = currentContractState.data;
  const invoke = async name => {
    const call = await contract.circuits[name](runtime.createCircuitContext({
      circuitId: name,
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: state,
      privateState: null,
    }));
    state = call.context.callContext.currentQueryContext.state;
    return call.result;
  };
  const observations = [];
  observations.push({ stage: 'initial', isEmpty: await invoke('empty') });
  await invoke('push');
  observations.push({ stage: 'pushed', isEmpty: await invoke('empty') });
  await invoke('pop');
  observations.push({ stage: 'popped', isEmpty: await invoke('empty') });
  await invoke('pop');
  observations.push({ stage: 'poppedEmpty', isEmpty: await invoke('empty') });
  assert.deepEqual(observations, [
    { stage: 'initial', isEmpty: true },
    { stage: 'pushed', isEmpty: false },
    { stage: 'popped', isEmpty: true },
    { stage: 'poppedEmpty', isEmpty: true },
  ]);

  console.log(JSON.stringify({
    compiler,
    runtime: runtimePackage.version,
    sourceSha256: createHash('sha256').update(readFileSync(source)).digest('hex'),
    observations,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
