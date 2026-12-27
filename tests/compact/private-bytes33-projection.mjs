import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/private-bytes33-projection.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
assert.equal(runtime.versionString, '0.23.0');

const fixtures = dirname(fileURLToPath(import.meta.url));
const source = join(fixtures, 'PrivateBytes33Projection.compact');
const experiments = resolve(fixtures, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'private-bytes33-projection-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);

  const sourceText = readFileSync(source, 'utf8');
  const undisclosedText = sourceText.replace('disclose(payload[32])', 'payload[32]');
  assert.notEqual(undisclosedText, sourceText);
  const undisclosedSource = join(scratch, 'UndisclosedBytes33Projection.compact');
  writeFileSync(undisclosedSource, undisclosedText);
  const undisclosed = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', undisclosedSource, join(scratch, 'undisclosed')], { encoding: 'utf8' });
  assert.ifError(undisclosed.error);
  assert.ok(undisclosed.status > 0, 'Compact accepted an undisclosed private byte');
  assert.match(undisclosed.stderr, /disclos/i);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({
    readPayload: ({ privateState }) => [privateState, privateState],
  });
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const project = (payload) => contract.circuits.project(runtime.createCircuitContext({
    circuitId: 'project',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: payload,
  }));

  const cases = [];
  for (const tail of [[0xa5, 0x5a], [0x00, 0xff]]) {
    const payload = Uint8Array.from([...Array.from({ length: 31 }, (_, index) => index), ...tail]);
    const { result } = await project(payload);
    assert.deepEqual(result, [30n, ...tail.map(BigInt)]);
    cases.push({ payload: Array.from(payload), result: result.map(Number) });
  }
  await assert.rejects(async () => project(Uint8Array.from(cases[0].payload.slice(0, -1))),
    /expected value of type Bytes<33>/);

  console.log(JSON.stringify({ compiler, runtime: runtime.versionString, cases }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
