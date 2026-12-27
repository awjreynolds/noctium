import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdir, mkdtemp, rm, symlink } from 'node:fs/promises';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/zero-byte-fab-hash-to-curve.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }), /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')));
assert.equal(runtime.versionString, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
await mkdir(experiments, { recursive: true });
const scratch = await mkdtemp(join(experiments, '1626-zero-byte-curve-'));
try {
  const generated = join(scratch, 'compact');
  const source = fileURLToPath(new URL('./ZeroByteFabHashToCurve.compact', import.meta.url));
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  await mkdir(dirname(runtimeLink), { recursive: true });
  await symlink(runtimeDirectory, runtimeLink, 'dir');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')));
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const cases = [];
  for (const [count, flag] of [[257n, true], [258n, false]]) {
    const payload = { count, empty: new Uint8Array(0), flag };
    const context = runtime.createCircuitContext({
      circuitId: 'hash', contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: currentContractState.data, privateState: null,
    });
    const { result } = await contract.circuits.hash(context, payload);
    assert.equal(payload.empty.length, 0);
    assert.equal(result.length, 1);
    cases.push({ count: count.toString(), flag, emptyLength: payload.empty.length,
      x: result[0].x.toString(), y: result[0].y.toString() });
    await assert.rejects(async () => contract.circuits.hash(context, {
      ...payload, empty: Uint8Array.of(7),
    }));
  }
  assert.deepEqual(cases.map(({ x, y }) => [x, y]), [
    [
      '7293405061255706905995124724422205969895993230910572294346123173727927262413',
      '26405215965695172765118934672245014667258309460841524743533173292485908813947',
    ],
    [
      '29919341314530030300389415190420816677731006228740933595714589609802855289784',
      '25147143720696197052487689443146086602121303464633211501973178101965541705177',
    ],
  ]);
  assert.notDeepEqual([cases[0].x, cases[0].y], [cases[1].x, cases[1].y]);
  console.log(JSON.stringify({ compiler: '0.38.0', runtime: runtime.versionString,
    layout: ['Uint<16>', 'Bytes<0>', 'Boolean'], cases }));
} finally {
  await rm(scratch, { recursive: true, force: true });
}
