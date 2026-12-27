import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/typed-octet-cast.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'typed-octet-cast-'));
const source = name => join(root, `tests/compact/${name}.compact`);
const sourceSha256 = name => createHash('sha256').update(readFileSync(source(name))).digest('hex');
const compile = name => {
  const output = join(scratch, name);
  const result = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source(name), output], { encoding: 'utf8' });
  return { output, status: result.status, diagnostic: (result.stderr || result.stdout).trim() };
};
try {
  const accepted = compile('TypedOctetCast');
  assert.equal(accepted.status, 0, accepted.diagnostic);
  const rejected = compile('TypedOctetCastInvalid');
  assert.equal(rejected.status, 255);
  assert.match(rejected.diagnostic,
    /TypedOctetCastInvalid\.compact line 5 char 10:\s+cannot cast from type Bytes<3> to type Vector<3, Uint<4>>/);
  assert.equal(existsSync(rejected.output), false);

  const runtimeLink = join(accepted.output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(accepted.output, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const context = runtime.createCircuitContext({
    circuitId: 'inspect',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });
  const { result } = await contract.circuits.inspect(context, Uint8Array.of(0, 128, 255));
  assert.deepEqual(result, [[0n, 128n, 255n], [0n, 128n, 255n], Uint8Array.of(0, 128, 255)]);

  const shortContext = runtime.createCircuitContext({
    circuitId: 'inspect',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });
  await assert.rejects(() => contract.circuits.inspect(shortContext, Uint8Array.of(0, 128)));
  assert.deepEqual(shortContext.callProofDataTrace, []);

  console.log(JSON.stringify({
    compiler,
    runtime: runtimePackage.version,
    sources: Object.fromEntries(['TypedOctetCast', 'TypedOctetCastInvalid']
      .map(name => [name, sourceSha256(name)])),
    input: [0, 128, 255],
    vector: result[0].map(String),
    tuple: result[1].map(String),
    roundTrip: Array.from(result[2]),
    widthRejection: { input: [0, 128], noProofTrace: true },
    rejection: { diagnostic: rejected.diagnostic, outputDirectoryAbsent: true },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
