import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/opaque-module-cells.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const runtimeDirectory = resolve(runtimeArgument);
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/,
  `expected pinned Compact 0.38.0 compiler, got ${compilerVersion}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0', 'expected pinned Compact runtime 0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(projectRoot, 'tests/compact/OpaqueModuleCells.compact');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'opaque-module-cells-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {
    cwd: projectRoot,
    encoding: 'utf8',
  });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const text = 'A\0B';
  const bytes = Uint8Array.of(0, 255, 0, 1);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet), text, bytes,
  );
  const initialState = currentContractState.data;
  const cells = ledger(initialState);
  assert.equal(cells.text_value, text);
  assert.deepEqual([...cells.bytes_value], [...bytes]);
  assert.equal(cells.directText, text);
  assert.deepEqual([...cells.directBytes], [...bytes]);

  const contextFor = (circuitId, contractState = initialState) => runtime.createCircuitContext({
    circuitId,
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState,
    privateState: null,
  });
  const textRead = await contract.circuits.text_read(contextFor('text_read'));
  const bytesRead = await contract.circuits.bytes_read(contextFor('bytes_read'));
  assert.equal(textRead.result, text);
  assert.deepEqual([...bytesRead.result], [...bytes]);

  const [textHash, directTextHash] = await Promise.all([
    contract.circuits.text_hash(contextFor('text_hash')),
    contract.circuits.directTextHash(contextFor('directTextHash')),
  ]);
  const [bytesHash, directBytesHash] = await Promise.all([
    contract.circuits.bytes_hash(contextFor('bytes_hash')),
    contract.circuits.directBytesHash(contextFor('directBytesHash')),
  ]);
  assert.equal(textHash.result, directTextHash.result);
  assert.equal(bytesHash.result, directBytesHash.result);

  // Compact hashes the supplied bytes directly. Noctium hashes the encoded
  // nonempty FAB atom. Keep both vectors so raw parity cannot be inferred.
  const encodedBytes = Uint8Array.of(...bytes, 1);
  const encoded = await contract.initialState(
    runtime.createConstructorContext(null, wallet), text, encodedBytes,
  );
  const encodedState = encoded.currentContractState.data;
  const encodedHash = await contract.circuits.bytes_hash(contextFor('bytes_hash', encodedState));
  const encodedDirect = await contract.circuits.directBytesHash(contextFor('directBytesHash', encodedState));
  assert.equal(encodedHash.result, encodedDirect.result);
  assert.equal(bytesHash.result, 49167104757628121071352926025422038687503644974786430215210367604432277057487n);
  assert.equal(encodedHash.result, 37463475219758322246677059297871594796070440064064329547993867733481710844423n);

  console.log(JSON.stringify({
    fixture: 'OpaqueModuleCells',
    compact: compilerVersion,
    runtime: runtimePackage.version,
    text,
    bytes: [...bytes],
    textHash: textHash.result.toString(),
    bytesHash: bytesHash.result.toString(),
    encodedBytes: [...encodedBytes],
    encodedBytesHash: encodedHash.result.toString(),
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
