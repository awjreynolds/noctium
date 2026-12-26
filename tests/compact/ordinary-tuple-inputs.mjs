import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { basename, dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/ordinary-tuple-inputs.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimePath);

const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/, `unexpected Compact compiler: ${compilerVersion}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1506-ordinary-tuple-inputs-'));

try {
  const generated = join(scratch, 'compact');
  const source = join(projectRoot, 'tests/compact/OrdinaryTupleInputs.compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  const invalidSource = join(projectRoot, 'tests/compact/OrdinaryTupleInputsInvalid.compact');
  const invalidGenerated = join(scratch, 'compact-rejected');
  const rejected = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', invalidSource, invalidGenerated], {
    encoding: 'utf8',
  });
  const rejectedDiagnostic = `${rejected.stderr}${rejected.stdout}`.trim();
  assert.equal(rejected.status, 255, rejectedDiagnostic);
  assert.match(rejectedDiagnostic,
    /OrdinaryTupleInputsInvalid\.compact line 5 char 20:\s+index 2 is out-of-bounds for a tuple of length 2/);
  assert.equal(existsSync(invalidGenerated), false);

  const interfaceInfo = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  assert.equal(interfaceInfo['compiler-commit'], 'd542da7d7b9ea109ecf73f44eca43e7bdeedcc56');
  const projection = interfaceInfo.circuits.find((circuit) => circuit.name === 'tupleProjection');
  assert.deepEqual(projection.arguments, [{
    name: 'pair',
    type: {
      'type-name': 'Tuple',
      types: [{ 'type-name': 'Uint', maxval: 255 }, { 'type-name': 'Boolean' }],
    },
  }]);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, walletKey),
  );
  const context = runtime.createCircuitContext({
    circuitId: 'tupleProjection',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: currentContractState.data,
    privateState: null,
  });

  const projected = await contract.circuits.tupleProjection(context, [173n, true]);
  assert.deepEqual(projected.result, [173n, true]);
  await assert.rejects(
    async () => contract.circuits.tupleProjection(context, [256n, true]),
    /tupleProjection argument 1 .*; expected value of type \[Uint<0\.\.256>, Boolean\] but received \[ 256n, true \]$/,
  );
  await assert.rejects(
    async () => contract.circuits.tupleProjection(context, [173n]),
    /tupleProjection argument 1 .*; expected value of type \[Uint<0\.\.256>, Boolean\] but received \[ 173n \]$/,
  );

  console.log(JSON.stringify({
    compiler: compilerVersion,
    runtime: runtime.versionString,
    sourceSha256: Object.fromEntries([source, invalidSource].map(path => [
      basename(path), createHash('sha256').update(readFileSync(path)).digest('hex'),
    ])),
    circuit: 'tupleProjection',
    accepted: [173, true],
    rejected: ['Uint<8> leaf 256', 'tuple with one leaf'],
    sourceRejection: { status: rejected.status, diagnostic: rejectedDiagnostic,
      outputDirectoryAbsent: true },
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
