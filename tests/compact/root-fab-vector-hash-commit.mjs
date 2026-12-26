import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/root-fab-vector-hash-commit.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const here = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(here, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'root-fab-vector-hash-commit-'));

try {
  const generated = join(scratch, 'compiled');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', join(here, 'RootFabVectorHashCommit.compact'), generated],
    { stdio: 'inherit' });
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const payload = [258n, 772n];
  const opening = Uint8Array.from({ length: 32 }, (_, index) => index + 1);
  const changedOpening = Uint8Array.from(opening).reverse();

  function digest(payload, persistentOpening, transientOpening) {
    const [persistentHash, persistentCommit, transientHash, transientCommit] =
      pureCircuits.digest(payload, persistentOpening, transientOpening);
    return {
      persistentHash: Buffer.from(persistentHash).toString('hex'),
      persistentCommit: Buffer.from(persistentCommit).toString('hex'),
      transientHash: transientHash.toString(),
      transientCommit: transientCommit.toString(),
    };
  }

  const forward = digest(payload, opening, 17n);
  const reverse = digest([...payload].reverse(), opening, 17n);
  const changedPersistent = digest(payload, changedOpening, 17n);
  const changedTransient = digest(payload, opening, 18n);
  assert.equal(forward.persistentHash,
    'd46e520a777bdd374ce8f8e6d650f1270169dd7eb97361846aac9e20c850d724');
  for (const operation of Object.keys(forward)) {
    assert.notEqual(reverse[operation], forward[operation], operation);
  }
  assert.notEqual(changedPersistent.persistentCommit, forward.persistentCommit);
  assert.deepEqual(changedPersistent, {
    ...forward,
    persistentCommit: changedPersistent.persistentCommit,
  });
  assert.notEqual(changedTransient.transientCommit, forward.transientCommit);
  assert.deepEqual(changedTransient, {
    ...forward,
    transientCommit: changedTransient.transientCommit,
  });
  assert.throws(() => digest([258n], opening, 17n));
  assert.throws(() => digest([258n, 65536n], opening, 17n));
  assert.throws(() => digest(payload, opening.slice(1), 17n));

  const modulus = 52435875175126190479447740508185965837690552500527637822603658699938581184513n;
  const largest = modulus - 1n;
  const boundaryPayload = [0n, 65535n];
  const largestOpening = digest(boundaryPayload, opening, largest);
  const zeroOpening = digest(boundaryPayload, opening, 0n);
  assert.deepEqual(largestOpening, {
    persistentHash: 'b7d1b3a1104cc86b1cea310793cf777002db0517281d135a02de079b0ea87c23',
    persistentCommit: '1bb410c7e3dcf3ba851ca5295748d431eea269be0887a1b3dc10a72af0d40789',
    transientHash: '2538072159632973745375691003529183003398085787384956362537841429492834088161',
    transientCommit: '9370391202214571043256299419231838342693777424605635303991457618340579207321',
  });
  assert.equal(zeroOpening.transientCommit,
    '32572793318610410082352366070513869561862787542181615427254181625584154665074');
  assert.deepEqual(zeroOpening, { ...largestOpening, transientCommit: zeroOpening.transientCommit });
  let modulusDiagnostic;
  try {
    digest(boundaryPayload, opening, modulus);
    assert.fail('noncanonical transient opening must reject at digest argument 3');
  } catch (error) {
    assert.match(String(error), /digest argument 3.*expected value of type Field/s);
    modulusDiagnostic = String(error).split(' but received ')[0];
  }

  console.log(JSON.stringify({
    compiler: compilerVersion,
    runtime: runtime.versionString,
    payload: payload.map(String),
    persistentOpenings: [[...opening], [...changedOpening]],
    transientOpenings: ['17', '18'],
    outputs: { forward, reverse, changedPersistent, changedTransient },
    boundary: {
      modulus: modulus.toString(), largest: largest.toString(),
      payload: boundaryPayload.map(String), persistentOpening: [...opening],
      largestOpening, zeroOpening, modulusDiagnostic,
    },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
