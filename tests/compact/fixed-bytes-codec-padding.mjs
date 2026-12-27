import assert from 'node:assert/strict';
import {execFileSync, spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, symlinkSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/fixed-bytes-codec-padding.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/FixedBytesCodecPadding.compact');
const invalidSource = join(root, 'tests/compact/FixedBytesCodecPaddingInvalid.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, {recursive: true});
const scratch = mkdtempSync(join(experiments, '2099-fixed-bytes-codec-padding-'));
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
try {
  const generated = join(scratch, 'compact');
  const compiled = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {encoding: 'utf8'});
  assert.equal(compiled.status, 0, compiled.stderr || compiled.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const {Contract} = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const {currentContractState} = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const context = () => runtime.createCircuitContext({
    circuitId: 'normalize', contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data, privateState: null,
  });
  const prefix = Uint8Array.from([...Array(30).keys(), 128, 255]);
  const canonical = [0, 0, ...prefix, 0];
  const accepted = [];
  for (const padding of [37, 241]) {
    const frame = Uint8Array.from([0, 0, ...prefix, padding]);
    const [decoded, reencoded] = (await contract.circuits.normalize(context(), frame)).result;
    assert.deepEqual([...decoded], [...prefix]);
    assert.deepEqual([...reencoded], canonical);
    accepted.push({frame: [...frame], decoded: [...decoded], canonical: [...reencoded]});
  }
  await assert.rejects(() => contract.circuits.normalize(context(), prefix),
    /expected value of type Bytes<35>/);
  await assert.rejects(() => contract.circuits.normalize(context(), Uint8Array.from([1, 0, ...prefix, 0])),
    /deserialization version mismatch, expected 0\.0/);

  const invalidOutput = join(scratch, 'invalid-output');
  const invalid = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', invalidSource, invalidOutput], {encoding: 'utf8'});
  assert.equal(invalid.status, 255, invalid.stderr || invalid.stdout);
  const diagnostic = `${invalid.stdout}\n${invalid.stderr}`;
  assert.match(diagnostic, /actual serialized size 35 exceeds specified length 34 for type Bytes<33>/);
  assert.ok(!existsSync(invalidOutput) || readdirSync(invalidOutput).length === 0,
    'invalid source created target outputs');

  console.log(JSON.stringify({
    compiler, runtime: runtimePackage.version,
    sourceSha256: sha(readFileSync(source)), invalidSourceSha256: sha(readFileSync(invalidSource)),
    accepted, shortFrameRejected: true, otherVersionRejected: true,
    reverseCompileStatus: invalid.status,
    reverseDiagnostic: 'actual serialized size 35 exceeds specified length 34 for type Bytes<33>',
    reverseTargetOutputs: 0,
  }, null, 2));
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
