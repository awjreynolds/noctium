import assert from 'node:assert/strict';
import {execFileSync, spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, symlinkSync, writeFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/two-byte-uint-codec.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const compiler = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(compiler, /^0\.36\.1 \(7fa3a117c/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/TwoByteUintCodec.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, {recursive: true});
const scratch = mkdtempSync(join(experiments, '2029-two-byte-uint-codec-'));
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
try {
  const generated = join(scratch, 'compact');
  const compiled = spawnSync(compactc, ['--skip-zk', source, generated], {encoding: 'utf8'});
  assert.equal(compiled.status, 0, compiled.stderr || compiled.stdout);
  const infoBytes = readFileSync(join(generated, 'compiler/contract-info.json'));
  const info = JSON.parse(infoBytes);
  assert.equal(info['compiler-commit'], '7fa3a117c5e7efe9d2c51da04263e5f0b3509144');
  const uintType = {'type-name': 'Uint', maxval: 256};
  assert.deepEqual(info.circuits.find(c => c.name === 'encode').arguments,
    [{name: 'value', type: uintType}]);
  assert.deepEqual(info.circuits.find(c => c.name === 'decode').arguments,
    [{name: 'wire', type: {'type-name': 'Bytes', length: 2}}]);

  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const {Contract} = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const {currentContractState} = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const context = circuitId => runtime.createCircuitContext({
    circuitId, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data, privateState: null,
  });
  const accepted = [];
  for (const [input, bytes] of [[255n, [255, 0]], [256n, [0, 1]]]) {
    const [wire, decoded] = (await contract.circuits.encode(context('encode'), input)).result;
    assert.deepEqual([...wire], bytes);
    assert.equal(decoded, input);
    assert.equal((await contract.circuits.decode(context('decode'), Uint8Array.from(bytes))).result, input);
    accepted.push({input: String(input), wire: bytes, decoded: String(decoded)});
  }
  const invalidBytes = [[1, 1], [255, 1]];
  for (const bytes of invalidBytes) {
    await assert.rejects(() => contract.circuits.decode(context('decode'), Uint8Array.from(bytes)));
  }
  await assert.rejects(
    () => contract.circuits.encode(context('encode'), 257n),
    /encode argument 1.*expected value of type Uint<0\.\.257> but received 257n/,
  );

  const invalidSource = join(scratch, 'TooShort.compact');
  writeFileSync(invalidSource, 'pragma language_version 0.28;\nimport CompactStandardLibrary;\nexport circuit short(value: Uint<0..257>): Bytes<1> { return serialize<Uint<0..257>, 1>(value); }\n');
  const invalidOutput = join(scratch, 'invalid-output');
  const invalid = spawnSync(compactc, ['--skip-zk', invalidSource, invalidOutput], {encoding: 'utf8'});
  assert.equal(invalid.status, 255, invalid.stderr || invalid.stdout);
  const diagnostic = `${invalid.stdout}\n${invalid.stderr}`;
  assert.match(diagnostic, /actual serialized size 2 exceeds specified length 1/);
  assert.ok(!existsSync(invalidOutput) || readdirSync(invalidOutput).length === 0,
    'invalid one-byte source created target outputs');

  console.log(JSON.stringify({
    compiler, runtime: runtimePackage.version, sourceSha256: sha(readFileSync(source)),
    contractInfoSha256: sha(infoBytes), outputType: 'Uint<0..257>', accepted,
    invalidBytes, numeric257Rejected: true, oneByteCompileStatus: invalid.status,
    oneByteDiagnostic: 'actual serialized size 2 exceeds specified length 1',
    oneByteTargetOutputs: 0,
  }, null, 2));
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
