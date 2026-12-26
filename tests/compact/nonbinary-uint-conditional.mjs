import assert from 'node:assert/strict';
import {execFileSync, spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/nonbinary-uint-conditional.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');
const sourceDirectory = dirname(fileURLToPath(import.meta.url));
const source = name => join(sourceDirectory, `${name}.compact`);
const scratchRoot = resolve(sourceDirectory, '../../build/experiments');
mkdirSync(scratchRoot, {recursive: true});
const scratch = mkdtempSync(join(scratchRoot, 'nonbinary-uint-conditional-'));
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
try {
  const generated = join(scratch, 'positive');
  const positive = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', source('NonbinaryUintConditional'), generated], {encoding: 'utf8'});
  assert.equal(positive.status, 0, positive.stderr || positive.stdout);
  const infoBytes = readFileSync(join(generated, 'compiler/contract-info.json'));
  const info = JSON.parse(infoBytes);
  assert.deepEqual(info.circuits, [{
    name: 'choose', pure: true, proof: false,
    arguments: [
      {name: 'choice', type: {'type-name': 'Boolean'}},
      {name: 'small', type: {'type-name': 'Uint', maxval: 6}},
      {name: 'wide', type: {'type-name': 'Uint', maxval: 9}},
    ],
    'result-type': {'type-name': 'Uint', maxval: 9},
  }]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const {pureCircuits} = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  assert.equal(pureCircuits.choose(true, 6n, 9n), 6n);
  assert.equal(pureCircuits.choose(false, 6n, 9n), 9n);
  assert.throws(() => pureCircuits.choose(false, 7n, 9n),
    /choose argument 2.*expected value of type Uint<0\.\.7> but received 7n/);
  assert.throws(() => pureCircuits.choose(true, 6n, 10n),
    /choose argument 3.*expected value of type Uint<0\.\.10> but received 10n/);

  const invalidOutput = join(scratch, 'negative');
  const negative = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', source('NonbinaryUintConditionalInvalid'), invalidOutput], {encoding: 'utf8'});
  assert.equal(negative.status, 255, negative.stderr || negative.stdout);
  const diagnostic = `${negative.stdout}\n${negative.stderr}`;
  assert.match(diagnostic,
    /mismatch between actual return type Uint<0\.\.10> and declared return type Uint<0\.\.9>/);
  assert.equal(existsSync(invalidOutput), false, 'negative source emitted artifacts');

  console.log(JSON.stringify({
    compiler, runtime: runtimePackage.version,
    sourceSha256: sha256(readFileSync(source('NonbinaryUintConditional'))),
    invalidSourceSha256: sha256(readFileSync(source('NonbinaryUintConditionalInvalid'))),
    contractInfoSha256: sha256(infoBytes),
    inputInclusiveMaxima: [6, 9], joinedInclusiveMaximum: 9,
    accepted: [{choice: true, small: '6', wide: '9', result: '6'},
      {choice: false, small: '6', wide: '9', result: '9'}],
    malformedInactiveSmallRejected: true, malformedInactiveWideRejected: true,
    negativeStatus: negative.status,
    negativeDiagnostic: 'mismatch between actual return type Uint<0..10> and declared return type Uint<0..9>',
    negativeArtifacts: 0,
  }, null, 2));
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
