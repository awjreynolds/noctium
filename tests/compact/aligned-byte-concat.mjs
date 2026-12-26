import assert from 'node:assert/strict';
import {execFileSync, spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/aligned-byte-concat.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');
const sourceDirectory = dirname(fileURLToPath(import.meta.url));
const source = join(sourceDirectory, 'AlignedByteConcat.compact');
const sourceText = readFileSync(source, 'utf8');
const scratchRoot = resolve(sourceDirectory, '../../build/experiments');
mkdirSync(scratchRoot, {recursive: true});
const scratch = mkdtempSync(join(scratchRoot, 'aligned-byte-concat-'));
const sha256 = data => createHash('sha256').update(data).digest('hex');
try {
  const generated = join(scratch, 'positive');
  const positive = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {encoding: 'utf8'});
  assert.equal(positive.status, 0, positive.stderr || positive.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const {pureCircuits} = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const front = Uint8Array.from(Array.from({length: 31}, (_, index) => index + 1));
  const cases = [];
  for (const [unused, selected] of [[0, 32], [129, 32], [0, 255]]) {
    const sourceBytes = Uint8Array.of(unused, selected);
    const result = pureCircuits.joinTail(front, sourceBytes);
    const expected = [...front, selected];
    assert.deepEqual([...result], expected);
    cases.push({sourceBytes: [...sourceBytes], joined: [...result]});
  }
  assert.throws(() => pureCircuits.joinTail(front.subarray(0, 30), Uint8Array.of(0, 32)),
    /expected value of type Bytes<31>/);
  assert.throws(() => pureCircuits.joinTail(front, Uint8Array.of(32)),
    /expected value of type Bytes<2>/);

  const declaration = '): Bytes<32> {';
  assert.equal(sourceText.split(declaration).length, 2);
  const tightSource = join(scratch, 'AlignedByteConcatTight.compact');
  writeFileSync(tightSource, sourceText.replace(declaration, '): Bytes<31> {'));
  const tightOutput = join(scratch, 'tight-output');
  const tight = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', tightSource, tightOutput], {encoding: 'utf8'});
  assert.equal(tight.status, 255, tight.stderr || tight.stdout);
  const diagnostic = `${tight.stdout}\n${tight.stderr}`;
  assert.match(diagnostic, /actual return type Bytes<32> and declared return type Bytes<31>/);
  assert.equal(existsSync(tightOutput), false, 'tight return source emitted artifacts');

  console.log(JSON.stringify({
    compiler, runtime: runtimePackage.version,
    sourceSha256: sha256(sourceText),
    front: [...front], cases, shortFrontRejected: true, shortSourceRejected: true,
    tightReturnStatus: tight.status,
    tightReturnDiagnostic: 'actual return type Bytes<32> and declared return type Bytes<31>',
    tightReturnArtifacts: 0,
  }, null, 2));
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
