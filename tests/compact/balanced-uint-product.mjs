import assert from 'node:assert/strict';
import {execFileSync, spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/balanced-uint-product.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = name => join(root, `tests/compact/${name}.compact`);
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const scratchRoot = join(root, 'build/experiments');
mkdirSync(scratchRoot, {recursive: true});
const scratch = mkdtempSync(join(scratchRoot, 'balanced-uint-product-'));
const maximum = (1n << 124n) - 1n;
const outside = maximum + 1n;
const productMaximum = (1n << 248n) - 1n;
const expectedSquare = 452312848583266388373324160190187140009300581735041145346209361601939636225n;
const expectedPredecessor = 452312848583266388373324160190187139988032933802482491379748448637454123010n;
try {
  const acceptedOutput = join(scratch, 'positive');
  const accepted = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', source('BalancedUintProduct'), acceptedOutput], {encoding: 'utf8'});
  assert.equal(accepted.status, 0, accepted.stderr || accepted.stdout);
  const infoBytes = readFileSync(join(acceptedOutput, 'compiler/contract-info.json'));
  const infoText = infoBytes.toString('utf8');
  const info = JSON.parse(infoText);
  assert.equal(info.circuits.length, 1);
  assert.equal(info.circuits[0].name, 'multiply');
  assert.equal(info.circuits[0].pure, true);
  assert.deepEqual([...infoText.matchAll(/"maxval":\s*(\d+)/g)].map(match => match[1]),
    [maximum.toString(), maximum.toString(), productMaximum.toString()]);

  const rejectedOutput = join(scratch, 'negative');
  const rejected = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', source('BalancedUintProductInvalid'), rejectedOutput], {encoding: 'utf8'});
  assert.equal(rejected.status, 255);
  const rejectedDiagnostic = (rejected.stderr || rejected.stdout).trim();
  assert.match(rejectedDiagnostic,
    /^Exception: BalancedUintProductInvalid\.compact line 5 char 10:\s+resulting value might exceed largest representable Uint value/);
  assert.equal(existsSync(rejectedOutput), false, 'negative source emitted artifacts');

  const runtimeLink = join(acceptedOutput, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const {pureCircuits} = await import(pathToFileURL(join(acceptedOutput, 'contract/index.js')).href);
  const square = pureCircuits.multiply(maximum, maximum);
  const predecessor = pureCircuits.multiply(maximum, maximum - 1n);
  assert.equal(square, expectedSquare);
  assert.equal(predecessor, expectedPredecessor);
  const admission = {};
  for (const [slot, left, right] of [
    ['left', outside, maximum],
    ['right', maximum, outside],
  ]) {
    const argument = slot === 'left' ? 1 : 2;
    const expected = `CompactError: type error: multiply argument ${argument} at BalancedUintProduct.compact line 4 char 1; expected value of type Uint<0..${outside}> but received ${outside}n`;
    assert.throws(() => pureCircuits.multiply(left, right), error => {
      assert.equal(String(error), expected);
      return true;
    });
    admission[slot] = expected;
  }

  console.log(JSON.stringify({
    compiler,
    runtime: runtimePackage.version,
    sourceSha256: sha256(readFileSync(source('BalancedUintProduct'))),
    invalidSourceSha256: sha256(readFileSync(source('BalancedUintProductInvalid'))),
    contractInfoSha256: sha256(infoBytes),
    operands: {maximum: maximum.toString(), outside: outside.toString()},
    typedResult: `Uint<248>`,
    accepted: [
      {left: maximum.toString(), right: maximum.toString(), result: square.toString()},
      {left: maximum.toString(), right: (maximum - 1n).toString(), result: predecessor.toString()},
    ],
    admission,
    invalidSource: {status: rejected.status, diagnostic: rejectedDiagnostic, artifactAbsent: true},
  }, null, 2));
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
