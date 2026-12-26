import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath, 'pass Compact 0.38.0 and Runtime 0.23.0 paths');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const sha = value => createHash('sha256').update(value).digest('hex');
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/1887-compact-'));
const sourcePath = name => join(root, 'tests/compact', name);

try {
  const source = sourcePath('NativeAliasWrapperExport.compact');
  const output = join(scratch, 'accepted');
  const accepted = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, output], { encoding: 'utf8' });
  assert.equal(accepted.status, 0, accepted.stderr || accepted.stdout);
  const declaration = readFileSync(join(output, 'contract/index.d.ts'), 'utf8');
  assert.match(declaration, /export type Point = __compactRuntime\.JubjubPoint;/);
  assert.match(declaration, /addPoints\(left_0: Point, right_0: Point\): Point;/);
  assert.doesNotMatch(declaration, /\becAdd\s*\(/);
  const info = JSON.parse(readFileSync(join(output, 'compiler/contract-info.json'), 'utf8'));
  assert.deepEqual(info.circuits.map(circuit => circuit.name), ['addPoints']);
  assert.deepEqual(info.circuits[0].arguments.map(arg => arg.type['type-name']),
    ['JubjubPoint', 'JubjubPoint']);
  assert.equal(info.circuits[0]['result-type']['type-name'], 'JubjubPoint');
  const link = join(output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(link), { recursive: true });
  symlinkSync(runtimeDirectory, link, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const generated = await import(pathToFileURL(join(output, 'contract/index.js')).href);
  const identity = runtime.ecMulGenerator(0n);
  const generator = runtime.ecMulGenerator(1n);
  const result = generated.pureCircuits.addPoints(identity, generator);
  assert.equal(result.x, generator.x);
  assert.equal(result.y, generator.y);
  assert.equal(Boolean(result.identity), Boolean(generator.identity));

  for (const [name, token] of [
    ['NativeTypeDirectExport.compact', 'JubjubPoint'],
    ['ImportedEcAddReexport.compact', 'ecAdd'],
  ]) {
    const rejectedOutput = join(scratch, name);
    const rejected = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', sourcePath(name), rejectedOutput],
      { encoding: 'utf8' });
    assert.notEqual(rejected.status, 0, name);
    assert.match(rejected.stderr, new RegExp(`parse error: found "${token}" looking for "module"`));
    assert.equal(existsSync(rejectedOutput), false);
  }

  console.log(JSON.stringify({
    compact: version,
    runtime: runtimePackage.version,
    exportedType: 'Point',
    exportedCircuit: 'addPoints',
    signature: ['JubjubPoint', 'JubjubPoint', 'JubjubPoint'],
    sample: { identityPlusGenerator: { x: result.x.toString(), y: result.y.toString() } },
    directNativeTypeExport: 'parse-rejected-before-output',
    importedEcAddReexport: 'parse-rejected-before-output',
    sourceSha256: sha(readFileSync(source)),
    declarationsSha256: sha(declaration),
    generatedJsSha256: sha(readFileSync(join(output, 'contract/index.js'))),
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
