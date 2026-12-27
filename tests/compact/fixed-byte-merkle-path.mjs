import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/fixed-byte-merkle-path.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimeArgument);
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.equal(compilerVersion, '0.38.0 (d542da7d7 2026-12-18)');
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const fixtureDirectory = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(fixtureDirectory, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'compact-fixed-byte-merkle-path-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', join(fixtureDirectory, 'FixedByteMerklePath.compact'), generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const leaf = [1, 128, 0, 255];
  const ordered = [
    { sibling: { field: 17n }, goes_left: true },
    { sibling: { field: 29n }, goes_left: false },
  ];
  const reversed = ordered.map(entry => ({ ...entry, goes_left: !entry.goes_left }));
  const observe = path => ({
    path: path.map(({ sibling, goes_left }) => ({ sibling: sibling.field.toString(), goes_left })),
    root: pureCircuits.root({ leaf: Uint8Array.from(leaf), path }).field.toString(),
  });
  const cases = [observe(ordered), observe(reversed)];
  assert.deepEqual(cases.map(({ root }) => root), [
    '43460874762405577373840353518779454156723919775191638695719126197511748711014',
    '5418827883819618659171818453698598583619545996716587883723013221124914701007',
  ]);
  const zeroLeaves = [leaf, [1, 128, 0, 254]];
  const depthZero = zeroLeaves.map(values => ({
    leaf: values,
    root: pureCircuits.rootZero({ leaf: Uint8Array.from(values), path: [] }).field.toString(),
  }));
  assert.deepEqual(depthZero.map(({ root }) => root), [
    '87245037283889863152114458741197029242255010271027528819718202959415651015',
    '282726604918136521278782807257617679969174669201878267096710299131781239910',
  ]);
  const depthZeroTypeError = /type error: rootZero argument 1 .*expected value of type struct MerkleTreePath<leaf: Bytes<4>, path: Vector<0,/;
  assert.throws(
    () => pureCircuits.rootZero({ leaf: Uint8Array.from(leaf.slice(0, 3)), path: [] }),
    depthZeroTypeError,
    'a three-byte leaf must fail typed admission',
  );
  assert.throws(
    () => pureCircuits.rootZero({ leaf: Uint8Array.from(leaf), path: [ordered[0]] }),
    depthZeroTypeError,
    'a nonempty depth-zero path must fail typed admission',
  );
  console.log(JSON.stringify({ leaf, cases, depthZero }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
