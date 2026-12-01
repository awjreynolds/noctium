import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/helper-early-return.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(), /^0\.36\.1 \(7fa3a117c/);
const runtime = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtime, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/helper-early-return-'));
try {
  const generated = join(scratch, 'compiled');
  const compiled = spawnSync(compactc,
    ['--skip-zk', join(root, 'tests/compact/HelperEarlyReturn.compact'), generated],
    { encoding: 'utf8' });
  assert.equal(compiled.status, 0, compiled.stderr || compiled.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtime, runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  assert.equal(pureCircuits.evaluate(true, 8n), 17n);
  assert.equal(pureCircuits.evaluate(false, 7n), 7n);
  assert.throws(() => pureCircuits.evaluate(false, 8n), /continuation requires seven/);
  console.log('Compact 0.36.1 early return: true/8=17, false/7=7, false/8 rejects');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
