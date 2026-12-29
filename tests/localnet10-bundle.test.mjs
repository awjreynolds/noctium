import assert from 'node:assert/strict';
import test from 'node:test';
import { preparedTestExecutable } from '../scripts/localnet10/bundle.mjs';
import { mkdtemp, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { checkParams, params } from '../scripts/localnet10/stack.mjs';

const artifact = (target, executable, profile = true) => ({
  reason: 'compiler-artifact',
  target: { name: target },
  profile: { test: profile },
  executable,
});

test('selects the single localnet runtime test executable', () => {
  const output = [
    { reason: 'build-finished', success: true },
    artifact('noctium_runtime', '/tmp/noctium-runtime-tests'),
    artifact('noctium_bundle', '/tmp/noctium-bundle'),
  ].map((event) => JSON.stringify(event)).join('\n');
  assert.equal(preparedTestExecutable(output), '/tmp/noctium-runtime-tests');
});

test('rejects a missing runtime test executable', () => {
  const output = JSON.stringify(artifact('noctium_runtime', null));
  assert.throws(() => preparedTestExecutable(output), /reported 0 runtime test executables/);
});

test('rejects multiple matching runtime test executables', () => {
  const output = [
    artifact('noctium_runtime', '/tmp/first'),
    artifact('noctium_runtime', '/tmp/second'),
  ].map((event) => JSON.stringify(event)).join('\n');
  assert.throws(() => preparedTestExecutable(output), /reported 2 runtime test executables/);
});

test('rejects non JSON Cargo output', () => {
  assert.throws(() => preparedTestExecutable('compiling noctium_runtime'), /Cargo emitted non-JSON/);
});

test('the parameters stay in the lasting folder of the checkout', () => {
  assert.match(params, /\/build\/verified-params$/);
});

test('a missing parameter file stops the proof server and is named', async () => {
  const folder = await mkdtemp(join(tmpdir(), 'noctium-params-'));
  try {
    await assert.rejects(checkParams(folder),
      /^Error: The proof server cannot start\. missing or changed: bls_midnight_2p9, .*--fetch /);
  } finally { await rm(folder, { recursive: true }); }
});
