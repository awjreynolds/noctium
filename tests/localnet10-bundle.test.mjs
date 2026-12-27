import assert from 'node:assert/strict';
import test from 'node:test';
import { preparedTestExecutable } from '../scripts/localnet10/bundle.mjs';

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
