import { test } from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, rmSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { createRequire } from 'node:module';
import { runInNewContext } from 'node:vm';
import { openNoctium } from '../index.mjs';

const repo = resolve(fileURLToPath(new URL('../../..', import.meta.url)));
const addonPath = join(repo, 'build/node-sdk/noctium_node.node');
const scratch = mkdtempSync(join(repo, 'build/experiments/node-sdk.'));
const runtimePath = join(scratch, process.platform === 'darwin' ? 'fixture.dylib' : 'fixture.so');

test('Node binding keeps native handles and pending replies bound', () => {
  try {
    execFileSync('bash', [join(repo, 'sdk/node/build.sh')]);
    execFileSync('c++', [
      '-std=c++17', '-Wall', '-Wextra', '-Werror',
      process.platform === 'darwin' ? '-dynamiclib' : '-shared',
      '-fPIC', '-I', join(repo, 'runtime/include'),
      join(repo, 'sdk/node/tests/fixture_runtime.cc'), '-o', runtimePath,
    ]);

    assert.throws(() => openNoctium({ addonPath, runtimePath: 'relative' }), TypeError);
    const { Target, Witness, Localnet } = openNoctium({ addonPath, runtimePath });
    const native = createRequire(import.meta.url)(addonPath);
    assert.ok(openNoctium({ addonPath, runtimePath }).Target);
    assert.throws(() => openNoctium({ addonPath, runtimePath: addonPath }), /different Noctium runtime/);
    assert.throws(() => native.targetBegin(Buffer.from('{}'), Buffer.from('{}'),
      Buffer.alloc(32), Buffer.alloc(1)), /Wrong number/);
    const shared = Buffer.from(new SharedArrayBuffer(32));
    assert.throws(() => native.targetBegin(Buffer.from('{}'), Buffer.from('{}'),
      shared), /nonshared ArrayBuffer/);
    Object.defineProperty(shared, 'buffer', { value: new ArrayBuffer(32) });
    assert.throws(() => native.targetBegin(Buffer.from('{}'), Buffer.from('{}'),
      shared), /nonshared ArrayBuffer/);
    const foreignShared = Buffer.from(runInNewContext('new SharedArrayBuffer(32)'));
    assert.throws(() => native.targetBegin(Buffer.from('{}'), Buffer.from('{}'),
      foreignShared), /nonshared ArrayBuffer/);
    assert.throws(() => Target.begin('bad', Buffer.from('{}'), Buffer.alloc(32)), TypeError);

    const target = Target.begin(Buffer.from('{}'), Buffer.from('{}'), Buffer.alloc(32));
    assert.deepEqual(JSON.parse(target.metadata.toString()), { target: 'ready' });
    const client = target.startDeployment(Buffer.from('deploy'), Buffer.from('{}'), Buffer.from('{}'));
    const localnet = Localnet.open(Buffer.from('{}'));
    const pending = client.advance();
    assert.equal(JSON.parse(pending.toString()).requestId, '123');
    assert.throws(() => client.resolve(Buffer.from('{"abiVersion":1}'), localnet), TypeError);
    const crossed = Buffer.from(pending.toString().replace('"123"', '"124"'));
    assert.throws(() => client.resolve(crossed, localnet), /Pending request changed/);
    assert.throws(() => client.resolve(pending, localnet, { approveSigning: true }), /32-byte/);
    assert.throws(() => client.resolve(pending, localnet, { entropy: Buffer.alloc(32) }),
      /Approval applies only|Entropy is not used/);
    assert.throws(() => client.resolveWithDroppedSubmitAcknowledgement(pending, localnet),
      /Dropped acknowledgement applies only to chain submission/);
    assert.throws(() => client.resolve(pending, localnet, {
      approveSigning: true, entropy: Buffer.alloc(32, 8),
    }), (error) => error.status === 4);
    const accepted = client.resolve(pending, localnet, {
      approveSigning: true, entropy: Buffer.alloc(32, 7),
    });
    assert.equal(JSON.parse(accepted.toString()).status, 'accepted');
    assert.equal(JSON.parse(client.reportServiceFailure(pending).toString()).status, 'accepted');
    assert.equal(client.recoveryContext().toString(), 'private-test');
    assert.equal(client.finalizedState().toString(), 'final-state');

    const state = client.takeState();
    const witness = Witness.begin(target, state, Buffer.from('{}'), Buffer.from('{}'),
      Buffer.from('{}'), Buffer.from('srs'), Buffer.alloc(32));
    assert.throws(() => state.active(), /closed or consumed/);
    assert.equal(JSON.parse(witness.advance().toString()).status, 'need_host');
    assert.equal(witness.privateRequest().toString(), 'private-test');
    assert.equal(JSON.parse(witness.resume(Buffer.from('{}')).toString()).status, 'complete');
    const recoveredState = witness.cancel();
    assert.throws(() => witness.advance(), /closed or consumed/);
    recoveredState.close();

    assert.throws(() => client.close(), (error) => error.status === 3);
    assert.equal(client.advance().equals(pending), true);
    client.close();
    assert.throws(() => client.advance(), /closed or consumed/);
    localnet.close();
    target.close();
  } finally {
    rmSync(scratch, { recursive: true, force: true });
  }
});
