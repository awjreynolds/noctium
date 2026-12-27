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
const scratch = mkdtempSync(join(repo, 'build/experiments/node-sdk.'));
const addonPath = join(scratch, 'noctium_node.node');
const chainParameters = Buffer.from('chain-parameters');
const runtimePath = join(scratch, process.platform === 'darwin' ? 'fixture.dylib' : 'fixture.so');
const typeError = message => ({ name: 'TypeError', message });

test('Node binding keeps native handles and pending replies bound', () => {
  try {
    execFileSync('bash', [join(repo, 'sdk/node/build.sh'), addonPath]);
    execFileSync('c++', [
      '-std=c++17', '-Wall', '-Wextra', '-Werror',
      process.platform === 'darwin' ? '-dynamiclib' : '-shared',
      '-fPIC', '-I', join(repo, 'runtime/include'),
      join(repo, 'sdk/node/tests/fixture_runtime.cc'), '-o', runtimePath,
    ]);

    assert.throws(() => openNoctium({ addonPath, runtimePath: 'relative' }),
      typeError('Absolute addonPath and runtimePath are required'));
    const { Target, Witness, Localnet, PreparedCall } = openNoctium({ addonPath, runtimePath });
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
    assert.throws(() => Target.begin('bad', Buffer.from('{}'), Buffer.alloc(32)),
      typeError('descriptor must be a Buffer'));

    const call = new PreparedCall(Buffer.from('{}'), Buffer.from('{}'), Buffer.from('srs'));
    assert.deepEqual(JSON.parse(call.summary()), { abiVersion: 1, height: 7, block: 'b', calls: 1 });
    assert.equal(call.outputs().toString(), '{"amount":"14"}');
    call.close();
    assert.throws(() => call.outputs(), /closed or consumed/);

    const target = Target.begin(Buffer.from('{}'), Buffer.from('{}'), Buffer.alloc(32));
    assert.deepEqual(JSON.parse(target.metadata.toString()), { target: 'ready' });
    const deploy = () => target.startDeployment(Buffer.from('deploy'), Buffer.from('{}'), Buffer.from('{}'));
    assert.throws(deploy, (error) => error.status === 3, 'keys must be checked before a deployment');
    target.checkKeys(Buffer.from('{}'), Buffer.from('parameters'));
    const client = deploy();
    const localnet = Localnet.open(Buffer.from('{}'));
    const pending = client.advance();
    const mapPlan = Buffer.from('reviewed-plan');
    const mapKey = Buffer.from('present-key');
    assert.throws(() => client.receiptMapLookup(mapKey, mapPlan), (error) => error.status === 3);
    assert.equal(JSON.parse(pending.toString()).requestId, '123');
    assert.throws(() => client.resolve(Buffer.from('{"abiVersion":1}'), localnet),
      typeError('Missing pending requestId'));
    const crossed = Buffer.from(pending.toString().replace('"123"', '"124"'));
    assert.throws(() => client.resolve(crossed, localnet), /Pending request changed/);
    assert.throws(() => client.resolve(pending, localnet, { approveSigning: true }), /32-byte/);
    assert.throws(() => client.resolve(pending, localnet, { entropy: Buffer.alloc(32) }),
      typeError('Entropy is not used by this host request'));
    assert.equal(Object.getOwnPropertyNames(Object.getPrototypeOf(client)).some(name => /drop/i.test(name)), false);
    assert.throws(() => client.resolve(pending, localnet, {
      approveSigning: true, intentSha256: '9'.repeat(64), entropy: Buffer.alloc(32, 8),
    }), (error) => error.status === 4);
    for (const [intentSha256, reason] of [[undefined, 'missing_intent_sha256'], ['8'.repeat(64), 'intent_sha256_mismatch']]) {
      assert.throws(() => client.resolve(pending, localnet, {
        approveSigning: true, intentSha256, entropy: Buffer.alloc(32, 7),
      }), typeError(reason));
    }
    const accepted = client.resolve(pending, localnet, {
      approveSigning: true, intentSha256: '9'.repeat(64), entropy: Buffer.alloc(32, 7),
    });
    assert.equal(JSON.parse(accepted.toString()).status, 'accepted');
    assert.equal(JSON.parse(client.reportServiceFailure(pending).toString()).status, 'accepted');
    assert.equal(client.recoveryContext().toString(), 'private-test');
    assert.equal(client.finalizedState().toString(), 'final-state');

    // The map lookup uses the finalized snapshot from the native client.
    client.finalizedState = () => Buffer.from('other-state');
    assert.deepEqual(JSON.parse(client.receiptMapLookup(mapKey, mapPlan)), {
      abiVersion: 1, kind: 'mapLookup', found: true, value: '9',
    });
    assert.deepEqual(JSON.parse(client.receiptMapLookup(Buffer.from('missing-key'), mapPlan)), {
      abiVersion: 1, kind: 'mapLookup', found: false, value: null,
    });
    delete client.finalizedState;
    assert.throws(() => client.receiptMapLookup('present-key', mapPlan),
      typeError('request must be a Buffer'));
    assert.throws(() => client.receiptMapLookup(mapKey, 'reviewed-plan'),
      typeError('plan must be a Buffer'));
    assert.throws(() => client.receiptMapLookup(mapKey, Buffer.from('wrong-plan')),
      (error) => error.status === 1);

    const descriptor = Buffer.from('{}');
    const callId = Buffer.from('call');
    const deployId = Buffer.from('deploy');
    const maintenanceId = Buffer.from('maintain');
    const transactionId = Buffer.from('1'.repeat(64));
    const deployTransactionId = Buffer.from('2'.repeat(64));
    const maintenanceTransactionId = Buffer.from('a'.repeat(64));
    const deployContext = Buffer.from('private-deploy-test');
    const recoveryContext = client.recoveryContext();
    const maintenanceContext = Buffer.from('private-maintenance-test');
    const restored = Target.restore(descriptor, descriptor, Buffer.alloc(32), deployId);
    try {
      assert.throws(() => target.recoverCall(callId, transactionId, descriptor, recoveryContext),
        (error) => error.status === 3);
      assert.throws(() => restored.recoverCall('call', transactionId, descriptor, recoveryContext),
        typeError('attemptId must be a Buffer'));
      assert.throws(() => restored.recoverCall(deployId, transactionId, descriptor, recoveryContext),
        (error) => error.status === 4);
      assert.throws(() => restored.recoverCall(callId, deployTransactionId, descriptor, recoveryContext),
        (error) => error.status === 4);
      assert.throws(() => restored.recoverCall(deployId, deployTransactionId, descriptor, deployContext),
        (error) => error.status === 4);
      assert.throws(() => restored.recoverCall(callId, Buffer.alloc(0), descriptor, recoveryContext),
        (error) => error.status === 1);
      assert.throws(() => restored.recoverCall(callId, transactionId, recoveryContext, descriptor),
        (error) => error.status === 4);
      assert.throws(() => native.callRecover(restored.active(), callId, transactionId, descriptor,
        Buffer.from(new SharedArrayBuffer(recoveryContext.length))), /nonshared ArrayBuffer/);
      const recovered = restored.recoverCall(callId, transactionId, descriptor, recoveryContext);
      try {
        assert.throws(() => recovered.takeState(), (error) => error.status === 3);
        assert.equal(JSON.parse(recovered.advance().toString()).status, 'accepted');
        const state = recovered.takeState();
        try {
          assert.throws(() => recovered.takeState(), (error) => error.status === 3);
          const begin = (target) => Witness.begin(target, state, descriptor, descriptor,
            descriptor, chainParameters, Buffer.from('srs'), Buffer.alloc(32));
          assert.throws(() => begin(target), (error) => error.status === 1);
          const lock = Buffer.from('{"abiVersion":1,"ttl":1800,"action":{"kind":"lock"}}');
          const signature = Buffer.from('owner-signature');
          const setup = Buffer.from('maintenance-setup');
          const start = (held, request, signed, on = restored, coins = Buffer.alloc(32, 7)) =>
            on.startMaintenance(held, request, signed, descriptor, setup, coins);
          const proposal = JSON.parse(restored.proposeMaintenance(state, lock));
          assert.equal(proposal.ttl, '1800');
          assert.equal(proposal.locksContract, true);
          assert.throws(() => target.proposeMaintenance(state, lock), (error) => error.status === 2);
          assert.throws(() => restored.proposeMaintenance({}, lock), /Expected State/);
          assert.throws(() => restored.proposeMaintenance(state, descriptor), (error) => error.status === 1);
          assert.throws(() => start({}, lock, signature), /Expected State/);
          assert.throws(() => start(state, lock, signature, target), (error) => error.status === 2);
          assert.throws(() => start(state, lock, setup), (error) => error.status === 4);
          assert.throws(() => start(state, descriptor, signature), (error) => error.status === 1);
          assert.throws(() => start(state, lock, signature, restored, Buffer.alloc(31, 7)),
            (error) => error.status === 1);
          assert.throws(() => start(state, lock, 'owner-signature'), /signature must be a Buffer/);
          assert.throws(() => native.maintenancePropose(restored.active(), state.active()), /Wrong number/);
          assert.throws(() => native.maintenancePropose(restored.active(), state.active(),
            Buffer.from(new SharedArrayBuffer(lock.length))), /nonshared ArrayBuffer/);
          const inputs = [lock, signature, descriptor, setup, Buffer.alloc(32, 7)];
          for (let i = 0; i < inputs.length; i++) {
            const shared = inputs.with(i, Buffer.from(new SharedArrayBuffer(inputs[i].length)));
            assert.throws(() => native.maintenanceStart(restored.active(), state.active(), ...shared),
              /nonshared ArrayBuffer/);
          }
          // Every refusal above left the state usable by the witness below.
          const witness = begin(restored);
          try {
            assert.throws(() => state.active(), /closed or consumed/);
            witness.cancel().close();
          } finally {
            witness.close();
          }
        } finally {
          state.close();
        }
      } finally {
        recovered.close();
      }

      const owner = restored.recoverCall(callId, transactionId, descriptor, recoveryContext);
      try {
        owner.advance();
        const held = owner.takeState();
        const lock = Buffer.from('{"abiVersion":1,"ttl":1800,"action":{"kind":"lock"}}');
        const started = restored.startMaintenance(held, lock, Buffer.from('owner-signature'), descriptor,
          Buffer.from('maintenance-setup'), Buffer.alloc(32, 7));
        assert.equal(started.active(), 113n);
        started.close();
        assert.throws(() => held.active(), /closed or consumed/);
        assert.throws(() => restored.proposeMaintenance(held, lock), /closed or consumed/);
      } finally { owner.close(); }

      const recoverMaintenance = () => restored.recoverMaintenance(
        maintenanceId, maintenanceTransactionId, descriptor, maintenanceContext);
      const invalidResponse = (error) => error.status === 4;
      assert.throws(() => target.recoverMaintenance(
        maintenanceId, maintenanceTransactionId, descriptor, maintenanceContext),
        (error) => error.status === 3);
      assert.throws(() => restored.recoverCall(
        maintenanceId, maintenanceTransactionId, descriptor, maintenanceContext), invalidResponse);
      assert.throws(() => restored.recoverMaintenance(
        callId, transactionId, descriptor, recoveryContext), invalidResponse);
      assert.throws(() => restored.recoverMaintenance(
        deployId, deployTransactionId, descriptor, deployContext), invalidResponse);
      assert.throws(() => restored.recoverMaintenance(
        maintenanceId, transactionId, descriptor, maintenanceContext), invalidResponse);
      assert.throws(() => restored.recoverMaintenance(
        maintenanceId, maintenanceTransactionId, descriptor, recoveryContext), invalidResponse);
      assert.throws(() => restored.recoverMaintenance(
        maintenanceId, undefined, descriptor, maintenanceContext), /transactionId must be a Buffer/);
      assert.throws(() => restored.recoverMaintenance(
        maintenanceId, Buffer.alloc(0), descriptor, maintenanceContext), (error) => error.status === 1);
      assert.throws(() => restored.recoverMaintenance(
        maintenanceId, Buffer.from('A'.repeat(64)), descriptor, maintenanceContext), invalidResponse);
      assert.throws(() => native.maintenanceRecover(
        restored.active(), maintenanceId, descriptor, maintenanceContext), /Wrong number/);
      assert.throws(() => native.maintenanceRecover(restored.active(), maintenanceId,
        maintenanceTransactionId, descriptor, Buffer.from(new SharedArrayBuffer(maintenanceContext.length))),
        /nonshared ArrayBuffer/);

      const maintained = recoverMaintenance();
      const maintainedHandle = maintained.active();
      try {
        assert.deepEqual(JSON.parse(maintained.advance()), { status: 'accepted', event: 'Maintain' });
      } finally {
        maintained.close();
      }
      assert.throws(() => maintained.advance(), /closed or consumed/);
      assert.throws(() => native.clientAdvance(maintainedHandle), (error) => error.status === 2);
      recoverMaintenance().close();

      assert.throws(() => target.submitPreparedMaintenance(
        maintenanceId, maintenanceTransactionId, descriptor, maintenanceContext),
        (error) => error.status === 3);
      assert.throws(() => restored.submitPreparedMaintenance(
        maintenanceId, transactionId, descriptor, maintenanceContext), invalidResponse);
      assert.throws(() => restored.submitPreparedMaintenance(
        maintenanceId, undefined, descriptor, maintenanceContext), /transactionId must be a Buffer/);
      assert.throws(() => native.maintenanceSubmitPrepared(restored.active(), maintenanceId,
        maintenanceTransactionId, descriptor, Buffer.from(new SharedArrayBuffer(maintenanceContext.length))),
        /nonshared ArrayBuffer/);

      const prepared = restored.submitPreparedMaintenance(
        maintenanceId, maintenanceTransactionId, descriptor, maintenanceContext);
      const preparedHandle = prepared.active();
      try {
        assert.deepEqual(JSON.parse(prepared.advance()), {
          status: 'need_host', event: 'Maintain', operation: 'journal.load.v1',
        });
      } finally {
        prepared.close();
      }
      assert.throws(() => native.clientAdvance(preparedHandle), (error) => error.status === 2);
    } finally {
      recoveryContext.fill(0);
      deployContext.fill(0);
      maintenanceContext.fill(0);
      restored.close();
    }
    assert.throws(() => restored.recoverCall(callId, transactionId, descriptor, recoveryContext), /closed or consumed/);
    assert.throws(() => restored.recoverMaintenance(
      maintenanceId, maintenanceTransactionId, descriptor, maintenanceContext), /closed or consumed/);
    assert.throws(() => restored.submitPreparedMaintenance(
      maintenanceId, maintenanceTransactionId, descriptor, maintenanceContext), /closed or consumed/);

    const {checkChainParameters, proofBegin} = createRequire(import.meta.url)(addonPath);
    assert.equal(checkChainParameters(chainParameters), undefined);
    for (const parameters of [Buffer.alloc(0), Buffer.from('other')])
      assert.throws(() => checkChainParameters(parameters), {status: 8});
    const proof = (...rest) => proofBegin(Buffer.from('{}'), 71n, 72n, ...rest);
    assert.equal(proof(chainParameters, Buffer.from('srs'), Buffer.alloc(32)), 73n);
    assert.throws(() => proof(Buffer.from('srs'), chainParameters, Buffer.alloc(32)), {status: 8});
    assert.throws(() => proof(Buffer.from('srs'), Buffer.alloc(32)), /Wrong number/);

    const state = client.takeState();
    const beginWith = parameters => Witness.begin(target, state, Buffer.from('{}'), Buffer.from('{}'),
      Buffer.from('{}'), parameters, Buffer.from('srs'), Buffer.alloc(32));
    assert.throws(() => beginWith(undefined), /chainParameters must be a Buffer/);
    for (const parameters of [Buffer.alloc(0), Buffer.from('other')])
      assert.throws(() => beginWith(parameters), {status: 8});
    const witness = beginWith(chainParameters);
    assert.throws(() => state.active(), /closed or consumed/);
    assert.equal(JSON.parse(witness.advance().toString()).status, 'need_host');
    assert.equal(witness.privateRequest().toString(), 'private-test');
    assert.equal(JSON.parse(witness.resume(Buffer.from('{}')).toString()).status, 'complete');
    assert.throws(() => witness.proveResult('bad'), typeError('entropy must be a Buffer'));
    assert.throws(() => witness.proveResult(Buffer.alloc(31)), (error) => error.status === 1);
    const recoveredState = witness.cancel();
    assert.throws(() => witness.advance(), /closed or consumed/);
    recoveredState.close();

    const nextState = client.takeState();
    const nextWitness = Witness.begin(target, nextState, Buffer.from('{}'), Buffer.from('{}'),
      Buffer.from('{}'), chainParameters, Buffer.from('srs'), Buffer.alloc(32));
    const coins = Buffer.alloc(32, 7);
    const invalidState = error => error.status === 3;
    assert.throws(() => nextWitness.proveResult(coins), invalidState);
    assert.equal(JSON.parse(nextWitness.advance()).status, 'need_host');
    assert.equal(JSON.parse(nextWitness.resume(Buffer.from('{}'))).status, 'complete');
    function checkResult() {
      const result = nextWitness.proveResult(coins);
      try { assert.equal(result.toString(), '{"amount":"14"}'); }
      finally { result.fill(0); }
    }
    checkResult();
    assert.throws(() => nextWitness.cancel(), invalidState);
    assert.throws(() => nextWitness.startClient(Buffer.alloc(0), coins), error => error.status === 1);
    checkResult();
    const provedClient = nextWitness.startClient(Buffer.from('{}'), Buffer.alloc(32));
    assert.throws(() => nextWitness.advance(), /closed or consumed/);
    provedClient.close();

    assert.throws(() => client.close(), (error) => error.status === 3);
    assert.equal(client.advance().equals(pending), true);
    client.close();
    assert.throws(() => client.advance(), /closed or consumed/);
    assert.throws(() => client.receiptMapLookup(mapKey, mapPlan), /closed or consumed/);
    localnet.close();
    target.close();
  } finally {
    rmSync(scratch, { recursive: true, force: true });
  }
});
