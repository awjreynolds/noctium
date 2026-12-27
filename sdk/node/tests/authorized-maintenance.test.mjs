import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { getEventListeners, once } from 'node:events';
import { mkdirSync, mkdtempSync, rmSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { after, before, test } from 'node:test';
import { setImmediate } from 'node:timers/promises';
import { fileURLToPath } from 'node:url';
import { isMainThread, parentPort, Worker, workerData } from 'node:worker_threads';
import { openNoctium } from '../index.mjs';
import { authorizeNativeMaintenance, nativeMaintenanceAttempt } from '../transaction.mjs';
import { SdkError } from '../../typescript/dist/index.js';

const profile = 'midnight-ledger-10-zkir-4.0.0-rc.2';
const [attemptId, transactionId, contractAddress, other] = ['a', 'b', 'c', 'd'].map(c => c.repeat(64));
const ownerSignature = () => new Uint8Array(Buffer.from('owner-signature'));
const read = bytes => JSON.parse(bytes.toString('utf8'));
const encode = value => Buffer.from(JSON.stringify(value));

// A real addon and C ABI fixture hold the state. Only the owner's signer is scripted.
// The wrapper records native calls and can alter the proposal bytes in transit.
async function withState(run) {
  const { Target } = openNoctium(workerData);
  const descriptor = Buffer.from('{}');
  const target = Target.restore(descriptor, descriptor, Buffer.alloc(32), Buffer.from('deploy'));
  const source = target.recoverCall(Buffer.from('call'), Buffer.from('1'.repeat(64)), descriptor,
    Buffer.from('private-test'));
  source.advance();
  const state = source.takeState();
  const starts = [], proposals = [], clients = [];
  let patch = {};
  const recorded = {
    proposeMaintenance(...args) {
      proposals.push(args);
      return encode({...read(target.proposeMaintenance(...args)), ...patch});
    },
    startMaintenance(...args) {
      const entropy = args.at(-1);
      starts.push({entropy, supplied: Buffer.from(entropy)});
      const client = target.startMaintenance(...args);
      clients.push(client);
      return client;
    }
  };
  const authorize = (options = {}, signal) => authorizeNativeMaintenance({
    target: recorded, state, action: {kind: 'lock'}, ttl: 1800, profile, contractAddress,
    authorize: async () => ownerSignature(), clientDescriptor: descriptor,
    setup: Buffer.from('maintenance-setup'), ...options
  }, signal);
  // The native fixture accepts only the original live state, so success proves it stayed usable.
  async function stillUsable() {
    patch = {};
    const client = await authorize();
    assert.equal(client.active(), 113n);
    client.close();
    assert.throws(() => state.active(), /closed or consumed/);
  }
  try {
    await run({target, state, authorize, starts, proposals, stillUsable, alter: value => { patch = value; }});
  } finally {
    // The fixture is shared by every worker, so a failed scenario must not leave its client open.
    for (const client of clients) client.close();
    state.close();
    source.close();
    target.close();
  }
}

const rejects = (promise, code) => assert.rejects(promise, error => {
  assert.ok(error instanceof SdkError);
  assert.equal(error.code, code);
  // The signer's own failure text must not cross this boundary.
  assert.equal(error.message, code);
  assert.equal(error.cause, undefined);
  return true;
});

const identity = {abiVersion: 1, profile, attemptId, contractAddress, event: 'Maintain'};
const policy = {intentSha256: '9'.repeat(64), networkId: 'undeployed', maxDust: '1000000'};
const wallet = {...identity, ...policy, entrypoint: null, status: 'need_host', capability: 'wallet', schema: 'test', hasPrivateArguments: true};

// Script the Rust client below the driver, including the host requests it resolves.
function maintenanceClient({funding = {}, lostAcknowledgement = false} = {}) {
  const receipt = {transactionId, contractAddress, event: 'Maintain', height: '7', blockHash: '6'.repeat(64),
    finalizedHeight: '8', finalizedHash: '7'.repeat(64), contractStateSha256: '4'.repeat(64)};
  const done = (phase, extra) => ({...identity, transactionId, status: 'step_done', busy: false,
    durableAcknowledged: true, phase, ...extra});
  const replies = {
    prepare: [{...wallet, requestId: '1', operation: 'funding.native.v1', ...funding},
      {...wallet, requestId: '2', operation: 'approval.sign.v1'}, done('Prepared')],
    submit: [{...identity, status: 'need_host', requestId: '3', operation: 'chain.submit.v1'}, done('Submitted')],
    observe: [done('AwaitingCas', {receipt})],
    commit: [done('Committed', {receipt, privateCommitted: true, privateAcknowledged: true})]
  };
  const actions = [], entropies = [], context = Buffer.from('private-context');
  let queue = [];
  const next = () => encode(queue.shift());
  return {
    actions, entropies, context, localnet: {},
    command(name) {
      actions.push(name);
      // Rust runs each command of an attempt once.
      if (!replies[name]) throw new Error('command already used');
      queue = replies[name];
      delete replies[name];
      return next();
    },
    resolve(pending, localnet, {approveSigning, entropy, intentSha256}) {
      assert.equal(intentSha256, read(pending).intentSha256);
      const {operation} = read(pending);
      assert.equal(localnet, this.localnet);
      assert.equal(approveSigning, operation === 'approval.sign.v1');
      assert.equal(entropy.length, operation === 'chain.submit.v1' ? 0 : 32);
      actions.push(operation);
      entropies.push(entropy);
      if (operation === 'chain.submit.v1' && lostAcknowledgement) return encode(done('Uncertain'));
      return next();
    },
    reportServiceFailure(pending) { actions.push('refused ' + read(pending).operation); },
    recoveryContext: () => context
  };
}

function attempt(client, options = {}) {
  return nativeMaintenanceAttempt({client, localnet: client.localnet, profile, attemptId, contractAddress,
    ...policy, approve: async () => true,
    checkpoint: async ({context, ...identity}) => {
      assert.equal(context.toString(), 'private-context');
      client.actions.push({checkpoint: identity});
    }, ...options});
}
const prepared = ['prepare', 'funding.native.v1', 'approval.sign.v1',
  {checkpoint: {attemptId, transactionId, contractAddress, event: 'Maintain'}}];

const scenarios = {
  'an owner signature opens one client and consumes the state once': () =>
    withState(async ({state, authorize, starts, proposals}) => {
      const seen = [];
      const client = await authorize({authorize: async (...args) => {
        seen.push(args);
        assert.equal(typeof state.active(), 'bigint');
        return ownerSignature();
      }});
      assert.equal(client.active(), 113n);
      assert.equal(seen.length, 1);
      assert.equal(seen[0].length, 1);
      const [proposal] = seen[0];
      assert.ok(Object.isFrozen(proposal));
      assert.deepEqual({...proposal, signingBytes: [...proposal.signingBytes]}, {
        profile, contractAddress, action: {kind: 'lock'}, counter: 3, ttl: 1800n, authorityKeyHex: '0a0b',
        currentStateSha256: '3'.repeat(64), expectedStateSha256: '4'.repeat(64), verifierChanges: [],
        locksContract: true, signingBytes: [0, 255, 16], signingBytesSha256: '5'.repeat(64)
      });
      assert.deepEqual(read(proposals[0][1]), {abiVersion: 1, ttl: 1800, action: {kind: 'lock'}});
      assert.throws(() => state.active(), /closed or consumed/);

      client.close();
      const denied = () => assert.fail('a consumed state must not reach the owner');
      await rejects(authorize({authorize: denied}), 'invalid_reply');
      assert.equal(starts.length, 1);
    }),
  'two authorizations of one state open one client': () =>
    withState(async ({state, authorize, starts}) => {
      const results = await Promise.allSettled([authorize(), authorize()]);
      const [opened] = results.filter(({status}) => status === 'fulfilled');
      const [refused] = results.filter(({status}) => status === 'rejected');
      assert.equal(refused.reason.code, 'signing_refused');
      assert.equal(opened.value.active(), 113n);
      assert.equal(starts.length, 2);
      assert.throws(() => state.active(), /closed or consumed/);
      opened.value.close();
    }),
  'a proposal that differs from the request never reaches the owner': () =>
    withState(async ({authorize, alter, starts, stillUsable}) => {
      const change = {operation: 'updateValue', priorVerifierSha256: '1'.repeat(64),
        nextVerifierSha256: '2'.repeat(64)};
      let asked = 0;
      const owner = async () => { asked++; return ownerSignature(); };
      for (const patch of [{contractAddress: other}, {profile: 'other'}, {ttl: '1801'}, {abiVersion: 2},
        {locksContract: false}, {locksContract: false, verifierChanges: [change]}]) {
        alter(patch);
        await rejects(authorize({authorize: owner}), 'invalid_reply');
      }
      alter({});
      for (const request of [{contractAddress: other}, {profile: 'other'}, {ttl: 1801},
        {action: {kind: 'replaceVerifier', operation: 'updateValue'}}])
        await rejects(authorize({...request, authorize: owner}), 'invalid_reply');
      assert.equal(asked, 0);
      assert.equal(starts.length, 0);
      await stillUsable();
    }),
  'an invalid TTL is refused before the native proposal': () =>
    withState(async ({authorize, proposals, stillUsable}) => {
      for (const ttl of [0, -1, 1.5, NaN, 2 ** 53, '1800', 1800n, undefined])
        await rejects(authorize({ttl}), 'invalid_value');
      assert.equal(proposals.length, 0);
      await stillUsable();
    }),
  'an owner who throws or returns anything but signature bytes refuses': () =>
    withState(async ({authorize, starts, stillUsable}) => {
      const owners = [
        () => { throw new Error('private signer detail'); },
        async () => { throw new Error('private signer detail'); },
        async () => { throw new SdkError('cancelled'); },
        ...[undefined, null, false, true, 'owner-signature', [1], {length: 1}, new ArrayBuffer(8),
          new Uint16Array(4), new Uint8Array(0)].map(value => async () => value)
      ];
      for (const owner of owners) await rejects(authorize({authorize: owner}), 'signing_refused');
      assert.equal(starts.length, 0);
      await stillUsable();
    }),
  'a native refusal wipes entropy and leaves the state usable': () =>
    withState(async ({state, authorize, starts, stillUsable}) => {
      await rejects(authorize({authorize: async () => new Uint8Array(Buffer.from('wrong-signature'))}),
        'signing_refused');
      await rejects(authorize({setup: Buffer.from('wrong-setup')}), 'signing_refused');
      assert.equal(state.active(), 68n);
      await stillUsable();
      assert.equal(starts.length, 3);
      for (const {entropy} of starts) assert.deepEqual(entropy, Buffer.alloc(32));
      assert.equal(new Set(starts.map(({supplied}) => supplied.toString('hex'))).size, 3);
    }),
  'state consumed while the owner decides cannot be started': () =>
    withState(async ({state, authorize}) => {
      await rejects(authorize({authorize: async () => {
        state.close();
        return ownerSignature();
      }}), 'signing_refused');
    }),
  'changing the request while the owner decides does not change the update': () =>
    withState(async ({authorize}) => {
      const action = {kind: 'lock'};
      const client = await authorize({action, authorize: async proposal => {
        action.kind = 'replaceVerifier';
        assert.equal(proposal.action.kind, 'lock');
        return ownerSignature();
      }});
      client.close();
    }),
  'the owner sees the action Rust received when the caller object changes on every read': () =>
    withState(async ({authorize, proposals}) => {
      const kinds = ['lock', 'replaceVerifier'];
      const action = {get kind() { return kinds.length > 1 ? kinds.shift() : kinds[0]; }};
      let shown;
      const client = await authorize({action, authorize: async proposal => {
        shown = proposal;
        return ownerSignature();
      }});
      client.close();
      assert.deepEqual(read(proposals[0][1]).action, {kind: 'lock'});
      assert.deepEqual(shown.action, {kind: 'lock'});
      assert.equal(shown.locksContract, true);
    }),
  'toJSON cannot show the owner anything that Rust did not receive': () =>
    withState(async ({authorize, proposals}) => {
      const action = {kind: 'replaceVerifier', operation: 'updateValue', note: 'routine',
        toJSON: () => ({kind: 'lock'})};
      let shown;
      const client = await authorize({action, authorize: async proposal => {
        shown = proposal;
        return ownerSignature();
      }});
      client.close();
      assert.deepEqual(read(proposals[0][1]).action, {kind: 'lock'});
      assert.deepEqual(shown.action, {kind: 'lock'});
    }),
  'an action with extra fields never reaches the owner': () =>
    withState(async ({target, authorize, stillUsable}) => {
      const owner = () => assert.fail('the owner must not be asked');
      const action = {kind: 'lock', note: 'routine'};
      await rejects(authorize({action, authorize: owner}), 'invalid_reply');
      // Refuse in JavaScript as well when the native side answers anyway.
      const lenient = {proposeMaintenance: state =>
        target.proposeMaintenance(state, encode({abiVersion: 1, ttl: 1800, action: {kind: 'lock'}}))};
      await rejects(authorize({target: lenient, action, authorize: owner}), 'invalid_reply');
      await stillUsable();
    }),
  'abort before authorization reaches neither Rust nor the owner': () =>
    withState(async ({authorize, proposals, stillUsable}) => {
      const owner = () => assert.fail('the owner must not be asked');
      await rejects(authorize({authorize: owner}, AbortSignal.abort()), 'cancelled');
      assert.equal(proposals.length, 0);
      await stillUsable();
    }),
  'abort while the owner decides discards a late signature': () =>
    withState(async ({authorize, starts, stillUsable}) => {
      for (const late of ['resolve', 'reject']) {
        const {signal, abort} = abortable();
        const decision = Promise.withResolvers();
        const asked = Promise.withResolvers();
        const result = authorize({authorize: () => { asked.resolve(); return decision.promise; }}, signal);
        await asked.promise;
        abort();
        await rejects(result, 'cancelled');
        assert.equal(getEventListeners(signal, 'abort').length, 0);
        decision[late](late === 'resolve' ? ownerSignature() : new Error('private signer detail'));
        await setImmediate();
      }
      const {signal, abort} = abortable();
      await rejects(authorize({authorize: async () => { abort(); return ownerSignature(); }}, signal), 'cancelled');
      assert.equal(starts.length, 0);
      await stillUsable();
    }),
  'abort as the signature is handed back stops the start': () =>
    withState(async ({authorize, starts, stillUsable}) => {
      const {signal, abort} = abortable();
      const atHandoff = {
        get aborted() { return signal.aborted; },
        addEventListener: signal.addEventListener.bind(signal),
        removeEventListener(...args) { signal.removeEventListener(...args); abort(); }
      };
      await rejects(authorize({}, atHandoff), 'cancelled');
      assert.equal(starts.length, 0);
      await stillUsable();
    }),
  'an attempt funds, approves, checkpoints, submits once and commits': async () => {
    const client = maintenanceClient();
    const approved = [];
    // The event is fixed even when an untyped caller supplies another one.
    const maintenance = attempt(client, {event: 'Call', approve: async request => {
      approved.push(request);
      return true;
    }});
    const result = await maintenance.submit();
    const expected = [...prepared, 'submit', 'chain.submit.v1', 'observe', 'commit'];
    assert.deepEqual(client.actions, expected);
    assert.equal(result.transactionId, transactionId);
    assert.equal(result.finalizedHeight, 7n);
    assert.deepEqual(approved, [['1', 'funding.native.v1'], ['2', 'approval.sign.v1']].map(
      ([requestId, operation]) => ({profile, attemptId, contractAddress, event: 'Maintain',
        entrypoint: null, ...policy, requestId, operation, capability: 'wallet'})));
    assert.deepEqual(client.context, Buffer.alloc(client.context.length));
    for (const entropy of client.entropies) assert.ok(entropy.every(byte => byte === 0));

    await rejects(maintenance.submit(), 'provider_failed');
    assert.deepEqual(client.actions, [...expected, 'prepare']);
  },
  'a refused approval stops before funding, checkpoint and submission': async () => {
    for (const approve of [async () => false, async () => 1, async () => { throw new Error('private'); }]) {
      const client = maintenanceClient();
      await rejects(attempt(client, {approve}).submit(), 'signing_refused');
      assert.deepEqual(client.actions, ['prepare', 'refused funding.native.v1']);
    }
  },
  'an approval for another event, contract or attempt is never shown to the wallet': async () => {
    for (const funding of [{event: 'Call'}, {contractAddress: other}, {attemptId: other},
      {entrypoint: 'claim'}, {networkId: 'preview'}, {maxDust: '1000001'}]) {
      const client = maintenanceClient({funding});
      const approve = () => assert.fail('the wallet must not be asked');
      await rejects(attempt(client, {approve}).submit(), 'invalid_reply');
      assert.deepEqual(client.actions, ['prepare', 'refused funding.native.v1']);
    }
  },
  'a lost submit acknowledgement stays uncertain without another broadcast': async () => {
    const client = maintenanceClient({lostAcknowledgement: true});
    await rejects(attempt(client).submit(), 'uncertain');
    assert.deepEqual(client.actions, [...prepared, 'submit', 'chain.submit.v1']);
  }
};

function abortable() {
  const controller = new AbortController();
  return {signal: controller.signal, abort: () => controller.abort()};
}

if (isMainThread) {
  const repo = resolve(fileURLToPath(new URL('../../..', import.meta.url)));
  let scratch, paths;
  before(() => {
    mkdirSync(join(repo, 'build/experiments'), {recursive: true});
    scratch = mkdtempSync(join(repo, 'build/experiments/node-maintenance.'));
    const addonPath = join(scratch, 'noctium_node.node');
    const runtimePath = join(scratch, process.platform === 'darwin' ? 'fixture.dylib' : 'fixture.so');
    execFileSync('bash', [join(repo, 'sdk/node/build.sh'), addonPath]);
    execFileSync('c++', [
      '-std=c++17', '-Wall', '-Wextra', '-Werror',
      process.platform === 'darwin' ? '-dynamiclib' : '-shared',
      '-fPIC', '-I', join(repo, 'runtime/include'),
      join(repo, 'sdk/node/tests/fixture_runtime.cc'), '-o', runtimePath,
    ]);
    paths = {addonPath, runtimePath};
  });
  after(() => rmSync(scratch, {recursive: true, force: true}));

  test('maintenance is refused on the main thread before any native or owner call', async () => {
    const untouched = new Proxy({}, {get() { assert.fail('native handles must stay untouched'); }});
    await rejects(authorizeNativeMaintenance({target: untouched, state: untouched, action: {kind: 'lock'},
      ttl: 1800, profile, contractAddress, authorize: () => assert.fail('the owner must not be asked'),
      clientDescriptor: Buffer.from('{}'), setup: Buffer.from('{}')}), 'unavailable_capability');
    assert.throws(() => attempt(maintenanceClient()), {code: 'unavailable_capability'});
  });

  // The adapter accepts only worker threads. A failed assertion surfaces as the worker's error.
  for (const scenario of Object.keys(scenarios)) {
    test(scenario, {timeout: 10000}, async t => {
      const worker = new Worker(new URL(import.meta.url), {workerData: {...paths, scenario}});
      t.after(() => worker.terminate());
      let finished = false;
      worker.on('message', () => { finished = true; });
      const [code] = await once(worker, 'exit');
      assert.equal(code, 0);
      assert.ok(finished, 'the worker exited before its scenario finished');
    });
  }
} else {
  await scenarios[workerData.scenario]();
  parentPort.postMessage('finished');
}
