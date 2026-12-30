import assert from 'node:assert/strict';
import { isDeepStrictEqual } from 'node:util';
import { setTimeout as delay } from 'node:timers/promises';
import { spawn } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import { constants, copyFileSync, mkdirSync, readFileSync } from 'node:fs';
import { cp, mkdir, mkdtemp, open, readFile, rename, rm, writeFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { isAbsolute, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { causeLine, describeCause, requirePublic } from './replay-worker.mjs';
import { changedParameters, planSha256, receiptIdentity, scalarFixture } from './scalar-fixture.mjs';
import { driveNativeWitness, nativeAttempt } from './node_modules/@noctium/sdk/node/transaction.mjs';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';

const PROFILE = 'midnight-ledger-10-zkir-4.0.0-rc.2';
const GENESIS = '1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf';
const { trustedManifestSha256: BUNDLE_SHA256, proofParametersSha256: SRS_SHA256 } = scalarFixture;
const DUST_SRS_SHA256 = 'ef08eb3fcf62df8f72c515cffa027e681808b530cb016eea104115545ef6d5c8';
const STATE_SHA256 = '30b870e204dfb45f07d75d9d95f61944ee7339ccbbbeacc44224f905c8dd89ac';
const EXPECTED_STATE_BYTES = 1486;
const keyCheck = Buffer.from(JSON.stringify({abiVersion: 1, k: 9, proofParametersSha256: SRS_SHA256}));
const LOOKUP = 'noctium.lookup.v1';
const READ = 'private_state.read.v1';
const STAGE = 'private_state.stage.v1';
const CAS = 'private_state.compare_exchange.v1';
const KEY = 'cache/last';
const NETWORK_ID = 'undeployed';
const MAX_DUST = '10000000000000000000000';
const SCRIPT = fileURLToPath(import.meta.url);
// Only these stage codes cross the worker and recovery-process boundaries.
// Assertion failures can contain private values, even when the message is fixed.
const failures = new Set([
  'node_setup_failed', 'node_deployment_failed', 'node_witness_failed', 'node_provider_refusal_failed',
  'node_signing_failed', 'node_submission_failed', 'node_finality_failed',
  'node_recovery_failed', 'node_conflict_failed', 'node_retry_failed',
  'node_crossed_id_failed', 'node_no_record_failed', 'node_stale_state_failed',
  'node_changed_parameters_failed',
]);
let failure = 'node_setup_failed';
let recoveryCause;

function chainParameters(localnet) {
  return Buffer.from(readJson(localnet.context()).chainParameters, 'hex');
}

function requiredAbsolute(name) {
  const value = process.env[name];
  if (!value || !isAbsolute(value)) throw new Error(`${name} must be an absolute path`);
  return resolve(value);
}

function requiredLoopbackEndpoint() {
  const value = process.env.NOCTIUM_REPLAY_ENDPOINT;
  if (!value) throw new Error('NOCTIUM_REPLAY_ENDPOINT must be set');
  const endpoint = new URL(value);
  assert.equal(endpoint.protocol, 'http:');
  assert.equal(endpoint.hostname, '127.0.0.1');
  assert.ok(Number(endpoint.port) >= 1024 && Number(endpoint.port) <= 65535);
  assert.equal(endpoint.pathname, '/');
  assert.equal(endpoint.username, '');
  assert.equal(endpoint.password, '');
  assert.equal(endpoint.search, '');
  assert.equal(endpoint.hash, '');
  return endpoint.href;
}

function digest(bytes) {
  return createHash('sha256').update(bytes).digest('hex');
}

function jsonBytes(value) {
  return Buffer.from(JSON.stringify(value));
}

function readJson(bytes) {
  return JSON.parse(bytes.toString('utf8'));
}

// Project only the public fields consumed by the independent ledger audit.
function finalityReceipt({event, transactionId, contractAddress, height, blockHash,
  finalizedHeight, finalizedHash, extrinsicHash, extrinsicIndex, contractStateSha256}) {
  for (const value of [height, finalizedHeight]) {
    assert.ok(typeof value === 'string' && /^[1-9][0-9]{0,19}$/.test(value) && BigInt(value) < 1n << 64n);
  }
  assert.ok(Number.isInteger(extrinsicIndex) && extrinsicIndex >= 0 && extrinsicIndex < 2 ** 32);
  return {event, transactionId, contractAddress, height, blockHash,
    finalizedHeight, finalizedHash, extrinsicHash, extrinsicIndex, contractStateSha256};
}

function attemptId() {
  return randomBytes(32).toString('hex');
}

function zero(bytes) {
  if (Buffer.isBuffer(bytes)) bytes.fill(0);
}

function requiredCapability(id, namespace, keyPrefix, operations) {
  return { id, namespace, keyPrefix, operations };
}

function hostContext(namespace, id, providers, baseRevision = 'r0') {
  const context = {
    protocolVersion: 1,
    namespace,
    baseRevision,
    attemptId: id,
    providers: [],
    operations: [],
    commitCapability: 'commit',
    capabilities: [
      requiredCapability('private', namespace, 'cache/', [READ, STAGE]),
      requiredCapability('commit', namespace, 'cache/', [CAS]),
    ],
  };
  if (!providers) return context;
  context.capabilities.push(requiredCapability('lookup', namespace, 'lookup/', [LOOKUP]));
  context.operations = [
    { operation: READ, argumentSchema: { key: 'Key' }, resultSchema: 'UIntRange<256>' },
    {
      operation: LOOKUP,
      argumentSchema: { seed: 'UIntRange<256>' },
      resultSchema: 'UIntRange<256>',
    },
  ];
  context.providers = [
    { input: 'cache', operation: READ, capability: 'private', arguments: { key: KEY } },
    { input: 'lookup', operation: LOOKUP, capability: 'lookup', arguments: {} },
  ];
  return context;
}

function parseStatus(bytes) {
  return readJson(bytes);
}

function privateValue(localnet, namespace, key) {
  const bytes = localnet.privateValue(namespace, key);
  try {
    return readJson(bytes);
  } finally {
    zero(bytes);
  }
}

async function driveClaimWitness(witness, context, input, calls, onRefusal, signal, replies, seed = '7') {
  const expected = onRefusal ? ['cache', 'cache', 'lookup'] : ['cache', 'cache', 'lookup', 'cache', 'lookup'];
  const observed = {
    advance: () => witness.advance(),
    privateRequest() {
      const bytes = witness.privateRequest();
      let checked = false;
      try {
        const request = readJson(bytes);
        const staged = request.invocationWrites?.[KEY];
        assert.ok(staged?.type === 'UIntRange<256>' && staged.value === '1',
          'witness has no expected staged write');
        checked = true;
        return bytes;
      } finally {
        if (!checked) zero(bytes);
      }
    },
    resume(bytes) {
      const reply = readJson(bytes);
      replies?.push(reply.outcome);
      assert.equal(reply.outcome, onRefusal && calls.length === expected.length ? 'error' : 'value');
      return witness.resume(bytes);
    },
  };
  try {
    await driveNativeWitness(observed, context, {async respond(name, args, request) {
      assert.equal(name, expected[calls.length], 'unexpected witness callback');
      if (name === 'cache') assert.equal(args.key, KEY);
      else assert.ok(args.seed === seed, 'unexpected lookup argument');
      calls.push(name);
      return input.respond(name, args, request);
    }}, signal);
  } catch (error) {
    if (!onRefusal || calls.length !== expected.length || error?.code !== 'provider_failed') throw error;
    assert.ok(error instanceof Error && error.name === 'SdkError' && error.message === 'provider_failed' &&
      error.attemptId === undefined && error.cause === undefined &&
      Object.keys(error).every(key => ['name', 'code', 'attemptId'].includes(key)),
      'unexpected public witness refusal');
    onRefusal();
    throw error;
  }
  assert.ok(!onRefusal, 'refused witness completed');
  assert.deepEqual(calls, expected);
}

// The witness still owns the current state until proof preparation starts.
async function prepareClaimClient(witness, context, input, options) {
  const {signal, SdkError, onCancelled, onRefusal, restoreState, start, seed} = options;
  const calls = [];
  const replies = onCancelled ? [] : undefined;
  try {
    try {
      await driveClaimWitness(witness, context, input, calls, onRefusal, signal, replies, seed);
      if (signal?.aborted) throw new SdkError('cancelled');
    } catch (error) {
      if (signal?.aborted && error?.code === 'cancelled') {
        const state = witness.cancel();
        restoreState(state);
        onCancelled?.(state, calls, replies);
      }
      throw error;
    }
    return {client: start(), calls};
  } finally {
    witness.close();
  }
}

function journalHash(path, allowMissing = false) {
  let bytes;
  try {
    bytes = readFileSync(path);
    return digest(bytes);
  } catch (error) {
    if (allowMissing && error.code === 'ENOENT') return null;
    throw error;
  } finally {
    zero(bytes);
  }
}

function stagedCancellationProbe({signal, localnet, namespace, statePath, targetStatePath, scratch}) {
  assert.ok(signal && !signal.aborted, 'staged cancellation must start with a live signal');
  function snapshot() {
    assert.equal(privateValue(localnet, namespace, KEY), null);
    assert.equal(journalHash(join(scratch, 'Call-identity.json'), true), null);
    assert.equal(journalHash(join(scratch, 'Call-recovery.bin'), true), null);
    return [journalHash(statePath), journalHash(targetStatePath, true)];
  }
  const before = snapshot();
  return (state, calls, replies) => {
    assert.ok(state && signal.aborted, 'cancelled witness did not return its state');
    assert.deepEqual(calls, ['cache', 'cache', 'lookup']);
    assert.deepEqual(replies, ['value', 'value']);
    assert.deepEqual(snapshot(), before, 'witness cancellation changed the durable journal');
  };
}

function developmentAttempt(client, localnet, attemptId, contractAddress, event, scratch, options = {}) {
  return nativeAttempt({
    client, localnet, profile: PROFILE, attemptId, contractAddress, event,
    intentSha256: readJson(client.advance()).intentSha256,
    entrypoint: event === 'Call' ? 'claim' : null, networkId: NETWORK_ID, maxDust: MAX_DUST,
    approve: async request => {
      assert.equal(request.attemptId, attemptId);
      return request.operation === 'funding.native.v1' || request.operation === 'approval.sign.v1';
    },
    async checkpoint({ context, transactionId }) {
      await writePrivate(join(scratch, event + '-recovery.bin'), context);
      await writePrivate(join(scratch, event + '-identity.json'), jsonBytes({attemptId, transactionId}));
    },
    ...options,
  });
}

// Let the shared host classify failures in post-submit checks and detachment.
function qualifiedSubmission(handle, attemptId, transaction, inspect) {
  let receipt, inspected = false;
  return {
    attemptId,
    transaction: {
      async submit(options) {
        receipt = await transaction.submit(options);
        return receipt;
      },
    },
    async close() {
      // The host retries a failed close. Inspect once, then only release the handle.
      if (inspected) return handle.close();
      inspected = true;
      try { return await inspect(readJson(handle.advance()), receipt); }
      finally { handle.close(); }
    },
  };
}

// Bind a refused signing request to its Rust failure before retrying the call.
async function checkSigningRefusal(client, localnet, attemptId, contractAddress, scratch, statePath, signal) {
  const snapshot = () => {
    const bytes = readFileSync(statePath);
    try { return digest(bytes); } finally { zero(bytes); }
  };
  const before = snapshot();
  const beforeSigning = ['chain.snapshot.v1', 'funding.native.v1'];
  let submissions = 0;
  let resolved = 0, refusedRequestId, failureReported = false;
  const guarded = {
    advance: () => client.advance(),
    command(name) {
      assert.ok(name === 'prepare' || name === 'cancel');
      return client.command(name);
    },
    resolve(pending, host, options) {
      if (readJson(pending).operation === 'chain.submit.v1') submissions++;
      assert.ok(resolved < beforeSigning.length && readJson(pending).operation === beforeSigning[resolved],
        'unexpected host request during signing refusal');
      resolved++;
      return client.resolve(pending, host, options);
    },
    reportServiceFailure(pending) {
      const request = readJson(pending);
      assert.ok(!failureReported && refusedRequestId !== undefined &&
        request.operation === 'approval.sign.v1' && request.requestId === refusedRequestId &&
        request.attemptId === attemptId && request.contractAddress === contractAddress && request.event === 'Call');
      failureReported = true;
      return client.reportServiceFailure(pending);
    },
  };
  const denied = developmentAttempt(guarded, localnet, attemptId, contractAddress, 'Call', scratch, {
    approve: async request => {
      if (request.operation === 'funding.native.v1') return true;
      assert.equal(request.operation, 'approval.sign.v1');
      assert.equal(refusedRequestId, undefined);
      refusedRequestId = request.requestId;
      return false;
    },
  });
  try {
    await denied.submit({signal});
    assert.fail('unexpected signing success');
  } catch (error) {
    if (error?.code !== 'signing_refused') throw error;
  }
  const failed = readJson(client.advance());
  assert.ok(resolved === beforeSigning.length && failureReported &&
    failed.status === 'step_error' && failed.error === 'noctium_client_Approval' && failed.busy === false &&
    failed.transactionId === undefined && failed.receipt === undefined);
  assert.equal(snapshot(), before, 'signing refusal changed the durable journal');
  return submissions;
}

// Abort on a later turn. Keep the progress Promise pending while checking
// the durable outcome, so awaiting the callback forever cannot pass.
function heldProgress(phase, attemptId, status) {
  const controller = new AbortController();
  const events = [];
  let release, expire, timer, abort, snapshot;
  const pending = new Promise(resolve => { release = resolve; });
  const deadline = new Promise((_, reject) => { expire = reject; });
  return {
    options: {
      signal: controller.signal,
      onProgress(event) {
        events.push([event.kind, event.phase, event.attemptId]);
        if (event.phase !== phase || snapshot) return;
        snapshot = status();
        timer = setTimeout(() => expire(Error('progress interruption timed out')), 5000);
        abort = setTimeout(() => controller.abort(), 0);
        return pending;
      },
    },
    async interrupted(operation) {
      const prepared = phase === 'Prepared';
      await assert.rejects(Promise.race([operation, deadline]), error =>
        prepared ? error.code === 'cancelled' && error.attemptId === undefined :
          error.code === 'uncertain' && error.attemptId === attemptId);
      const accepted = phase === 'Accepted';
      assert.ok(controller.signal.aborted && snapshot?.phase === (accepted ? 'AwaitingCas' : phase));
      const phases = {Prepared: ['Prepared'], Accepted: ['Prepared', 'Submitted', 'Accepted'],
        Committed: ['Accepted', 'Committed']}[phase];
      assert.deepEqual(events, phases.map(name => ['transaction', name, attemptId]));
      return snapshot;
    },
    close() {
      clearTimeout(timer);
      clearTimeout(abort);
      release();
    },
  };
}

// The C ABI permits one deployment per target. Give the cancelled deployment
// its own target and private store, leaving the main deployment untouched.
async function checkPreSubmit({Target, Localnet, targetDescriptor, stateConfiguration,
  clientDescriptorBytes, localnetConfig, seed, srs, scratch}) {
  const journalDirectory = join(scratch, 'cancelled-client');
  const targetDirectory = join(scratch, 'cancelled-target');
  await mkdir(journalDirectory, {mode: 0o700});
  await mkdir(targetDirectory, {mode: 0o700});
  const statePath = join(journalDirectory, 'state.json');
  const id = attemptId();
  const namespace = `cancel-${id.slice(0, 24)}`;
  const entropy = randomBytes(32);
  const walletSeed = Buffer.from(seed);
  let localnet, target, client;
  const progress = heldProgress('Prepared', id, () => readJson(client.advance()));
  try {
    localnet = Localnet.open(jsonBytes({...localnetConfig, journalDirectory}), walletSeed);
    target = Target.begin(jsonBytes({...targetDescriptor, journalDirectory: targetDirectory}),
      stateConfiguration, entropy);
    const {contractAddress} = readJson(target.metadata);
    const setup = {hostContext: hostContext(namespace, id, false), stages: []};
    target.checkKeys(keyCheck, srs);
    client = target.startDeployment(Buffer.from('claim'), clientDescriptorBytes, jsonBytes(setup));
    const identity = {attemptId: id, contractAddress, event: 'Deploy',
      intentSha256: readJson(client.advance()).intentSha256};
    const commands = [], approvals = [], resolved = [], refused = new Set();
    let checkpoints = 0;
    const guarded = {
      advance: () => client.advance(),
      command(name) {
        commands.push(name);
        assert.ok(name === 'prepare' || name === 'cancel');
        return client.command(name);
      },
      resolve(pending, host, options) {
        const {operation} = readJson(pending);
        resolved.push(operation);
        // A crossed identity may reach the read-only snapshot only.
        if (refused.size < 5) assert.equal(operation, 'chain.snapshot.v1');
        assert.ok(['chain.snapshot.v1', 'funding.native.v1', 'approval.sign.v1', 'journal.persist.v1']
          .includes(operation));
        return client.resolve(pending, host, options);
      },
      reportServiceFailure(pending) {
        const request = readJson(pending);
        assert.ok(request.operation === 'funding.native.v1' && request.attemptId === id &&
          request.contractAddress === contractAddress && request.event === 'Deploy' &&
          !refused.has(request.requestId));
        refused.add(request.requestId);
        return client.reportServiceFailure(pending);
      },
      recoveryContext() { return client.recoveryContext(); },
    };
    const attempt = overrides => developmentAttempt(guarded, localnet, id, contractAddress, 'Deploy', scratch, {
      ...overrides,
      approve: async request => {
        approvals.push(request.operation);
        return true;
      },
      checkpoint: async () => { ++checkpoints; throw Error('unexpected checkpoint'); },
    });
    // Cross the expected identity one field at a time. Rust supplies the
    // original funding request and consumes the failure on each retry.
    const different = hex => (hex[0] === '0' ? '1' : '0') + hex.slice(1);
    for (const crossed of [{attemptId: different(id)}, {event: 'Call'},
      {contractAddress: different(contractAddress)}, {intentSha256: undefined},
      {intentSha256: different(identity.intentSha256)}]) {
      const code = !('intentSha256' in crossed) ? 'invalid_reply' :
        crossed.intentSha256 ? 'intent_sha256_mismatch' : 'missing_intent_sha256';
      await assert.rejects(attempt(crossed).submit(), {code});
      const failed = readJson(client.advance());
      assert.ok(failed.status === 'step_error' && failed.error === 'noctium_client_Funding' &&
        !failed.transactionId && refused.size === commands.length && approvals.length === 0 && checkpoints === 0);
      await assert.rejects(readFile(statePath), {code: 'ENOENT'});
    }
    assert.equal(refused.size, 5);
    assert.deepEqual(resolved, Array(5).fill('chain.snapshot.v1'));
    resolved.length = 0;
    const prepared = await progress.interrupted(attempt(identity).submit(progress.options));
    assert.deepEqual(commands, [...Array(6).fill('prepare'), 'cancel']);
    assert.deepEqual(approvals, ['funding.native.v1', 'approval.sign.v1']);
    assert.deepEqual(resolved, ['chain.snapshot.v1', ...approvals, 'journal.persist.v1']);
    assert.equal(checkpoints, 0);
    const cancelled = readJson(client.advance());
    assert.ok(prepared.phase === 'Prepared' && prepared.durableAcknowledged === false &&
      cancelled.status === 'step_done' && cancelled.phase === 'Cancelled' && cancelled.durableAcknowledged === true &&
      cancelled.attemptId === id && cancelled.contractAddress === contractAddress && cancelled.event === 'Deploy' &&
      cancelled.transactionId === prepared.transactionId && !cancelled.receipt && !('privateRevision' in cancelled));
    assert.equal(privateValue(localnet, namespace, KEY), null);
    client.close();
    const bytes = await readFile(statePath);
    let stored;
    try {
      const state = readJson(bytes);
      const entry = state.attempts[id];
      assert.ok(Object.keys(state.attempts).length === 1 && entry.phase === 'Cancelled' && entry.revision === 1 &&
        !Object.keys(state.namespaces).length && !Object.keys(state.receipts).length);
      stored = Buffer.from(entry.bytes);
      const record = readJson(stored);
      assert.ok(digest(stored) === entry.digest && record.phase === 'Cancelled' && record.cas === null &&
        record.identity.attemptId === id && record.identity.transactionId === prepared.transactionId &&
        record.identity.baseRevision === 'r0' && record.bound.contractAddress === contractAddress &&
        record.bound.event === 'Deploy');
    } finally {
      zero(stored);
      zero(bytes);
    }
    return {crossedApprovalsRefused: true, preparedCancellationDurable: true, preparedProgressInterrupted: true};
  } finally {
    progress.close();
    zero(entropy);
    zero(walletSeed);
    try { client?.close(); } finally {
      try { target?.close(); } finally { localnet?.close(); }
    }
  }
}

// Only the installed development worker sees opaque service handles. Apply the
// real operation in Rust, discard its reply and leave the client pending.
function discardReply(addon, client, pending, localnet) {
  assert.ok(client.advance().equals(pending));
  const token = addon.clientRequest(client.active());
  try {
    const reply = addon.localnetResolve(localnet.active(), token, false, Buffer.alloc(0));
    addon.serviceFree(reply);
  } finally {
    addon.serviceFree(token);
  }
}

// The next persist must come from the driver, never from this wrapper.
function lostAcknowledgements(client, addonPath, journalDirectory, namespace, attemptId, scratch) {
  const addon = createRequire(import.meta.url)(addonPath);
  const path = join(journalDirectory, 'state.json');
  let first, retryId, transactionId, broadcasts = 0, persists = 0;
  function inspect(phase, revision) {
    const bytes = readFileSync(path);
    let record;
    try {
      const state = readJson(bytes);
      const stored = state.attempts[attemptId];
      assert.ok(state.namespaces[namespace].revision === 1 && !state.receipts[attemptId]);
      if (!phase) return assert.ok(!stored);
      assert.ok(stored.phase === phase && stored.revision === revision);
      record = Buffer.from(stored.bytes);
      const value = readJson(record);
      // DirectoryJournal maps the private Persisted phase to Prepared.
      assert.ok(value.phase === (phase === 'Prepared' ? 'Persisted' : phase) &&
        value.identity.attemptId === attemptId && value.identity.transactionId === transactionId &&
        value.identity.baseRevision === 'r1' && digest(record) === stored.digest);
      return digest(bytes);
    } finally {
      zero(record);
      zero(bytes);
    }
  }
  return {
    client: {
      advance: () => client.advance(),
      command: name => client.command(name),
      recoveryContext: () => client.recoveryContext(),
      reportServiceFailure: pending => client.reportServiceFailure(pending),
      resolve(pending, localnet, options) {
        const request = readJson(pending);
        if (request.operation === 'chain.submit.v1') {
          assert.ok(++broadcasts === 1 && persists === 3, 'unexpected second broadcast');
          inspect('Submitted', 2);
          // Retain the real predecessor on a private copy for a delayed recovery.
          const copy = join(scratch, 'delayed-journal');
          mkdirSync(copy, {mode: 0o700});
          copyFileSync(path, join(copy, 'state.json'), constants.COPYFILE_EXCL);
          discardReply(addon, client, pending, localnet);
          return client.reportServiceFailure(pending);
        }
        if (request.operation !== 'journal.persist.v1') return client.resolve(pending, localnet, options);
        if (++persists === 1) {
          const checkpoint = readJson(readFileSync(join(scratch, 'Call-identity.json')));
          assert.ok(checkpoint.attemptId === attemptId);
          transactionId = checkpoint.transactionId;
          inspect();
          discardReply(addon, client, pending, localnet);
          first = inspect('Prepared', 1);
          const next = client.reportServiceFailure(pending);
          const retry = readJson(next);
          assert.ok(retry.status === 'need_host' && retry.operation === request.operation &&
            retry.requestId !== request.requestId && retry.capability === request.capability &&
            retry.schema === request.schema);
          retryId = retry.requestId;
          return next;
        }
        if (persists === 2) {
          assert.ok(retryId && request.requestId === retryId && broadcasts === 0);
          const next = client.resolve(pending, localnet, options);
          assert.ok(inspect('Prepared', 1) === first, 'retry changed the journal');
          return next;
        }
        return client.resolve(pending, localnet, options);
      },
    },
    verify() {
      assert.ok(broadcasts === 1 && persists === 4);
      inspect('Uncertain', 3);
      return true;
    },
  };
}

// Replay the two real snapshots on a disposable directory. Both Submitted and
// Uncertain admit acceptance, so a phase guard alone cannot reject this write.
async function delayedPersist(client, localnet, scratch, current, identity, contractAddress) {
  const {attemptId, transactionId} = identity;
  const path = join(scratch, 'delayed-journal', 'state.json');
  const snapshot = () => {
    const bytes = readFileSync(path);
    try { return digest(bytes); } finally { zero(bytes); }
  };
  let loaded = false, expected;
  const delayed = {
    advance: () => client.advance(),
    command(name) {
      assert.equal(name, 'observe');
      return client.command(name);
    },
    resolve(pending, host, options) {
      const {operation} = readJson(pending);
      if (operation === 'journal.load.v1') {
        assert.ok(!loaded);
        const next = client.resolve(pending, host, options);
        const status = readJson(next);
        assert.ok(status.status === 'step_done' && status.phase === 'Submitted' &&
          status.transactionId === transactionId && status.durableAcknowledged === true);
        loaded = true;
        return next;
      }
      assert.ok(loaded && !expected);
      if (operation === 'journal.persist.v1') {
        // Advance only the copy to the real Uncertain@3. Rust still expects 2.
        copyFileSync(current, path);
        expected = snapshot();
      } else assert.equal(operation, 'chain.observe.v1');
      return client.resolve(pending, host, options);
    },
  };
  const attempt = developmentAttempt(delayed, localnet, attemptId, contractAddress, 'Call', scratch,
    {approve: async () => false});
  await assert.rejects(attempt.recover(transactionId), {code: 'uncertain', attemptId});
  const failed = readJson(client.advance());
  assert.ok(expected && snapshot() === expected && failed.status === 'step_error' &&
    failed.error === 'noctium_client_Persistence' && failed.phase === 'AwaitingCas' &&
    failed.attemptId === attemptId && failed.transactionId === transactionId &&
    failed.durableAcknowledged === false && !failed.receipt && !('privateCommitted' in failed));
  const pending = client.command('reload');
  assert.equal(readJson(pending).operation, 'journal.load.v1');
  const restored = readJson(client.resolve(pending, localnet));
  assert.ok(restored.status === 'step_done' && restored.phase === (process.env.NOCTIUM_ACK_MODE === 'lost' ? 'Uncertain' : 'Submitted') &&
    restored.attemptId === attemptId && restored.transactionId === transactionId &&
    restored.durableAcknowledged === true && snapshot() === expected);
}

function readJournal(path) {
  const bytes = readFileSync(path);
  try { return readJson(bytes); } finally { zero(bytes); }
}

// The addon binds an opaque reply to its request before Rust consumes it.
function resolveTerminalRetry(addon, client, localnet, pending, crossedId) {
  assert.ok(client.advance().equals(pending));
  const {abiVersion, requestId, operation, capability, schema, profile} = readJson(pending);
  const metadata = {abiVersion, requestId, operation, capability, schema, profile};
  const honest = jsonBytes(metadata);
  const crossed = jsonBytes({...metadata, requestId: crossedId});
  let request, reply;
  function release(token) {
    if (token === undefined) return;
    try { addon.serviceFree(token); } catch (error) {
      // A successful resume already revoked both tokens.
      if (error.status !== 2) throw error;
    }
  }
  try {
    request = addon.clientRequest(client.active());
    reply = addon.localnetResolve(localnet.active(), request, false, Buffer.alloc(0));
    assert.throws(() => addon.clientResume(client.active(), crossed, reply), {status: 4});
    assert.ok(client.advance().equals(pending), 'crossed reply consumed the live request');
    return readJson(addon.clientResume(client.active(), honest, reply));
  } finally {
    zero(honest);
    zero(crossed);
    try { release(reply); } finally { release(request); }
  }
}

async function retryCrossedTerminal({addon, client, localnet, probe, failed, original, terminalWritten,
  predecessor, journal}) {
  const {attemptId, transactionId} = failed;
  const used = new Set([original.requestId]);
  function nextPersist() {
    const pending = client.command('commit');
    const request = readJson(pending);
    assert.ok(request.status === 'need_host' && request.operation === 'journal.persist.v1' &&
      request.abiVersion === original.abiVersion && request.profile === original.profile &&
      request.schema === original.schema && request.capability === original.capability &&
      !used.has(request.requestId));
    used.add(request.requestId);
    return {pending, requestId: request.requestId};
  }

  // Model a stale acknowledgement in the already-open, isolated journal. The
  // native addon generates the typed reply from these exact terminal bytes.
  const terminal = terminalWritten.attempts[attemptId];
  assert.ok(terminal.phase === 'Committed' && terminal.revision === predecessor + 1);
  const stale = {...terminalWritten, attempts: {
    ...terminalWritten.attempts, [attemptId]: {...terminal, revision: predecessor}
  }};
  const shadow = join(probe.directory, 'state.json');
  const staged = join(probe.directory, 'terminal-probe.json');
  const bytes = jsonBytes(stale);
  try {
    await writePrivate(staged, bytes);
    await rename(staged, shadow);
  } finally { zero(bytes); }

  const first = nextPersist();
  const refused = readJson(client.resolve(first.pending, probe.localnet));
  assert.ok(refused.status === 'step_error' && refused.error === 'noctium_client_Identity' &&
    refused.phase === 'Committed' && refused.attemptId === attemptId && refused.transactionId === transactionId &&
    refused.privateCommitted === true && refused.privateRevision === failed.privateRevision &&
    refused.privateAcknowledged === false && refused.durableAcknowledged === false &&
    isDeepStrictEqual(refused.receipt, failed.receipt), 'stale terminal acknowledgement escaped');
  assert.throws(() => client.close(), {status: 3});
  assert.ok(isDeepStrictEqual(readJournal(shadow), stale) && isDeepStrictEqual(journal(), terminalWritten),
    'stale terminal acknowledgement changed a journal');

  const retry = nextPersist();
  return resolveTerminalRetry(addon, client, localnet, retry.pending, first.requestId);
}

function privateCommitLoss(addonPath, journalDirectory, namespace, {attemptId, transactionId}) {
  const addon = createRequire(import.meta.url)(addonPath);
  const path = join(journalDirectory, 'state.json');
  let applied, inclusion, lostRequest, terminalRequest, terminalWritten, retries = 0;
  const journal = () => readJournal(path);
  function record(state) {
    const stored = state.attempts[attemptId];
    const bytes = Buffer.from(stored.bytes);
    try {
      assert.ok(digest(bytes) === stored.digest);
      return readJson(bytes);
    } finally { zero(bytes); }
  }
  function unchanged() {
    assert.ok(isDeepStrictEqual(journal(), applied), 'unexpected change to applied journal');
  }
  function awaiting(status) {
    assert.ok(status.attemptId === attemptId && status.transactionId === transactionId &&
      status.phase === 'AwaitingCas' && !('privateAcknowledged' in status) &&
      !('privateCommitted' in status) && !('privateRevision' in status));
  }
  return {
    wrap(client, drop) {
      return {
        advance: () => client.advance(),
        command: name => client.command(name),
        resolve(pending, localnet, options) {
          const request = readJson(pending);
          assert.notEqual(request.operation, 'chain.submit.v1');
          if (terminalRequest && !terminalWritten) {
            assert.ok(!drop && request.operation === 'journal.persist.v1' &&
              request.requestId === terminalRequest.requestId);
            unchanged();
            // Apply only the terminal persist, then drop its typed acknowledgement.
            discardReply(addon, client, pending, localnet);
            terminalWritten = journal();
            const stored = terminalWritten.attempts[attemptId];
            const terminal = record(terminalWritten);
            assert.ok(stored.phase === 'Committed' && terminal.phase === 'Committed' &&
              stored.revision === applied.attempts[attemptId].revision + 1 &&
              stored.body === applied.attempts[attemptId].body &&
              isDeepStrictEqual(terminal.cas, applied.receipts[attemptId]) &&
              isDeepStrictEqual(terminalWritten.receipts, applied.receipts) &&
              isDeepStrictEqual(terminalWritten.namespaces, applied.namespaces));
            return client.reportServiceFailure(pending);
          }
          if (request.operation !== CAS) return client.resolve(pending, localnet, options);
          if (!drop) {
            assert.ok(++retries === 1 && request.requestId !== lostRequest.requestId &&
              request.schema === lostRequest.schema && request.capability === lostRequest.capability);
            unchanged();
            const next = client.resolve(pending, localnet, options);
            unchanged();
            terminalRequest = readJson(next);
            assert.ok(terminalRequest.status === 'need_host' &&
              terminalRequest.operation === 'journal.persist.v1');
            return next;
          }
          assert.ok(!lostRequest && request.schema === 'native.cas-receipt.v1');
          const before = journal();
          const accepted = record(before);
          assert.ok(before.attempts[attemptId].phase === 'AwaitingCas' &&
            accepted.phase === 'Accepted' && accepted.cas === null &&
            accepted.identity.attemptId === attemptId && accepted.identity.transactionId === transactionId &&
            accepted.identity.baseRevision === 'r1' && !before.receipts[attemptId] &&
            before.namespaces[namespace].revision === 1 && !(KEY in before.namespaces[namespace].values));
          discardReply(addon, client, pending, localnet);
          applied = journal();
          const expected = {identity: accepted.identity, revision: 'r2', committed: true};
          assert.ok(isDeepStrictEqual(applied.attempts, before.attempts) &&
            isDeepStrictEqual(applied.receipts, {...before.receipts, [attemptId]: expected}) &&
            applied.namespaces[namespace].revision === 2 &&
            applied.namespaces[namespace].values[KEY].value === '14');
          lostRequest = request;
          return client.reportServiceFailure(pending);
        },
      };
    },
    verifyLoss(client, localnet) {
      assert.ok(lostRequest);
      const failed = readJson(client.advance());
      awaiting(failed);
      assert.ok(failed.status === 'step_error' && failed.error === 'noctium_client_Persistence' &&
        failed.durableAcknowledged === false && failed.receipt.transactionId === transactionId);
      const {finalizedHeight, finalizedHash, ...included} = failed.receipt;
      inclusion = included;
      unchanged();
      // A failed step blocks detach. Reload the pending durable record without
      // acknowledging the commit, then close both handles before recovery.
      const pending = client.command('reload');
      assert.equal(readJson(pending).operation, 'journal.load.v1');
      const loaded = readJson(client.resolve(pending, localnet));
      awaiting(loaded);
      assert.ok(loaded.status === 'step_done' && loaded.durableAcknowledged === true);
      unchanged();
    },
    async retryTerminal(client, localnet, probe) {
      assert.ok(terminalWritten && terminalRequest && retries === 1);
      const failed = readJson(client.advance());
      const {finalizedHeight, finalizedHash, ...included} = failed.receipt;
      assert.ok(failed.status === 'step_error' && failed.error === 'noctium_client_Persistence' &&
        failed.phase === 'Committed' && failed.attemptId === attemptId &&
        failed.transactionId === transactionId && failed.privateCommitted === true &&
        failed.privateAcknowledged === false && failed.durableAcknowledged === false &&
        failed.privateRevision === 'r2' && isDeepStrictEqual(included, inclusion));
      assert.ok(isDeepStrictEqual(journal(), terminalWritten));
      const resumed = await retryCrossedTerminal({
        addon, client, localnet, probe, failed, original: terminalRequest, terminalWritten,
        predecessor: applied.attempts[attemptId].revision, journal
      });
      assert.ok(resumed.status === 'step_done' && resumed.phase === 'Committed' &&
        resumed.attemptId === attemptId && resumed.transactionId === transactionId &&
        resumed.privateCommitted === true && resumed.privateAcknowledged === true &&
        resumed.durableAcknowledged === true && resumed.privateRevision === 'r2' &&
        isDeepStrictEqual(resumed.receipt, failed.receipt) &&
        isDeepStrictEqual(journal(), terminalWritten));
    },
    verifyCommit(state, status) {
      const {finalizedHeight, finalizedHash, ...included} = status.receipt;
      const terminal = record(state);
      assert.ok(retries === 1 && isDeepStrictEqual(included, inclusion) &&
        isDeepStrictEqual(state, terminalWritten) &&
        status.privateRevision === 'r2' && status.privateAcknowledged === true &&
        status.durableAcknowledged === true && state.attempts[attemptId].phase === 'Committed' &&
        state.attempts[attemptId].revision === applied.attempts[attemptId].revision + 1 &&
        terminal.phase === 'Committed' && isDeepStrictEqual(terminal.cas, applied.receipts[attemptId]) &&
        isDeepStrictEqual(state.receipts, applied.receipts) &&
        isDeepStrictEqual(state.namespaces, applied.namespaces));
      return true;
    },
  };
}

async function writePrivate(path, bytes) {
  const file = await open(path, 'wx', 0o600);
  try {
    await file.writeFile(bytes);
    await file.sync();
  } finally {
    await file.close();
  }
}

// Opt in during the lost-acknowledgement live replay.
function crashAfterAcceptedFollowup() {
  return process.env.NOCTIUM_ACK_MODE === 'lost' && process.env.NOCTIUM_CRASH_AFTER_ACCEPTANCE === '1';
}

// The main thread flushes the checkpoint evidence before ending the process.
// A timeout here would let finally blocks close the writer before termination.
function holdAcceptedWriter(result) {
  const latch = new Int32Array(new SharedArrayBuffer(4));
  parentPort.postMessage({ok: true, kill: true, result});
  Atomics.wait(latch, 0, 0);
  assert.fail('unexpected writer wakeup');
}

async function recoveryProcess(scratch, mode) {
  const child = spawn(process.execPath, [SCRIPT, mode, scratch], {
    stdio: ['ignore', 'pipe', 'pipe'],
    env: process.env,
  });
  let stdout = '';
  let stderr = '';
  child.stdout.setEncoding('utf8');
  child.stderr.setEncoding('utf8');
  child.stdout.on('data', (value) => { stdout += value; });
  child.stderr.on('data', (value) => { stderr += value; });
  const {exitCode, signal} = await new Promise((resolveExit, reject) => {
    child.once('error', reject);
    child.once('close', (exitCode, signal) => resolveExit({exitCode, signal}));
  });
  if (mode === '--recover' && crashAfterAcceptedFollowup()) {
    assert.equal(exitCode, null, 'acceptance writer exited normally');
    assert.equal(signal, 'SIGKILL', 'acceptance writer was not killed');
    const checkpoint = readJson(await readFile(join(scratch, 'followup', 'restart.json')));
    assert.equal(checkpoint.writer, child.pid);
    return {...JSON.parse(stdout.trim()), followupRecoveryProcessKilled: true};
  }
  if (exitCode !== 0) {
    const lines = stderr.split('\n');
    failure = lines.find(line => failures.has(line)) ?? failure;
    recoveryCause = lines.find(line => causeLine.test(line));
    throw new Error('recovery process failed');
  }
  return JSON.parse(stdout.trim());
}

async function openRuntime() {
  const addonPath = requiredAbsolute('NOCTIUM_REPLAY_ADDON');
  const runtimePath = requiredAbsolute('NOCTIUM_REPLAY_RUNTIME');
  const { openNoctium } = await import('./node_modules/@noctium/sdk/node/index.mjs');
  return { ...openNoctium({ addonPath, runtimePath }), addonPath, runtimePath };
}

function workerMetadata(versions, target) {
  assert.equal(target.status, 'contract_target_ready');
  assert.deepEqual(target.operations, ['claim']);
  const {profile, contractName, contractAddress, abiVersion} = target;
  return {...versions, abiVersion, binding: {profile, contract: contractName, entrypoint: target.operations[0]},
    contractAddress};
}

function qualifyFollowupJournal(before, after, attemptId, namespace, transactionId, phase) {
  assert.equal(after.attempts[attemptId]?.phase, phase);
  assert.deepEqual(after.attempts, {...before.attempts, [attemptId]: after.attempts[attemptId]});
  if (phase === 'AwaitingCas') {
    assert.deepEqual(after.receipts, before.receipts);
    assert.deepEqual(after.namespaces, before.namespaces);
    return before.namespaces[namespace].values[KEY];
  }
  const cas = after.receipts[attemptId];
  assert.ok(cas?.committed && cas.revision === 'r3' && cas.identity.baseRevision === 'r2' &&
    cas.identity.attemptId === attemptId && cas.identity.transactionId === transactionId);
  assert.deepEqual(after.receipts, {...before.receipts, [attemptId]: cas});
  const value = {type: 'UIntRange<256>', value: '18'};
  assert.deepEqual(after.namespaces, {
    ...before.namespaces, [namespace]: {revision: 3, values: {...before.namespaces[namespace].values, [KEY]: value}},
  });
  return value;
}

async function runRecoveredContinuation({Witness, SdkError, target, client, localnet, publicInfo, ttl, srs,
  descriptorBytes, plan, scratch, journalPath, journalAfterRetry, firstReceipt, runContinuation,
  interruptBeforeCas = false, crashAfterAcceptance}) {
  const {namespace, contractAddress, metadata, deploymentAttemptId} = publicInfo;
  const probeId = attemptId();
  const id = attemptId();
  assert.notEqual(id, probeId);
  for (const candidate of [probeId, id]) {
    assert.notEqual(candidate, deploymentAttemptId);
    assert.ok(!journalAfterRetry.attempts[candidate] && !journalAfterRetry.receipts[candidate]);
  }
  const probeContext = hostContext(namespace, probeId, true, 'r2');
  const context = hostContext(namespace, id, true, 'r2');
  const descriptor = {abiVersion: 1, operation: 'claim', k: 9, ttl, proofParametersSha256: SRS_SHA256};
  const expected = '18';
  const seed = '9';
  let state, followup, followupReceipt;
  const progress = interruptBeforeCas && !crashAfterAcceptance ?
    heldProgress('Accepted', id, () => readJson(followup.advance())) : undefined;
  const crashOptions = crashAfterAcceptance && {
    async onProgress(event) {
      if (event.phase !== 'Accepted') return;
      assert.deepEqual([event.kind, event.attemptId], ['transaction', id]);
      await crashAfterAcceptance(checkInterrupted(readJson(followup.advance())));
      assert.fail('acceptance writer resumed');
    },
  };
  function checkInclusion(raw) {
    const finalized = finalityReceipt(raw);
    assert.equal(finalized.event, 'Call');
    assert.equal(finalized.contractAddress, contractAddress);
    assert.notEqual(finalized.transactionId, firstReceipt.transactionId);
    assert.ok(BigInt(finalized.height) > BigInt(firstReceipt.height), 'follow-up did not follow the first call');
    return finalized;
  }
  function checkInterrupted(status) {
    const finalized = checkInclusion(status.receipt);
    assert.equal(status.status, 'step_done');
    assert.equal(status.phase, 'AwaitingCas');
    assert.equal(status.attemptId, id);
    assert.equal(status.transactionId, finalized.transactionId);
    assert.equal(status.durableAcknowledged, true);
    assert.ok(!('privateAcknowledged' in status) && !('privateCommitted' in status) && !('privateRevision' in status));
    const value = qualifyFollowupJournal(journalAfterRetry, readJournal(journalPath), id,
      namespace, finalized.transactionId, 'AwaitingCas');
    assert.deepEqual(value, {type: 'UIntRange<256>', value: '14'});
    assert.deepEqual(privateValue(localnet, namespace, KEY), value);
    return finalized;
  }
  function begin(inputs, context) {
    const entropy = randomBytes(32);
    try {
      const witness = Witness.begin(target, state, jsonBytes(descriptor), jsonBytes(inputs),
        jsonBytes(context), chainParameters(localnet), srs, entropy);
      state = undefined;
      return witness;
    } finally { zero(entropy); }
  }
  try {
    state = client.takeState();
    assert.throws(() => client.takeState(), (error) => error.status === 3);
    const recoveredState = state;
    const probe = begin({expected, seed}, probeContext);
    try {
      assert.throws(() => recoveredState.active(), /closed or consumed/);
      const status = readJson(probe.advance());
      assert.equal(status.status, 'need_host');
      assert.equal(status.request.attemptId, probeId);
      assert.equal(status.request.operation, READ);
      assert.equal(status.request.capability, 'private');
      state = probe.cancel();
      assert.throws(() => probe.advance(), /closed or consumed/);
    } finally { probe.close(); }
    assert.deepEqual(readJournal(journalPath), journalAfterRetry, 'cancelled continuation changed the journal');

    const followupScratch = join(scratch, 'followup');
    await mkdir(followupScratch, {mode: 0o700});
    const submit = () => runContinuation({
      metadata,
      async openCall(input, {signal} = {}) {
        assert.deepEqual(input.public, {expected});
        assert.deepEqual(input.private, {seed});
        assert.ok(state, 'missing state from the cancelled witness');
        const witness = begin({...input.public, ...input.private}, context);
        ({client: followup} = await prepareClaimClient(witness, context, input, {
          signal, SdkError, seed, restoreState: cancelled => { state = cancelled; },
          start() {
            const entropy = randomBytes(32);
            try { return witness.startClient(descriptorBytes, entropy); }
            finally { zero(entropy); }
          },
        }));
        const call = developmentAttempt(followup, localnet, id, contractAddress, 'Call', followupScratch);
        return {
          ...qualifiedSubmission(followup, id, call, (status, receipt) => {
            if (!receipt) return;
            assert.equal(status.phase, 'Committed');
            assert.equal(status.attemptId, id);
            assert.equal(status.transactionId, receipt.transactionId);
            assert.equal(status.privateCommitted, true);
            assert.equal(status.privateAcknowledged, true);
            assert.equal(status.privateRevision, 'r3');
            assert.equal(status.durableAcknowledged, true);
            const finalized = checkInclusion(status.receipt);
            assert.deepEqual(receipt, {
              attemptId: id, contractAddress, transactionId: finalized.transactionId,
              finalizedHeight: BigInt(finalized.height), finalizedHash: finalized.blockHash,
              contractStateSha256: finalized.contractStateSha256,
            });
            const cell = readJson(followup.receiptCell(jsonBytes({
              abiVersion: status.abiVersion, name: 'total', keys: [], planSha256,
              stateSha256: finalized.contractStateSha256,
            }), plan));
            assert.deepEqual(cell, {abiVersion: status.abiVersion, kind: 'cell', value: expected});
            const value = qualifyFollowupJournal(journalAfterRetry, readJournal(journalPath), id,
              namespace, finalized.transactionId, 'Committed');
            assert.deepEqual(privateValue(localnet, namespace, KEY), value);
            followupReceipt = finalized;
          }),
          result: null,
        };
      },
      close() { state?.close(); },
    }, id, crashOptions || progress?.options);
    if (progress) {
      const status = await progress.interrupted(submit());
      // The host preserves the interrupted submission error even if detaching fails.
      followup.close();
      return checkInterrupted(status);
    }
    const submitted = await submit();
    assert.ok(followupReceipt && submitted.receipt.transactionId === followupReceipt.transactionId);
    return followupReceipt;
  } finally {
    progress?.close();
    state?.close();
  }
}

async function recoverFinalizedFollowup({restoreTarget, localnet, publicInfo, descriptorBytes, plan, scratch,
  journalPath, firstIdentity, followupReceipt, journalBeforeInterruptedCall}) {
  const checkpoint = join(scratch, 'followup');
  const {attemptId, transactionId} = readJson(await readFile(join(checkpoint, 'Call-identity.json')));
  const {namespace, contractAddress, deploymentAttemptId} = publicInfo;
  let journal = readJournal(journalPath);
  assert.notEqual(attemptId, firstIdentity.attemptId);
  assert.notEqual(attemptId, deploymentAttemptId);
  assert.equal(transactionId, followupReceipt.transactionId);
  if (journalBeforeInterruptedCall) {
    qualifyFollowupJournal(journalBeforeInterruptedCall, journal, attemptId, namespace, transactionId, 'AwaitingCas');
  } else {
    assert.equal(journal.attempts[attemptId]?.phase, 'Committed');
    assert.equal(journal.receipts[attemptId]?.identity.transactionId, transactionId);
  }
  const {finalizedHeight, finalizedHash, ...inclusion} = followupReceipt;
  let head = finalizedHeight;
  let hash = finalizedHash;
  const value = {type: 'UIntRange<256>', value: '18'};
  let committed = followupReceipt;
  const restored = restoreTarget();
  try {
    for (let pass = 0; pass < 2; pass++) {
      const resumesCas = Boolean(journalBeforeInterruptedCall) && pass === 0;
      const context = await readFile(join(checkpoint, 'Call-recovery.bin'));
      let handle;
      try {
        handle = restored.recoverCall(Buffer.from(attemptId), Buffer.from(transactionId), descriptorBytes, context);
      } finally {
        zero(context);
      }
      try {
        let casRequests = 0;
        // Restrict native commands to observing and committing the retained call.
        const recoveryClient = {
          advance: () => handle.advance(),
          command(command) {
            assert.ok(command === 'observe' || command === 'commit', 'unexpected follow-up recovery command');
            return handle.command(command);
          },
          resolve(pending, host, options) {
            const {operation} = readJson(pending);
            assert.notEqual(operation, 'chain.submit.v1');
            if (operation === CAS) casRequests++;
            return handle.resolve(pending, host, options);
          },
        };
        const attempt = nativeAttempt({
          client: recoveryClient, localnet, profile: PROFILE, attemptId, contractAddress, event: 'Call',
          approve: () => assert.fail('follow-up recovery requested approval'),
          checkpoint: () => assert.fail('follow-up recovery tried to replace the checkpoint'),
        });
        const progress = [];
        const recovered = await attempt.recover(transactionId, {onProgress: event => progress.push(event.phase)});
        assert.equal(casRequests, resumesCas ? 1 : 0, 'unexpected follow-up recovery CAS request count');
        assert.deepEqual(progress, ['Accepted', 'Committed']);
        assert.deepEqual(recovered, {
          attemptId, contractAddress, transactionId, finalizedHeight: BigInt(inclusion.height),
          finalizedHash: inclusion.blockHash, contractStateSha256: inclusion.contractStateSha256,
        });
        const status = readJson(handle.advance());
        assert.equal(status.phase, 'Committed');
        assert.equal(status.privateCommitted, true);
        assert.equal(status.privateAcknowledged, true);
        assert.equal(status.durableAcknowledged, true);
        assert.equal(status.privateRevision, 'r3');
        const finalized = finalityReceipt(status.receipt);
        const {finalizedHeight: later, finalizedHash: laterHash, ...retained} = finalized;
        assert.deepEqual(retained, inclusion);
        assert.ok(BigInt(later) >= BigInt(head));
        assert.equal(later === head, laterHash === hash);
        head = later;
        hash = laterHash;
        const cell = readJson(handle.receiptCell(jsonBytes({
          abiVersion: status.abiVersion, name: 'total', keys: [], planSha256,
          stateSha256: inclusion.contractStateSha256,
        }), plan));
        assert.deepEqual(cell, {abiVersion: status.abiVersion, kind: 'cell', value: value.value});
        const after = readJournal(journalPath);
        if (resumesCas) {
          qualifyFollowupJournal(journalBeforeInterruptedCall, after, attemptId, namespace, transactionId, 'Committed');
          journal = after;
          committed = finalized;
        } else {
          assert.deepEqual(after, journal, 'follow-up recovery changed the journal');
        }
        assert.deepEqual(privateValue(localnet, namespace, KEY), value);
      } finally {
        handle.close();
      }
    }
    return committed;
  } finally {
    restored.close();
  }
}

const refusals = ['crossedIdRefused', 'noRecordRefused', 'staleStateRefused', 'changedParametersRefused'];

// Recovery must refuse another transaction ID and an unknown attempt without touching the
// journal. A call proved against an older state must stop before it asks for funding.
async function checkRefusedAttempts({Client, Localnet, Witness, SdkError, runContinuation, restoreTarget,
  localnet, localnetConfig, seed, publicInfo, descriptorBytes, scratch, journalPath, identity, ttl, srs}) {
  const {namespace, contractAddress, metadata, deploymentReceipt} = publicInfo;
  const before = readJournal(journalPath);
  const context = await readFile(join(scratch, 'Call-recovery.bin'));
  async function refuse(host, transactionId, code, nativeError) {
    const client = Client.recover(descriptorBytes, Buffer.from(context), transactionId);
    try {
      const attempt = developmentAttempt(client, host, identity.attemptId, contractAddress, 'Call', scratch,
        {approve: () => assert.fail('refused recovery requested approval')});
      await assert.rejects(attempt.recover(transactionId), {code, attemptId: identity.attemptId});
      const status = readJson(client.advance());
      assert.ok(status.status === 'step_error' && status.error === nativeError && !status.receipt);
    } finally { client.close(); }
  }
  try {
    failure = 'node_crossed_id_failed';
    for (const crossed of [deploymentReceipt.transactionId, attemptId()]) {
      await refuse(localnet, crossed, 'uncertain', 'noctium_client_Identity');
    }
    assert.deepEqual(readJournal(journalPath), before, 'crossed recovery changed the journal');

    failure = 'node_no_record_failed';
    const journalDirectory = join(scratch, 'empty-journal');
    await mkdir(journalDirectory, {mode: 0o700});
    const empty = Localnet.open(jsonBytes({...localnetConfig, journalDirectory}), Buffer.from(seed));
    try {
      await refuse(empty, identity.transactionId, 'no_record', 'noctium_client_NoRecord');
      await assert.rejects(readFile(join(journalDirectory, 'state.json')), {code: 'ENOENT'});
    } finally { empty.close(); }
    assert.deepEqual(readJournal(journalPath), before, 'unknown recovery changed the journal');

    async function refuseCall(stage, parameters, code) {
      failure = 'node_recovery_failed';
      const target = restoreTarget();
      let first, state, late;
      try {
        first = target.recoverCall(Buffer.from(identity.attemptId), Buffer.from(identity.transactionId),
          descriptorBytes, Buffer.from(context));
        await developmentAttempt(first, localnet, identity.attemptId, contractAddress, 'Call', scratch,
          {approve: () => assert.fail('repeat recovery requested approval')}).recover(identity.transactionId);
        state = first.takeState();
        const id = attemptId();
        const operations = [];
        failure = stage;
        await assert.rejects(runContinuation({
          metadata,
          async openCall(input, {signal} = {}) {
            const [witnessEntropy, provingEntropy] = [randomBytes(32), randomBytes(32)];
            const host = hostContext(namespace, id, true, 'r3');
            try {
              const witness = Witness.begin(target, state, jsonBytes({abiVersion: 1, operation: 'claim', k: 9, ttl,
                proofParametersSha256: SRS_SHA256}), jsonBytes({...input.public, ...input.private}),
              jsonBytes(host), parameters, srs, witnessEntropy);
              state = undefined;
              ({client: late} = await prepareClaimClient(witness, host, input, {
                signal, SdkError, seed: input.private.seed, restoreState: value => { state = value; },
                start: () => witness.startClient(descriptorBytes, provingEntropy),
              }));
            } finally { zero(witnessEntropy); zero(provingEntropy); }
            const recording = {
              command: name => late.command(name),
              advance: () => late.advance(),
              reportServiceFailure: pending => late.reportServiceFailure(pending),
              recoveryContext: () => late.recoveryContext(),
              resolve(pending, service, options) {
                operations.push(readJson(pending).operation);
                return late.resolve(pending, service, options);
              },
            };
            const attempt = developmentAttempt(recording, localnet, id, contractAddress, 'Call', scratch, {
              approve: () => assert.fail('refused call requested approval'),
              checkpoint: () => assert.fail('refused call reached a checkpoint'),
            });
            return {attemptId: id, result: null, transaction: attempt, close: () => late.close()};
          },
          close() {},
        }, id), {code});
        assert.deepEqual(operations, ['chain.snapshot.v1']);
        assert.deepEqual(readJournal(journalPath), before, 'refused call changed the journal');
      } finally {
        state?.close();
        first?.close();
        target.close();
      }
    }
    const current = chainParameters(localnet);
    const changed = field => Buffer.from(changedParameters(current, field));
    await refuseCall('node_stale_state_failed', current, 'stale_state');
    await refuseCall('node_changed_parameters_failed', changed('bridgeMinimum'), 'chain_parameters_changed');
    await refuseCall('node_changed_parameters_failed', changed('feePrice'), 'stale_state');
    return {crossedIdRefused: true, noRecordRefused: true, staleStateRefused: true, changedParametersRefused: true};
  } finally { zero(context); }
}

function deploymentCheckpoint(Target, localnetConfig, descriptorBytes, publicInfo, fixture, ttl) {
  const checkpoint = {
    target: {
      abiVersion: 1,
      profile: PROFILE,
      ttl,
      journalDirectory: localnetConfig.journalDirectory,
      operations: [{bundleDirectory: join(fixture, 'bundle'), trustedManifestSha256: BUNDLE_SHA256}],
    },
    client: readJson(descriptorBytes),
    transactionId: publicInfo.deploymentReceipt.transactionId,
    contractAddress: publicInfo.contractAddress,
  };
  function restoreDeployment(fields) {
    const entropy = randomBytes(32);
    try {
      return Target.restore(jsonBytes({...checkpoint, ...fields}), jsonBytes({state: {}}),
        entropy, Buffer.from(publicInfo.deploymentAttemptId));
    } finally {
      zero(entropy);
    }
  }
  return {checkpoint, restoreDeployment};
}

function journalFingerprint(journal) {
  const bytes = jsonBytes(journal);
  try { return digest(bytes); } finally { zero(bytes); }
}

function restartJournal(record, journal, attemptId, interrupted) {
  assert.ok(Number.isSafeInteger(record.writer) && record.writer > 0 && record.writer !== process.pid,
    'follow-up recovery needs another process');
  assert.ok(Number.isSafeInteger(record.ttl) && record.ttl > 0, 'invalid restore TTL');
  assert.equal(journalFingerprint(journal), record.journalDigest, 'journal changed between processes');
  assert.equal(journal.attempts[attemptId]?.phase, interrupted ? 'AwaitingCas' : 'Committed');
  if (!interrupted) return undefined;
  assert.ok(!Object.hasOwn(journal.receipts, attemptId));
  // The writer already checked every earlier entry against the first committed call.
  // Reconstruct the same baseline without writing a second copy of private state.
  const attempts = {...journal.attempts};
  delete attempts[attemptId];
  return {...journal, attempts};
}

async function runFollowupRecovery(scratch) {
  failure = 'node_recovery_failed';
  const {Target, Client, Witness, Localnet} = await openRuntime();
  const configBytes = await readFile(join(scratch, 'localnet-config.json'));
  const localnetConfig = readJson(configBytes);
  const descriptorBytes = await readFile(join(scratch, 'client-descriptor.json'));
  const publicInfo = readJson(await readFile(join(scratch, 'public-info.json')));
  const firstIdentity = readJson(await readFile(join(scratch, 'Call-identity.json')));
  const checkpoint = join(scratch, 'followup');
  const record = readJson(await readFile(join(checkpoint, 'restart.json')));
  const {attemptId} = readJson(await readFile(join(checkpoint, 'Call-identity.json')));
  const journalPath = join(localnetConfig.journalDirectory, 'state.json');
  const journalBeforeInterruptedCall = restartJournal(record, readJournal(journalPath), attemptId,
    process.env.NOCTIUM_ACK_MODE === 'lost');
  const fixture = requiredAbsolute('NOCTIUM_REPLAY_FIXTURE');
  const plan = await readFile(join(fixture, 'bundle/plan/entrypoint.impact.json'));
  assert.equal(digest(plan), planSha256);
  const seed = Buffer.alloc(32);
  seed[31] = 1;
  let localnet;
  try {
    localnet = Localnet.open(configBytes, seed);
    const chain = readJson(localnet.context());
    assert.equal(chain.profile, PROFILE);
    assert.equal(chain.genesis, GENESIS);
    const {restoreDeployment} = deploymentCheckpoint(Target, localnetConfig, descriptorBytes, publicInfo,
      fixture, record.ttl);
    const followupReceipt = await recoverFinalizedFollowup({
      restoreTarget: () => restoreDeployment({}), localnet, publicInfo, descriptorBytes, plan, scratch,
      journalPath, firstIdentity, followupReceipt: finalityReceipt(record.receipt), journalBeforeInterruptedCall,
    });
    const srs = await readFile(join(fixture, 'web/srs'));
    assert.equal(digest(srs), SRS_SHA256);
    const {runContinuation} = await import(requiredAbsolute('NOCTIUM_FRESH_APP'));
    const {SdkError} = await import('@noctium/sdk');
    const refused = await checkRefusedAttempts({
      Client, Localnet, Witness, SdkError, runContinuation, restoreTarget: () => restoreDeployment({}),
      localnet, localnetConfig, seed, publicInfo, descriptorBytes, scratch, journalPath,
      identity: firstIdentity, ttl: record.ttl, srs,
    });
    return {followupReceipt, followupCommitted: true, ...refused};
  } finally {
    zero(seed);
    localnet?.close();
  }
}

async function spawnRecovery(scratch, launch = recoveryProcess) {
  const first = await launch(scratch, '--recover');
  const next = await launch(scratch, '--recover-followup');
  const claims = [...refusals, 'followupCommitted'];
  for (const claim of claims) assert.equal(next[claim], true, claim);
  const inclusion = ({finalizedHeight, finalizedHash, ...receipt}) => receipt;
  assert.deepEqual(inclusion(next.followupReceipt), inclusion(first.followupReceipt));
  return {...first, followupReceipt: next.followupReceipt, ...Object.fromEntries(claims.map(claim => [claim, true]))};
}

async function runRecovery(scratch) {
  failure = 'node_recovery_failed';
  const { Target, Witness, Client, Localnet, addonPath } = await openRuntime();
  const configBytes = await readFile(join(scratch, 'localnet-config.json'));
  const localnetConfig = readJson(configBytes);
  const descriptorBytes = await readFile(join(scratch, 'client-descriptor.json'));
  const publicInfo = readJson(await readFile(join(scratch, 'public-info.json')));
  const contextPath = join(scratch, 'Call-recovery.bin');
  const identity = readJson(await readFile(join(scratch, 'Call-identity.json')));
  const recoveryContext = await readFile(contextPath);
  const seed = Buffer.alloc(32);
  seed[31] = 1;
  let localnet;
  let client;
  let chain;
  let commitLoss;
  let delayed, recoveryHost, target;
  const delayedDirectory = join(scratch, 'delayed-journal');
  let staleJournalRevisionRejected = false;
  let stalePrivateRevisionRejected = false;
  let continueFromRecovery = false;
  try {
    const lost = process.env.NOCTIUM_ACK_MODE === 'lost';
    {
      failure = 'node_conflict_failed';
      const current = lost ? join(localnetConfig.journalDirectory, 'state.json') : join(scratch, 'advanced.json');
      const state = readJson(await readFile(lost ? current : join(delayedDirectory, 'state.json')));
      const original = state.attempts[identity.attemptId];
      assert.ok(original.phase === (lost ? 'Uncertain' : 'Submitted') &&
        original.revision === (lost ? 3 : 2) && !state.receipts[identity.attemptId]);
      if (!lost) {
        original.revision++;
        await writePrivate(current, jsonBytes(state));
      }
      delayed = Localnet.open(jsonBytes({...localnetConfig, journalDirectory: delayedDirectory}), Buffer.from(seed));
      let earlier;
      try {
        earlier = Client.recover(descriptorBytes, Buffer.from(recoveryContext), identity.transactionId);
        await delayedPersist(earlier, delayed, scratch, current, identity, publicInfo.contractAddress);
        staleJournalRevisionRejected = true;
      } finally { earlier?.close(); }
      // Model another writer on a copy. Leave the real recovery journal untouched.
      const journalDirectory = join(scratch, 'stale-journal');
      await mkdir(journalDirectory, { mode: 0o700 });
      const ns = state.namespaces[publicInfo.namespace];
      assert.equal(ns.revision, 1);
      ns.revision++;
      const statePath = join(journalDirectory, 'state.json');
      await writePrivate(statePath, jsonBytes(state));
      async function checkConflict() {
        const other = Localnet.open(jsonBytes({ ...localnetConfig, journalDirectory }), Buffer.from(seed));
        let stale;
        try {
          stale = Client.recover(descriptorBytes, Buffer.from(recoveryContext), identity.transactionId);
          const attempt = developmentAttempt(stale, other, identity.attemptId, publicInfo.contractAddress,
            'Call', scratch, { approve: async () => false });
          await assert.rejects(attempt.recover(identity.transactionId),
            { code: 'conflicted', attemptId: identity.attemptId });
        } finally {
          stale?.close();
          other.close();
        }
        return readJson(await readFile(statePath));
      }
      const conflict = await checkConflict();
      const cached = conflict.receipts[identity.attemptId];
      assert.equal(cached?.committed, false);
      assert.equal(cached.revision, 'r2');
      assert.equal(conflict.attempts[identity.attemptId].phase, 'Conflicted');
      assert.equal(conflict.attempts[identity.attemptId].revision, 5);
      assert.equal(Object.keys(conflict.receipts).length, Object.keys(state.receipts).length + 1);
      assert.ok(isDeepStrictEqual(conflict.namespaces[publicInfo.namespace], ns),
        'conflict changed private state');
      const retried = await checkConflict();
      assert.ok(isDeepStrictEqual(retried.attempts, conflict.attempts), 'retry changed stored attempts');
      assert.ok(isDeepStrictEqual(retried.receipts, conflict.receipts), 'retry changed CAS receipts');
      assert.ok(isDeepStrictEqual(retried.namespaces, conflict.namespaces), 'retry changed private state');
      stalePrivateRevisionRejected = true;
      failure = 'node_recovery_failed';
    }
    if (lost) {
      commitLoss = privateCommitLoss(addonPath, localnetConfig.journalDirectory, publicInfo.namespace, identity);
      const firstHost = Localnet.open(configBytes, Buffer.from(seed));
      let firstClient;
      try {
        firstClient = Client.recover(descriptorBytes, recoveryContext, identity.transactionId);
        const attempt = developmentAttempt(commitLoss.wrap(firstClient, true), firstHost,
          identity.attemptId, publicInfo.contractAddress, 'Call', scratch, {approve: async () => false});
        const progress = [];
        await assert.rejects(attempt.recover(identity.transactionId, {
          onProgress: event => progress.push(event.phase),
        }), {code: 'uncertain', attemptId: identity.attemptId});
        assert.deepEqual(progress, ['Accepted']);
        commitLoss.verifyLoss(firstClient, firstHost);
      } finally {
        try { firstClient?.close(); } finally { firstHost.close(); }
      }
    }
    localnet = Localnet.open(configBytes, seed);
    chain = readJson(localnet.context());
    assert.equal(chain.profile, PROFILE);
    assert.equal(chain.genesis, GENESIS);
    if (commitLoss) client = Client.recover(descriptorBytes, recoveryContext, identity.transactionId);
  } catch (error) {
    try { localnet?.close(); } catch {}
    try { delayed?.close(); } catch {}
    throw error;
  } finally {
    zero(seed);
    zero(recoveryContext);
  }
  try {
    const recoveryOptions = {approve: async () => { throw Error('unexpected recovery approval'); }};
    if (commitLoss) {
      const restored = developmentAttempt(commitLoss.wrap(client, false), localnet,
        identity.attemptId, publicInfo.contractAddress, 'Call', scratch, recoveryOptions);
      const progress = [];
      await assert.rejects(restored.recover(identity.transactionId, {
        onProgress: event => progress.push(event.phase),
      }), {code: 'uncertain', attemptId: identity.attemptId});
      assert.deepEqual(progress, ['Accepted']);
      await commitLoss.retryTerminal(client, localnet, {localnet: delayed, directory: delayedDirectory});
      delayed.close();
      delayed = undefined;
      client.close();
      client = undefined;
    }
    const {recoverClaim, openRecoveryHost} = await import(requiredAbsolute('NOCTIUM_REPLAY_APP'));
    const plan = await readFile(join(requiredAbsolute('NOCTIUM_REPLAY_FIXTURE'), 'bundle/plan/entrypoint.impact.json'));
    assert.equal(digest(plan), planSha256);
    const boundIdentity = {...identity, contractAddress: publicInfo.contractAddress, planSha256};
    recoveryHost = openRecoveryHost({
      metadata: publicInfo.metadata,
      attemptId: identity.attemptId,
      async openRecovery() {
        const context = await readFile(contextPath);
        try {
          if (continueFromRecovery) {
            const attemptId = Buffer.from(identity.attemptId);
            const transactionId = Buffer.from(identity.transactionId);
            const deployId = Buffer.from(publicInfo.deploymentAttemptId);
            const deployTransactionId = Buffer.from(publicInfo.deploymentReceipt.transactionId);
            assert.throws(() => target.recoverCall(deployId, transactionId, descriptorBytes, context),
              (error) => error.status === 4);
            assert.throws(() => target.recoverCall(attemptId, deployTransactionId, descriptorBytes, context),
              (error) => error.status === 4);
            const deployContext = await readFile(join(scratch, 'Deploy-recovery.bin'));
            try {
              assert.throws(() => target.recoverCall(deployId, deployTransactionId, descriptorBytes, deployContext),
                (error) => error.status === 4);
            } finally {
              zero(deployContext);
            }
            client = target.recoverCall(attemptId, transactionId, descriptorBytes, context);
            assert.throws(() => client.takeState(), (error) => error.status === 3);
          } else {
            client = Client.recover(descriptorBytes, context, identity.transactionId);
          }
        } finally {
          zero(context);
        }
        const handle = client;
        return {
          identity: boundIdentity,
          transaction: developmentAttempt(handle, localnet, identity.attemptId, publicInfo.contractAddress,
            'Call', scratch, recoveryOptions),
          readCell: request => readJson(handle.receiptCell(jsonBytes(request), plan)),
          close() {
            handle.close();
            client = undefined;
          },
        };
      },
      close() { localnet.close(); },
    });
    const receipt = await recoverClaim(boundIdentity, recoveryHost);
    assert.equal(receipt.transactionId, identity.transactionId);
    const committed = readJson(client.advance());
    assert.equal(committed.phase, 'Committed');
    assert.equal(committed.privateCommitted, true);
    assert.equal(committed.receipt.event, 'Call');
    assert.equal(committed.receipt.contractAddress, publicInfo.contractAddress);
    const journalAfterCommit = readJson(await readFile(join(localnetConfig.journalDirectory, 'state.json')));
    commitLoss?.verifyCommit(journalAfterCommit, committed);
    const revisionAfterCommit = journalAfterCommit.namespaces[publicInfo.namespace]?.revision;
    assert.equal(revisionAfterCommit, 2, 'recovered commit did not advance the namespace to r2');
    const finalizedState = client.finalizedState();
    requirePublic('finalized_state_bytes', finalizedState.length, EXPECTED_STATE_BYTES);
    requirePublic('finalized_state_sha256', digest(finalizedState), STATE_SHA256);
    assert.equal(committed.receipt.contractStateSha256, digest(finalizedState));
    assert.equal(committed.receipt.contractStateBytes, finalizedState.length);
    const privateBytes = localnet.privateValue(publicInfo.namespace, KEY);
    const privateValue = readJson(privateBytes);
    zero(privateBytes);
    assert.ok(privateValue.value === '14', 'private write mismatch');
    failure = 'node_retry_failed';
    let interruptedReceipt;
    const progress = heldProgress('Committed', identity.attemptId, () => readJson(client.advance()));
    try {
      const interrupted = await progress.interrupted(recoveryHost.transport.recover(identity.attemptId, progress.options));
      interruptedReceipt = interrupted.receipt;
      const {finalizedHeight, finalizedHash, ...inclusion} = interruptedReceipt;
      const {finalizedHeight: head, finalizedHash: hash, ...original} = committed.receipt;
      assert.ok(interrupted.status === 'step_done' && interrupted.attemptId === identity.attemptId &&
        interrupted.transactionId === identity.transactionId && interrupted.privateCommitted === true &&
        interrupted.privateAcknowledged === true && interrupted.privateRevision === 'r2' &&
        interrupted.durableAcknowledged === true && isDeepStrictEqual(inclusion, original) &&
        BigInt(finalizedHeight) >= BigInt(head) && (finalizedHeight === head) === (finalizedHash === hash));
      const journal = readJson(await readFile(join(localnetConfig.journalDirectory, 'state.json')));
      assert.ok(isDeepStrictEqual(journal, journalAfterCommit), 'interrupted retry changed the journal');
      commitLoss?.verifyCommit(journal, interrupted);
    } finally { progress.close(); }
    const ttl = Number(BigInt(readJson(localnet.context()).blockTime) + 1800n);
    const fixture = requiredAbsolute('NOCTIUM_REPLAY_FIXTURE');
    const {checkpoint, restoreDeployment} = deploymentCheckpoint(
      Target, localnetConfig, descriptorBytes, publicInfo, fixture, ttl);
    const crossedPolicy = {...checkpoint.client.policy, maxDust: '1'};
    assert.notEqual(crossedPolicy.maxDust, checkpoint.client.policy.maxDust);
    for (const fields of [
      {client: {...checkpoint.client, policy: crossedPolicy}},
      {transactionId: identity.transactionId},
      {contractAddress: attemptId()},
    ]) {
      assert.throws(() => restoreDeployment(fields), (error) => error.status === 4);
    }
    target = restoreDeployment({});
    assert.equal(readJson(target.metadata).contractAddress, publicInfo.contractAddress);
    const duplicate = {hostContext: hostContext(publicInfo.namespace, attemptId(), false), stages: []};
    assert.throws(() => target.startDeployment(Buffer.from('claim'), descriptorBytes, jsonBytes(duplicate)),
      (error) => error.status === 3);
    continueFromRecovery = true;
    let accepted = false;
    const repeated = await recoveryHost.transport.recover(identity.attemptId, {
      onProgress(event) {
        if (event.phase !== 'Accepted') return;
        assert.equal(accepted, false);
        const status = readJson(client.advance());
        assert.equal(status.privateAcknowledged, false);
        assert.throws(() => client.takeState(), (error) => error.status === 3);
        accepted = true;
      },
    });
    assert.equal(accepted, true);
    assert.deepEqual(repeated, receipt);
    const retriedCommit = readJson(client.advance());
    assert.equal(retriedCommit.phase, 'Committed');
    assert.equal(retriedCommit.privateCommitted, true);
    assert.equal(retriedCommit.privateAcknowledged, true);
    assert.equal(retriedCommit.durableAcknowledged, true);
    // Reobservation can advance the head. All inclusion and effect fields remain exact.
    const {finalizedHeight, finalizedHash, ...included} = interruptedReceipt;
    const {finalizedHeight: later, finalizedHash: laterHash, ...retried} = retriedCommit.receipt;
    assert.deepEqual(retried, included);
    assert.ok(BigInt(later) >= BigInt(finalizedHeight));
    assert.equal(later === finalizedHeight, laterHash === finalizedHash);
    const journalAfterRetry = readJson(await readFile(join(localnetConfig.journalDirectory, 'state.json')));
    const lostPrivateCommitAcknowledgementRecovered = commitLoss?.verifyCommit(journalAfterRetry, retriedCommit) ?? false;
    assert.ok(isDeepStrictEqual(journalAfterRetry, journalAfterCommit),
      'repeat recovery changed a terminal journal record');
    const revisionAfterRetry = journalAfterRetry.namespaces[publicInfo.namespace]?.revision;
    assert.equal(revisionAfterRetry, revisionAfterCommit, 'retry changed the private namespace revision');
    const retriedPrivateBytes = localnet.privateValue(publicInfo.namespace, KEY);
    const retriedPrivateValue = readJson(retriedPrivateBytes);
    zero(retriedPrivateBytes);
    assert.ok(retriedPrivateValue.value === '14', 'private retry mismatch');
    const srs = await readFile(join(fixture, 'web/srs'));
    assert.equal(digest(srs), SRS_SHA256);
    const {runContinuation} = await import(requiredAbsolute('NOCTIUM_FRESH_APP'));
    const {SdkError} = await import('@noctium/sdk');
    const journalPath = join(localnetConfig.journalDirectory, 'state.json');
    const interruptBeforeCas = process.env.NOCTIUM_ACK_MODE === 'lost';
    const result = {
      recoveredInFreshProcess: true,
      recoveredTargetReused: true,
      committedProgressInterrupted: true,
      stalePrivateRevisionRejected, staleJournalRevisionRejected,
      lostPrivateCommitAcknowledgementRecovered,
      phase: committed.phase,
      receipt: committed.receipt,
      followupPrivateCommitInterrupted: interruptBeforeCas,
      recoveredIdentity: receiptIdentity(receipt),
      finalizedStateBytes: finalizedState.length,
      finalizedStateSha256: digest(finalizedState),
      privateCommitted: committed.privateCommitted,
      privateRevisionAfterCommit: `r${revisionAfterCommit}`,
      retryCommit: {
        phase: retriedCommit.phase,
        privateCommitted: retriedCommit.privateCommitted,
        privateRevision: `r${revisionAfterRetry}`,
      },
      chainHeightAtRecovery: chain.height,
    };
    async function checkpointFollowup(receipt) {
      await writePrivate(join(scratch, 'followup', 'restart.json'), jsonBytes({
        writer: process.pid, ttl, receipt, journalDigest: journalFingerprint(readJournal(journalPath)),
      }));
    }
    const followupReceipt = await runRecoveredContinuation({
      Witness, SdkError, target, client, localnet, publicInfo, ttl, srs, descriptorBytes, plan, scratch,
      journalPath, journalAfterRetry,
      firstReceipt: committed.receipt, runContinuation, interruptBeforeCas,
      crashAfterAcceptance: crashAfterAcceptedFollowup() ? async receipt => {
        await checkpointFollowup(receipt);
        holdAcceptedWriter({...result, followupReceipt: receipt});
      } : undefined,
    });
    client.close();
    client = undefined;
    target.close();
    target = undefined;
    // The first recovery process must exit before the next host opens this journal.
    await checkpointFollowup(followupReceipt);
    return {...result, followupReceipt};
  } finally {
    try { await recoveryHost?.close(); } catch {}
    try { client?.close(); } catch {}
    try { target?.close(); } catch {}
    try { localnet?.close(); } catch {}
    try { delayed?.close(); } catch {}
  }
}

async function runQualification() {
  const repository = requiredAbsolute('NOCTIUM_REPLAY_WORK');
  const fixture = requiredAbsolute('NOCTIUM_REPLAY_FIXTURE');
  const parameters = requiredAbsolute('NOCTIUM_REPLAY_PARAMETERS');
  const endpoint = requiredLoopbackEndpoint();
  const bundlePath = join(fixture, 'bundle');
  const manifestBytes = await readFile(join(bundlePath, 'manifest.json'));
  assert.equal(digest(manifestBytes), BUNDLE_SHA256, 'fixture manifest pin changed');
  const srs = await readFile(join(fixture, 'web/srs'));
  assert.equal(digest(srs), SRS_SHA256, 'fixture SRS pin changed');
  const dustSrs = await readFile(join(parameters, 'bls_midnight_2p12'));
  assert.equal(digest(dustSrs), DUST_SRS_SHA256, 'local development funding parameter pin changed');
  const clientDescriptor = readJson(await readFile(join(fixture, 'web/client.json')));
  assert.equal(clientDescriptor.policy.profile, PROFILE);
  assert.equal(clientDescriptor.policy.genesis, GENESIS);
  const { Target, Witness, Client, Localnet, addonPath, runtimePath } = await openRuntime();
  const experiments = join(repository, 'build/experiments');
  await mkdir(experiments, { recursive: true });
  const scratch = await mkdtemp(join(experiments, 'node-sdk-replay.'));
  const seed = Buffer.alloc(32);
  seed[31] = 1;
  const nonce = attemptId();
  const namespace = `node-sdk-${nonce.slice(0, 24)}`;
  const policy = {
    networkId: NETWORK_ID,
    genesis: GENESIS,
    specVersion: 3_000_000,
    transactionVersion: 4,
    profile: PROFILE,
    maxDust: MAX_DUST,
  };
  const localnetConfig = {
    abiVersion: 1,
    policy,
    capabilities: clientDescriptor.capabilities,
    endpoint,
    timeoutMillis: 30_000,
    maxResponseBytes: 64 * 1024 * 1024,
    maxReplayBlocks: '100000',
    journalDirectory: join(scratch, 'client-journal'),
    parameterCache: parameters,
    parameterSource: 'https://srs.midnight.network/',
    dustSrsSha256: DUST_SRS_SHA256,
    publicDevelopmentGenesis: true,
  };
  const targetJournalDirectory = join(scratch, 'target-journal');
  await mkdir(localnetConfig.journalDirectory, { recursive: true, mode: 0o700 });
  await mkdir(targetJournalDirectory, { recursive: true, mode: 0o700 });
  const clientDescriptorBytes = jsonBytes(clientDescriptor);
  await writeFile(join(scratch, 'client-descriptor.json'), clientDescriptorBytes, { mode: 0o600 });
  await writeFile(join(scratch, 'localnet-config.json'), jsonBytes(localnetConfig), { mode: 0o600 });
  let localnet;
  let target;
  let deployment;
  let callClient;
  let initialState;
  let transactionHost;
  try {
    localnet = Localnet.open(jsonBytes(localnetConfig), seed);
    const startContext = readJson(localnet.context());
    assert.equal(startContext.profile, PROFILE);
    assert.equal(startContext.genesis, GENESIS);
    const ttl = Number(BigInt(startContext.blockTime) + 1800n);
    const stateConfiguration = Buffer.from('{"state":{}}');
    const targetDescriptor = {
      abiVersion: 1,
      profile: PROFILE,
      ttl,
      journalDirectory: targetJournalDirectory,
      operations: [{ bundleDirectory: bundlePath, trustedManifestSha256: BUNDLE_SHA256 }],
    };

    const tamperedBundle = join(scratch, 'tampered-bundle');
    await cp(bundlePath, tamperedBundle, { recursive: true, errorOnExist: true });
    const circuitPath = join(tamperedBundle, 'circuit/entrypoint.zkir');
    const alteredCircuit = await readFile(circuitPath);
    alteredCircuit[0] ^= 1;
    await writeFile(circuitPath, alteredCircuit);
    const alteredTargetDescriptor = {
      ...targetDescriptor,
      journalDirectory: join(scratch, 'tampered-target-journal'),
      operations: [{ bundleDirectory: tamperedBundle, trustedManifestSha256: BUNDLE_SHA256 }],
    };
    let artifactRejection;
    const alteredEntropy = randomBytes(32);
    try {
      const forged = Target.begin(jsonBytes(alteredTargetDescriptor), stateConfiguration, alteredEntropy);
      forged.close();
      throw new Error('tampered circuit unexpectedly passed the authenticated bundle check');
    } catch (error) {
      if (error.message === 'tampered circuit unexpectedly passed the authenticated bundle check') throw error;
      assert.equal(error.status, 1);
      artifactRejection = { status: 1, message: 'artifact_mismatch' };
    } finally {
      zero(alteredEntropy);
    }

    const targetEntropy = randomBytes(32);
    try {
      target = Target.begin(jsonBytes(targetDescriptor), stateConfiguration, targetEntropy);
    } finally {
      zero(targetEntropy);
    }
    const targetMetadata = readJson(target.metadata);
    assert.equal(targetMetadata.profile, PROFILE);
    assert.ok(targetMetadata.contractAddress);
    failure = 'node_deployment_failed';
    const dropAck = process.env.NOCTIUM_ACK_MODE === 'lost';
    const preSubmit = dropAck ? {} : await checkPreSubmit({Target, Localnet, targetDescriptor,
      stateConfiguration, clientDescriptorBytes, localnetConfig, seed, srs, scratch});
    const deployId = attemptId();
    const deploySetup = {
      hostContext: hostContext(namespace, deployId, false),
      stages: [],
    };
    const {runFresh, openTransactionHost} = await import(requiredAbsolute('NOCTIUM_FRESH_APP'));
    const {protocolVersions, SdkError} = await import('@noctium/sdk');
    const metadata = workerMetadata(protocolVersions, targetMetadata);
    const callAttempt = attemptId();
    const refusedAttempt = attemptId();
    const cancelledAttempt = attemptId();
    assert.equal(new Set([deployId, cancelledAttempt, refusedAttempt, callAttempt]).size, 4);
    let declinedBroadcasts;
    const providerCalls = [];
    const statePath = join(localnetConfig.journalDirectory, 'state.json');
    const targetStatePath = join(targetJournalDirectory, 'state.json');
    let deployed, callBaseRevision, loss, acknowledgedHead;
    let stagedWitnessCancelled = false, stagedWitnessRefused = false, signingRefused = false, callQualified = false;
    transactionHost = openTransactionHost({
      metadata,
      async openDeployment(args) {
        assert.deepEqual(args, {});
        target.checkKeys(keyCheck, srs);
        deployment = target.startDeployment(Buffer.from('claim'), clientDescriptorBytes, jsonBytes(deploySetup));
        const transaction = developmentAttempt(deployment, localnet, deployId, targetMetadata.contractAddress,
          'Deploy', scratch);
        return qualifiedSubmission(deployment, deployId, transaction, (committed, receipt) => {
          if (!receipt) return;
          assert.equal(committed.phase, 'Committed');
          assert.equal(committed.transactionId, receipt.transactionId);
          assert.equal(committed.receipt.event, 'Deploy');
          assert.equal(committed.receipt.contractAddress, targetMetadata.contractAddress);
          initialState = deployment.takeState();
          assert.equal(privateValue(localnet, namespace, KEY), null);
          const deployedNamespace = readJournal(statePath).namespaces[namespace];
          assert.ok(deployedNamespace, 'deployment did not create its private namespace');
          assert.equal(deployedNamespace.revision, 1, 'unexpected deployment private revision');
          callBaseRevision = 'r' + deployedNamespace.revision;
          deployed = {committed};
        });
      },
      async openCall(input, {signal} = {}) {
        const cancelling = !stagedWitnessCancelled;
        const refusing = !cancelling && !stagedWitnessRefused;
        failure = refusing ? 'node_provider_refusal_failed' : 'node_witness_failed';
        assert.equal(callClient, undefined);
        try {
          if (signal?.aborted) throw new SdkError('cancelled');
          const callDescriptor = {
            abiVersion: 1,
            operation: 'claim',
            k: 9,
            ttl,
            proofParametersSha256: SRS_SHA256,
          };
          assert.deepEqual(input.public, {expected: '14'});
          const inputs = {...input.public, ...input.private};
          assert.ok(initialState, 'missing deployed state for witness');
          const id = cancelling ? cancelledAttempt : refusing ? refusedAttempt : callAttempt;
          const context = hostContext(namespace, id, true, callBaseRevision);
          const checkCancellation = cancelling
            ? stagedCancellationProbe({signal, localnet, namespace, statePath, targetStatePath, scratch})
            : undefined;
          const journalBefore = refusing ? journalHash(statePath) : undefined;
          const targetBefore = refusing ? journalHash(targetStatePath, true) : undefined;
          const witnessEntropy = randomBytes(32);
          let witness;
          try {
            witness = Witness.begin(
              target,
              initialState,
              jsonBytes(callDescriptor),
              jsonBytes(inputs),
              jsonBytes(context),
              chainParameters(localnet),
              srs,
              witnessEntropy,
            );
            initialState = null;
          } finally {
            zero(witnessEntropy);
          }
          const prepared = await prepareClaimClient(witness, context, input, {
            signal,
            SdkError,
            restoreState: state => { initialState = state; },
            onCancelled: checkCancellation ? (state, calls, replies) => {
              checkCancellation(state, calls, replies);
              stagedWitnessCancelled = true;
            } : undefined,
            onRefusal: refusing ? () => {
              initialState = witness.cancel();
              assert.equal(privateValue(localnet, namespace, KEY), null);
              assert.ok(journalHash(statePath) === journalBefore &&
                journalHash(targetStatePath, true) === targetBefore, 'witness refusal changed the durable journal');
              stagedWitnessRefused = true;
            } : undefined,
            start() {
              assert.ok(!cancelling && !refusing, 'witness probe reached client startup');
              const provingEntropy = randomBytes(32);
              try { return witness.startClient(clientDescriptorBytes, provingEntropy); }
              finally { zero(provingEntropy); }
            },
          });
          callClient = prepared.client;
          failure = 'node_signing_failed';
          declinedBroadcasts = await checkSigningRefusal(callClient, localnet, callAttempt, targetMetadata.contractAddress, scratch,
            statePath, signal);
          signingRefused = true;
          providerCalls.push(...prepared.calls);
          assert.equal(privateValue(localnet, namespace, KEY), null);
          failure = 'node_submission_failed';
          if (dropAck) loss = lostAcknowledgements(callClient, addonPath, localnetConfig.journalDirectory,
            namespace, callAttempt, scratch);
          const normal = {
            advance: () => callClient.advance(),
            command: name => callClient.command(name),
            recoveryContext: () => callClient.recoveryContext(),
            reportServiceFailure: pending => callClient.reportServiceFailure(pending),
            resolve(pending, host, options) {
              if (readJson(pending).operation === 'chain.submit.v1') {
                const copy = join(scratch, 'delayed-journal');
                mkdirSync(copy, {mode: 0o700});
                copyFileSync(statePath, join(copy, 'state.json'), constants.COPYFILE_EXCL);
              }
              return callClient.resolve(pending, host, options);
            },
          };
          const call = developmentAttempt(loss?.client ?? normal, localnet, callAttempt, targetMetadata.contractAddress,
            'Call', scratch);
          const attempt = qualifiedSubmission(callClient, callAttempt, call, async (status, receipt) => {
            if (!receipt && (!dropAck || status.phase !== 'Uncertain')) return false;
            failure = 'node_finality_failed';
            if (dropAck) {
              assert.equal(status.phase, 'Uncertain');
              assert.equal(privateValue(localnet, namespace, KEY), null);
              assert.equal(loss.verify(), true);
            } else {
              assert.equal(status.phase, 'Committed');
              assert.equal(status.transactionId, receipt.transactionId);
              acknowledgedHead = status.receipt.finalizedHeight;
              for (let i = 0; i < 60; i++) {
                if (BigInt(readJson(localnet.context()).height) > BigInt(acknowledgedHead)) break;
                await delay(500);
              }
            }
            await writeFile(join(scratch, 'public-info.json'), jsonBytes({
              namespace,
              contractAddress: targetMetadata.contractAddress,
              startHeight: startContext.height,
              deploymentAttemptId: deployId,
              deploymentReceipt: deployed.committed.receipt,
              metadata,
              artifactRejection,
            }), {mode: 0o600});
            return true;
          });
          return {
            ...attempt,
            result: null,
            async close() {
              callQualified = await attempt.close();
              callClient = null;
            },
          };
        } catch (error) {
          callClient?.close();
          callClient = undefined;
          throw error;
        }
      },
      close() {
        try { initialState?.close(); }
        finally {
          try { target.close(); } finally { localnet.close(); }
        }
      },
    });
    const scenario = await runFresh(async () => transactionHost, callAttempt, dropAck,
      {attemptId: refusedAttempt, cancelledAttemptId: cancelledAttempt});
    assert.equal(stagedWitnessCancelled, true);
    assert.equal(stagedWitnessRefused, true);
    assert.equal(signingRefused, true);
    assert.equal(callQualified, true);
    const lostInitialPersistAcknowledgementRecovered = dropAck && callQualified;
    assert.deepEqual(scenario.calls, providerCalls);
    await transactionHost.close();
    transactionHost = null;
    target = null;
    localnet = null;
    failure = 'node_recovery_failed';
    const recovered = await spawnRecovery(scratch);
    assert.equal(recovered.recoveredInFreshProcess, true);
    assert.equal(recovered.recoveredTargetReused, true);
    assert.equal(recovered.committedProgressInterrupted, true);
    assert.equal(recovered.stalePrivateRevisionRejected, true);
    assert.equal(recovered.staleJournalRevisionRejected, true);
    assert.equal(recovered.lostPrivateCommitAcknowledgementRecovered, dropAck);
    if (!dropAck) {
      assert.ok(BigInt(recovered.receipt.finalizedHeight) > BigInt(acknowledgedHead),
        'recovery must observe a later finalized head');
      assert.ok(receiptIdentity(scenario.receipt) === recovered.recoveredIdentity,
        'recovery changed acknowledged finality');
    }
    assert.equal(recovered.phase, 'Committed');
    assert.equal(recovered.finalizedStateSha256, STATE_SHA256);
    assert.equal(recovered.privateRevisionAfterCommit, 'r2');
    assert.equal(recovered.retryCommit.phase, 'Committed');
    assert.equal(recovered.retryCommit.privateCommitted, true);
    assert.equal(recovered.retryCommit.privateRevision, 'r2');
    for (const refusal of refusals) assert.equal(recovered[refusal], true);
    assert.equal(recovered.followupCommitted, true);
    assert.equal(recovered.followupPrivateCommitInterrupted, dropAck);
    return {
      profile: PROFILE,
      genesis: GENESIS,
      ...preSubmit,
      fixture: {
        manifestSha256: BUNDLE_SHA256,
        srsSha256: SRS_SHA256,
        dustSrsSha256: DUST_SRS_SHA256,
        addonSha256: digest(await readFile(addonPath)),
        runtimeSha256: digest(await readFile(runtimePath)),
      },
      startHeight: startContext.height,
      contractAddress: targetMetadata.contractAddress,
      providerCalls,
      stagedWitnessCancelled,
      stagedWitnessRefused,
      signingRefused, declinedBroadcasts,
      ...Object.fromEntries(refusals.map(refusal => [refusal, recovered[refusal]])),
      alteredArtifactRejected: artifactRejection,
      lostSubmissionAcknowledgementRecovered: dropAck && recovered.recoveredInFreshProcess,
      lostInitialPersistAcknowledgementRecovered,
      lostPrivateCommitAcknowledgementRecovered: recovered.lostPrivateCommitAcknowledgementRecovered,
      committedProgressInterrupted: recovered.committedProgressInterrupted,
      recoveredInFreshProcess: recovered.recoveredInFreshProcess,
      recoveredTargetReused: recovered.recoveredTargetReused,
      stalePrivateRevisionRejected: dropAck && recovered.stalePrivateRevisionRejected,
      staleJournalRevisionRejected: dropAck && recovered.staleJournalRevisionRejected,
      ...(!dropAck && {normalStalePrivateRevisionRejected: recovered.stalePrivateRevisionRejected,
        normalStaleJournalRevisionRejected: recovered.staleJournalRevisionRejected}),
      deploymentReceipt: deployed.committed.receipt,
      acknowledgedHead: acknowledgedHead ?? null,
      callReceipt: recovered.receipt,
      followupReceipt: recovered.followupReceipt,
      followupCommitted: recovered.followupCommitted,
      followupPrivateCommitInterrupted: recovered.followupPrivateCommitInterrupted,
      ...(recovered.followupRecoveryProcessKilled && {followupRecoveryProcessKilled: true}),
      finality: {
        deployment: finalityReceipt(deployed.committed.receipt),
        call: finalityReceipt(recovered.receipt),
      },
      finalizedStateBytes: recovered.finalizedStateBytes,
      finalizedStateSha256: recovered.finalizedStateSha256,
      privateCommitted: recovered.privateCommitted,
      privateRevisionAfterCommit: recovered.privateRevisionAfterCommit,
      retryCommit: recovered.retryCommit,
      receiptAlterationRejected: false,
      receiptAlterationBoundary: 'Node C ABI has no constructor for arbitrary checked receipt replies.',
    };
  } finally {
    zero(seed);
    try { callClient?.close(); } catch {}
    try { deployment?.close(); } catch {}
    try { await transactionHost?.close(); } catch {}
    try { initialState?.close(); } catch {}
    try { target?.close(); } catch {}
    try { localnet?.close(); } catch {}
    await rm(scratch, { recursive: true, force: true });
  }
}

async function runWorker() {
  if (workerData.mode === 'followup') return runFollowupRecovery(workerData.scratch);
  if (workerData.mode === 'recover') return runRecovery(workerData.scratch);
  return runQualification();
}

if (isMainThread) {
  const mode = process.argv[2] === '--recover-followup' ? 'followup' :
    process.argv[2] === '--recover' ? 'recover' : 'run';
  const scratch = process.argv[3];
  const worker = new Worker(new URL(import.meta.url), {
    workerData: { mode, scratch }, stdout: true, stderr: true,
  });
  worker.stdout.resume();
  worker.stderr.resume();
  worker.once('message', (message) => {
    if (message.ok) {
      process.stdout.write(`${JSON.stringify(message.result)}\n`, () => {
        if (message.kill) process.kill(process.pid, 'SIGKILL');
      });
    } else {
      const stage = failures.has(message.error) ? message.error : 'node_worker_failed';
      process.stderr.write(`${stage}\n${message.cause}\n`);
      process.exitCode = 1;
    }
  });
  worker.once('error', (error) => {
    process.stderr.write(`node_worker_failed\n${describeCause(error)}\n`);
    process.exitCode = 1;
  });
} else {
  try {
    parentPort.postMessage({ ok: true, result: await runWorker() });
  } catch (error) {
    parentPort.postMessage({ ok: false, error: failure, cause: recoveryCause ?? describeCause(error) });
  }
}
