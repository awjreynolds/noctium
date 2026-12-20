import assert from 'node:assert/strict';
import { createHash, randomBytes } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { isAbsolute, join } from 'node:path';
import { Worker, isMainThread, parentPort } from 'node:worker_threads';
import { protocolVersions } from '@noctium/sdk';
import { openNoctium } from './node_modules/@noctium/sdk/node/index.mjs';
import { driveNativeWitness, nativeAttempt } from './node_modules/@noctium/sdk/node/transaction.mjs';
import { counterConfig, counterHostContext, counterKey, counterPlanSha256, counterSchema } from './counter-config.mjs';

const GENESIS = '823383ec0302be8417cfcbcc62f21df08f4047bca37aaea89e3f54b550ebae1d';
const DUST_SRS = 'd3324910969c4cc54143b8045b649e5c3a4bd5fb7b8f85fe1b770f640ce1c803';
const CAS = 'private_state.compare_exchange.v1';
const SUBMIT = 'chain.submit.v1';
const json = value => Buffer.from(JSON.stringify(value));
const parse = bytes => JSON.parse(bytes.toString('utf8'));
const digest = bytes => createHash('sha256').update(bytes).digest('hex');
const attemptId = () => randomBytes(32).toString('hex');
const savedValue = value => ({type: counterSchema, value: String(value)});
let stage = 'setup';

function requiredPath(name) {
  const value = process.env[name];
  assert.ok(value && isAbsolute(value));
  return value;
}

function loopbackEndpoint() {
  const url = new URL(process.env.NOCTIUM_REPLAY_ENDPOINT);
  assert.ok(url.protocol === 'http:' && url.hostname === '127.0.0.1' &&
    Number(url.port) >= 1024 && Number(url.port) <= 65535 &&
    url.pathname === '/' && !url.username && !url.password && !url.search && !url.hash);
  return url.href;
}

function withEntropy(use) {
  const bytes = randomBytes(32);
  try { return use(bytes); } finally { bytes.fill(0); }
}

function readPrivate(bytes) {
  try { return parse(bytes); } finally { bytes.fill(0); }
}

function checkInclusion(receipt, native) {
  assert.equal(receipt.transactionId, native.transactionId);
  assert.equal(receipt.contractAddress, native.contractAddress);
  assert.equal(receipt.finalizedHeight, BigInt(native.height));
  assert.equal(receipt.finalizedHash, native.blockHash);
  assert.equal(receipt.contractStateSha256, native.contractStateSha256);
}

function finalized(client, event, contractAddress, expected, plan) {
  const status = parse(client.advance());
  assert.ok(status.phase === 'Committed' && status.durableAcknowledged && status.privateAcknowledged &&
    status.privateCommitted && status.receipt);
  const {receipt} = status;
  assert.equal(receipt.event, event);
  assert.equal(receipt.contractAddress, contractAddress);
  assert.equal(receipt.transactionId, status.transactionId);
  const state = client.finalizedState();
  assert.equal(digest(state), receipt.contractStateSha256);
  assert.equal(state.length, receipt.contractStateBytes);
  const cell = parse(client.receiptCell(json({
    abiVersion: protocolVersions.abiVersion, name: 'count', keys: [],
    planSha256: counterPlanSha256, stateSha256: receipt.contractStateSha256,
  }), plan));
  assert.deepEqual(cell, {abiVersion: protocolVersions.abiVersion, kind: 'cell', value: String(expected)});
  const {transactionId, height, blockHash, finalizedHeight, finalizedHash, extrinsicHash,
    extrinsicIndex, contractStateSha256, contractStateBytes} = receipt;
  return {event, transactionId, contractAddress, height, blockHash, finalizedHeight, finalizedHash,
    extrinsicHash, extrinsicIndex, contractStateSha256, contractStateBytes};
}

async function replay(scratch) {
  const endpoint = loopbackEndpoint();
  const bundleDirectory = requiredPath('NOCTIUM_COUNTER_BUNDLE');
  const parameters = requiredPath('NOCTIUM_REPLAY_PARAMETERS');
  const config = counterConfig(process.env.NOCTIUM_COUNTER_MANIFEST_SHA256);
  const {counterBinding, counterReadName, deployCounter, submitCounter, recoverCounter} =
    await import(requiredPath('NOCTIUM_COUNTER_APP'));
  const {profile, contract: contractName, entrypoint} = counterBinding;
  const plan = await readFile(join(bundleDirectory, 'plan/entrypoint.impact.json'));
  assert.equal(digest(plan), counterPlanSha256);
  assert.equal(digest(await readFile(join(bundleDirectory, 'manifest.json'))), config.trustedManifestSha256);
  const srs = await readFile(join(parameters, 'bls_midnight_2p' + config.k));
  assert.equal(digest(srs), config.proofParametersSha256);
  assert.equal(digest(await readFile(join(parameters, 'bls_midnight_2p13'))), DUST_SRS);
  const descriptor = parse(await readFile(requiredPath('NOCTIUM_COUNTER_CLIENT')));
  assert.equal(descriptor.policy.profile, profile);
  assert.equal(descriptor.policy.genesis, GENESIS);
  const descriptorBytes = json(descriptor);
  const {Target, Witness, Localnet} = openNoctium({
    addonPath: requiredPath('NOCTIUM_REPLAY_ADDON'), runtimePath: requiredPath('NOCTIUM_REPLAY_RUNTIME'),
  });
  const journalDirectory = join(scratch, 'journal');
  await mkdir(journalDirectory, {mode: 0o700});
  const journal = () => readPrivate(readFileSync(join(journalDirectory, 'state.json')));
  const localnetConfig = json({
    abiVersion: 1, policy: descriptor.policy, capabilities: descriptor.capabilities, endpoint,
    timeoutMillis: 30_000, maxResponseBytes: 64 * 1024 * 1024, maxReplayBlocks: '100000',
    journalDirectory, parameterCache: parameters, parameterSource: 'https://srs.midnight.network/',
    dustSrsSha256: DUST_SRS, publicDevelopmentGenesis: true,
  });
  const seed = Buffer.alloc(32);
  seed[31] = 1;
  let localnet, target, state;
  const closeTarget = () => { target?.close(); target = undefined; };
  const closeNetwork = () => { localnet?.close(); localnet = undefined; };
  const deployId = attemptId();
  const namespace = 'node-counter-' + deployId.slice(0, 24);
  const readSaved = () => readPrivate(localnet.privateValue(namespace, counterKey));
  const stateConfiguration = json({state: config.state});
  try {
    localnet = Localnet.open(localnetConfig, seed);
    const chain = parse(localnet.context());
    assert.equal(chain.profile, profile);
    assert.equal(chain.genesis, GENESIS);
    const ttl = Number(BigInt(chain.blockTime) + 1800n);
    const targetDescriptor = {
      abiVersion: 1, profile, ttl, journalDirectory,
      operations: [{bundleDirectory, trustedManifestSha256: config.trustedManifestSha256}],
    };
    const callDescriptor = json({
      abiVersion: 1, operation: entrypoint, k: config.k, ttl,
      proofParametersSha256: config.proofParametersSha256,
    });
    target = withEntropy(entropy => Target.begin(json(targetDescriptor), stateConfiguration, entropy));
    const {contractAddress} = parse(target.metadata);
    function metadata() {
      const info = parse(target.metadata);
      assert.equal(info.status, 'contract_target_ready');
      assert.equal(info.contractAddress, contractAddress);
      assert.equal(info.contractName, contractName);
      assert.equal(info.profile, profile);
      assert.deepEqual(info.operations, [entrypoint]);
      return {...protocolVersions, abiVersion: info.abiVersion, binding: counterBinding, contractAddress};
    }
    const approves = request => ['funding.native.v1', 'approval.sign.v1'].includes(request.operation);
    const context = (id, baseRevision) => counterHostContext({attemptId: id, namespace, baseRevision});
    let deployment;
    stage = 'deployment';
    const deployed = await deployCounter({
      metadata: metadata(),
      async openDeployment(args) {
        assert.deepEqual(args, {});
        const hostContext = {...context(deployId, 'r0'), providers: [], operations: []};
        const client = target.startDeployment(Buffer.from(entrypoint), descriptorBytes,
          json({hostContext, stages: []}));
        return {
          attemptId: deployId,
          transaction: nativeAttempt({
            client, localnet, profile, attemptId: deployId, contractAddress, event: 'Deploy',
            approve: approves, checkpoint: () => {},
          }),
          close() {
            try {
              deployment = finalized(client, 'Deploy', contractAddress, 0, plan);
              state = client.takeState();
            } finally { client.close(); }
          },
        };
      },
      openCall() { assert.fail('deployment opened a call'); },
      close() {},
    });
    checkInclusion(deployed, deployment);
    const deploymentCheckpoint = json({
      target: targetDescriptor, client: descriptor, transactionId: deployed.transactionId, contractAddress,
    });
    assert.equal(readSaved(), null);
    assert.equal(journal().namespaces[namespace].revision, 1);

    const calls = [];
    let totalBroadcasts = 0;
    let previousReceipt = deployed;
    let previous = 0n;
    for (const ordinal of [1, 2]) {
      const id = attemptId();
      const expected = BigInt(ordinal);
      const baseRevision = 'r' + ordinal;
      const privateRevision = 'r' + (ordinal + 1);
      const priorValue = previous === 0n ? null : savedValue(previous);
      const before = journal();
      const checkpoint = join(scratch, id + '.bin');
      let transactionId;
      let broadcasts = 0;
      function unchangedPrivate() {
        const current = journal();
        assert.deepEqual(current.namespaces, before.namespaces);
        assert.deepEqual(current.receipts, before.receipts);
        assert.deepEqual(readSaved(), priorValue);
        return current;
      }
      stage = 'submission_' + ordinal;
      await submitCounter({
        metadata: metadata(),
        async openCall(input, {signal} = {}) {
          assert.deepEqual(input.public, {expected: String(expected)});
          assert.deepEqual(input.private, {});
          const hostContext = context(id, baseRevision);
          const witness = withEntropy(entropy => Witness.begin(
            target, state, callDescriptor, json(input.public), json(hostContext), srs, entropy));
          state = undefined;
          let client;
          try {
            await driveNativeWitness(witness, hostContext, {
              respond(name, args, request) {
                return input.respond(name, name === counterReadName ? {} : args, request);
              },
            }, signal);
            client = withEntropy(entropy => witness.startClient(descriptorBytes, entropy));
          } finally { witness.close(); }
          const guarded = {
            command: name => client.command(name),
            recoveryContext: () => client.recoveryContext(),
            reportServiceFailure: pending => client.reportServiceFailure(pending),
            resolve(pending, host, options) {
              assert.ok(![SUBMIT, CAS].includes(parse(pending).operation));
              return client.resolve(pending, host, options);
            },
            resolveWithDroppedSubmitAcknowledgement(pending, host) {
              assert.equal(parse(pending).operation, SUBMIT);
              assert.equal(++broadcasts, 1);
              assert.equal(unchangedPrivate().attempts[id].phase, 'Submitted');
              return client.resolveWithDroppedSubmitAcknowledgement(pending, host);
            },
          };
          return {
            attemptId: id, result: null,
            transaction: nativeAttempt({
              client: guarded, localnet, profile, attemptId: id, contractAddress, event: 'Call',
              approve: approves, dropSubmitAcknowledgement: true,
              async checkpoint({context: bytes, transactionId: submitted}) {
                assert.equal(transactionId, undefined);
                await writeFile(checkpoint, bytes, {flag: 'wx', mode: 0o600});
                transactionId = submitted;
              },
            }),
            close() { client.close(); },
          };
        },
        close() {},
      }, id, previous, () => {
        const saved = readSaved();
        assert.deepEqual(saved, priorValue);
        return saved === null ? 0n : BigInt(saved.value);
      });
      const uncertain = unchangedPrivate().attempts[id];
      assert.equal(broadcasts, 1);
      assert.equal(uncertain.phase, 'Uncertain');
      const record = readPrivate(Buffer.from(uncertain.bytes));
      assert.equal(record.identity.attemptId, id);
      assert.equal(record.identity.transactionId, transactionId);
      assert.equal(record.identity.baseRevision, baseRevision);
      closeTarget();
      closeNetwork();

      async function recover(retry) {
        localnet = Localnet.open(localnetConfig, seed);
        target = withEntropy(entropy =>
          Target.restore(deploymentCheckpoint, stateConfiguration, entropy, Buffer.from(deployId)));
        const identity = {attemptId: id, transactionId, contractAddress, planSha256: counterPlanSha256};
        let receipt, accepted;
        let casRequests = 0;
        const result = await recoverCounter({
          metadata: metadata(), attemptId: id,
          async openRecovery(requested) {
            assert.equal(requested, id);
            const bytes = await readFile(checkpoint);
            let client;
            try {
              client = target.recoverCall(Buffer.from(id), Buffer.from(transactionId), descriptorBytes, bytes);
            } finally { bytes.fill(0); }
            const guarded = {
              advance: () => client.advance(),
              command(name) {
                assert.ok(name === 'observe' || name === 'commit');
                return client.command(name);
              },
              resolve(pending, host, options) {
                const {operation} = parse(pending);
                assert.notEqual(operation, SUBMIT);
                if (operation === CAS) {
                  assert.equal(retry, false);
                  assert.equal(++casRequests, 1);
                  assert.ok(accepted);
                  assert.equal(unchangedPrivate().attempts[id].phase, 'AwaitingCas');
                }
                return client.resolve(pending, host, options);
              },
            };
            const transaction = nativeAttempt({
              client: guarded, localnet, profile, attemptId: id, contractAddress, event: 'Call',
              approve: () => assert.fail('recovery requested approval'),
              checkpoint: () => assert.fail('recovery replaced the checkpoint'),
            });
            return {
              identity,
              transaction: {
                async recover(hash, options) {
                  return transaction.recover(hash, {...options, async onProgress(progress) {
                    if (progress.phase === 'Accepted') {
                      const status = parse(client.advance());
                      assert.equal(status.phase, retry ? 'Committed' : 'AwaitingCas');
                      assert.equal(status.durableAcknowledged, true);
                      accepted = status.receipt;
                      assert.equal(accepted.transactionId, transactionId);
                      assert.ok(BigInt(accepted.finalizedHeight) >= BigInt(accepted.height));
                    }
                    await options?.onProgress?.(progress);
                  }});
                },
              },
              readCell: request => parse(client.receiptCell(json(request), plan)),
              readMap: request => parse(client.receiptMapLookup(json(request), plan)),
              close() {
                try {
                  receipt = finalized(client, 'Call', contractAddress, expected, plan);
                  assert.equal(parse(client.advance()).privateRevision, privateRevision);
                  if (!retry) state = client.takeState();
                } finally { client.close(); }
              },
            };
          },
          close() {},
        }, previousReceipt, expected, Object.hasOwn(config.state, 'spent'));
        assert.equal(result.receipt.transactionId, transactionId);
        checkInclusion(result.receipt, receipt);
        assert.equal(result.count, expected);
        assert.ok(accepted);
        assert.equal(casRequests, retry ? 0 : 1);
        return {result, receipt};
      }
      stage = 'recovery_' + ordinal;
      const settled = await recover(false);
      const committed = journal();
      assert.equal(committed.attempts[id].phase, 'Committed');
      const cas = committed.receipts[id];
      assert.ok(cas?.committed && cas.revision === privateRevision &&
        cas.identity.baseRevision === baseRevision && cas.identity.attemptId === id &&
        cas.identity.transactionId === transactionId);
      assert.deepEqual(committed.receipts, {...before.receipts, [id]: cas});
      assert.deepEqual(committed.namespaces, {...before.namespaces,
        [namespace]: {revision: ordinal + 1, values: {[counterKey]: savedValue(expected)}},
      });
      assert.deepEqual(readSaved(), savedValue(expected));
      closeTarget();
      closeNetwork();

      stage = 'retry_' + ordinal;
      const repeated = await recover(true);
      assert.deepEqual(repeated.result, settled.result);
      const {finalizedHeight, finalizedHash, ...included} = settled.receipt;
      const {finalizedHeight: later, finalizedHash: laterHash, ...retried} = repeated.receipt;
      assert.deepEqual(retried, included);
      assert.ok(BigInt(later) >= BigInt(finalizedHeight));
      assert.equal(later === finalizedHeight, laterHash === finalizedHash);
      assert.deepEqual(journal(), committed);
      calls.push(settled.receipt);
      totalBroadcasts += broadcasts;
      previous = settled.result.count;
      previousReceipt = settled.result.receipt;
    }
    return {deployment, calls, recoveries: calls.length, broadcasts: totalBroadcasts};
  } finally {
    seed.fill(0);
    try { state?.close(); } finally {
      try { closeTarget(); } finally { closeNetwork(); }
    }
  }
}

if (isMainThread) {
  const worker = new Worker(new URL(import.meta.url), {stdout: true, stderr: true});
  worker.stdout.resume();
  worker.stderr.resume();
  worker.once('message', ({report, error}) => {
    if (report) process.stdout.write(JSON.stringify(report) + '\n');
    else {
      process.stderr.write(error + '\n');
      process.exitCode = 1;
    }
  });
  worker.once('error', () => {
    process.stderr.write('node_counter_worker_failed\n');
    process.exitCode = 1;
  });
} else {
  let scratch;
  try {
    scratch = await mkdtemp(join(requiredPath('NOCTIUM_REPLAY_WORK'), 'node-counter.'));
    const report = await replay(scratch);
    await rm(scratch, {recursive: true, force: true});
    scratch = undefined;
    parentPort.postMessage({report});
  } catch {
    if (scratch) await rm(scratch, {recursive: true, force: true});
    parentPort.postMessage({error: 'node_counter_' + stage + '_failed'});
  }
}
