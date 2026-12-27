import assert from 'node:assert/strict';
import { createHash, randomBytes } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { mkdir, readFile, writeFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { isAbsolute, join } from 'node:path';
import { protocolVersions } from '@noctium/sdk';
import { openNoctium } from './node_modules/@noctium/sdk/node/index.mjs';
import { driveNativeWitness, nativeAttempt } from './node_modules/@noctium/sdk/node/transaction.mjs';
import { requirePublic, runWorker } from './replay-worker.mjs';
import { pairConfig, pairHostContext, pairKey } from './pair-config.mjs';

const GENESIS = '1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf';
const DUST_SRS = 'ef08eb3fcf62df8f72c515cffa027e681808b530cb016eea104115545ef6d5c8';
const CAS = 'private_state.compare_exchange.v1';
const SUBMIT = 'chain.submit.v1';
const json = value => Buffer.from(JSON.stringify(value));
const parse = bytes => JSON.parse(bytes.toString('utf8'));
const digest = bytes => createHash('sha256').update(bytes).digest('hex');
const attemptId = () => randomBytes(32).toString('hex');
const savedValue = value => ({type: 'UIntRange<256>', value: String(value)});
let stage = 'setup';

function requiredPath(name) {
  const value = process.env[name];
  assert.ok(value && isAbsolute(value));
  return value;
}

// Broadcast in Rust, discard its reply and tell the client that the service failed.
// The addon calls live here so the installed package has no way to drop a reply.
function loseSubmitReply(client, pending, localnet) {
  assert.ok(client.advance().equals(pending));
  const addon = createRequire(import.meta.url)(requiredPath('NOCTIUM_REPLAY_ADDON'));
  const request = addon.clientRequest(client.active());
  try { addon.serviceFree(addon.localnetResolve(localnet.active(), request, false, Buffer.alloc(0))); }
  finally { addon.serviceFree(request); }
  return client.reportServiceFailure(pending);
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
  assert.deepEqual(Reflect.ownKeys(receipt).sort(), [
    'attemptId', 'contractAddress', 'contractStateSha256', 'finalizedHash', 'finalizedHeight', 'transactionId',
  ]);
  assert.equal(receipt.transactionId, native.transactionId);
  assert.equal(receipt.contractAddress, native.contractAddress);
  assert.equal(receipt.finalizedHeight, BigInt(native.height));
  assert.equal(receipt.finalizedHash, native.blockHash);
  assert.equal(receipt.contractStateSha256, native.contractStateSha256);
}

function checkNativeReceipt(receipt) {
  assert.deepEqual(Object.keys(receipt).sort(), [
    'blockHash', 'contractAddress', 'contractStateBytes', 'contractStateSha256', 'event', 'extrinsicHash',
    'extrinsicIndex', 'finalizedHash', 'finalizedHeight', 'height', 'intentId', 'transactionId',
  ]);
}

function finalized(client, event, contractAddress, expected, plan, planSha256) {
  const status = parse(client.advance());
  assert.ok(status.phase === 'Committed' && status.durableAcknowledged && status.privateAcknowledged &&
    status.privateCommitted && status.receipt);
  const {receipt} = status;
  checkNativeReceipt(receipt);
  assert.equal(receipt.event, event);
  assert.equal(receipt.contractAddress, contractAddress);
  assert.equal(receipt.transactionId, status.transactionId);
  const state = client.finalizedState();
  assert.equal(digest(state), receipt.contractStateSha256);
  assert.equal(state.length, receipt.contractStateBytes);
  const cell = parse(client.receiptCell(json({
    abiVersion: protocolVersions.abiVersion, name: 'total', keys: [],
    planSha256, stateSha256: receipt.contractStateSha256,
  }), plan));
  assert.deepEqual(cell, {abiVersion: protocolVersions.abiVersion, kind: 'cell', value: String(expected)});
  const {transactionId, height, blockHash, finalizedHeight, finalizedHash, extrinsicHash,
    extrinsicIndex, contractStateSha256, contractStateBytes} = receipt;
  return {event, transactionId, contractAddress, height, blockHash, finalizedHeight, finalizedHash,
    extrinsicHash, extrinsicIndex, contractStateSha256, contractStateBytes};
}

async function replay(scratch) {
  const endpoint = loopbackEndpoint();
  const bundleDirectory = requiredPath('NOCTIUM_PAIR_BUNDLE');
  const parameters = requiredPath('NOCTIUM_REPLAY_PARAMETERS');
  const config = pairConfig(process.env.NOCTIUM_PAIR_MANIFEST_SHA256);
  const {pairBinding, deployPair, submitPair, recoverPair} =
    await import(requiredPath('NOCTIUM_PAIR_APP'));
  const {profile, contract: contractName, entrypoint} = pairBinding;
  const plan = await readFile(join(bundleDirectory, 'plan/entrypoint.impact.json'));
  const planSha256 = digest(plan);
  const manifest = await readFile(join(bundleDirectory, 'manifest.json'));
  requirePublic('manifest_sha256', digest(manifest), config.trustedManifestSha256);
  const srs = await readFile(join(parameters, 'bls_midnight_2p' + config.k));
  requirePublic('proof_parameters_sha256', digest(srs), config.proofParametersSha256);
  const dustSrs = await readFile(join(parameters, 'bls_midnight_2p12'));
  requirePublic('dust_parameters_sha256', digest(dustSrs), DUST_SRS);
  const descriptor = parse(await readFile(requiredPath('NOCTIUM_PAIR_CLIENT')));
  assert.equal(descriptor.policy.profile, profile);
  assert.equal(descriptor.policy.genesis, GENESIS);
  const {networkId, maxDust} = descriptor.policy;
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
  const namespace = 'node-pair-result-' + deployId.slice(0, 24);
  const readSaved = () => readPrivate(localnet.privateValue(namespace, pairKey));
  const stateConfiguration = json({state: config.state});
  try {
    localnet = Localnet.open(localnetConfig, seed);
    const chain = parse(localnet.context());
    assert.equal(chain.profile, profile);
    requirePublic('genesis', chain.genesis, GENESIS);
    const ttl = Number(BigInt(chain.blockTime) + 1800n);
    const currentParameters = () => Buffer.from(parse(localnet.context()).chainParameters, 'hex');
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
      return {...protocolVersions, abiVersion: info.abiVersion, binding: pairBinding, contractAddress};
    }
    const approves = request => ['funding.native.v1', 'approval.sign.v1'].includes(request.operation);
    const context = (id, baseRevision) => pairHostContext({attemptId: id, namespace, baseRevision});
    let deployment;
    stage = 'deployment';
    const deployed = await deployPair({
      metadata: metadata(),
      async openDeployment(args) {
        assert.deepEqual(args, {});
        const hostContext = {...context(deployId, 'r0'), providers: [], operations: []};
        target.checkKeys(json({abiVersion: 1, k: config.k,
          proofParametersSha256: config.proofParametersSha256}), srs);
        const client = target.startDeployment(Buffer.from(entrypoint), descriptorBytes,
          json({hostContext, stages: []}));
        return {
          attemptId: deployId,
          transaction: nativeAttempt({
            client, localnet, profile, attemptId: deployId, contractAddress, event: 'Deploy',
            networkId, maxDust, intentSha256: parse(client.advance()).intentSha256, approve: approves, checkpoint: () => {},
          }),
          close() {
            try {
              deployment = finalized(client, 'Deploy', contractAddress, 0, plan, planSha256);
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

    {
      const id = attemptId();
      const expected = 14n;
      const baseRevision = 'r1';
      const privateRevision = 'r2';
      const priorValue = null;
      const before = journal();
      const checkpoint = join(scratch, id + '.bin');
      let transactionId;
      let broadcasts = 0;
      let recoveries = 0;
      function unchangedPrivate() {
        const current = journal();
        assert.deepEqual(current.namespaces, before.namespaces);
        assert.deepEqual(current.receipts, before.receipts);
        assert.deepEqual(readSaved(), priorValue);
        return current;
      }
      stage = 'submission';
      const submitted = await submitPair({
        metadata: metadata(),
        async openCall(input, {signal} = {}) {
          assert.deepEqual(input.public, {expected: '14'});
          assert.deepEqual(input.private, {request: {
            kind: 'struct', id: 'TypedWitness.Pair', fields: [
              {name: 'amount', value: {kind: 'uint', maximum: '255', value: '7'}},
              {name: 'okay', value: {kind: 'bool', value: true}},
            ],
          }});
          const hostContext = context(id, baseRevision);
          const witness = withEntropy(entropy => Witness.begin(
            target, state, callDescriptor, json({...input.public, ...input.private}),
            json(hostContext), currentParameters(), srs, entropy));
          state = undefined;
          let client, result, intentSha256;
          try {
            await driveNativeWitness(witness, hostContext, {
              respond(name, args, request) {
                return input.respond(name, args, request);
              },
            }, signal);
            const privateResult = withEntropy(entropy => witness.proveResult(entropy));
            result = readPrivate(privateResult);
            assert.deepEqual(result, {amount: '14'});
            intentSha256 = parse(witness.advance()).intentSha256;
            client = withEntropy(entropy => witness.startClient(descriptorBytes, entropy));
          } finally { witness.close(); }
          const guarded = {
            command: name => client.command(name),
            recoveryContext: () => client.recoveryContext(),
            reportServiceFailure: pending => client.reportServiceFailure(pending),
            resolve(pending, host, options) {
              const {operation} = parse(pending);
              assert.notEqual(operation, CAS);
              if (operation !== SUBMIT) return client.resolve(pending, host, options);
              assert.equal(++broadcasts, 1);
              assert.equal(unchangedPrivate().attempts[id].phase, 'Submitted');
              return loseSubmitReply(client, pending, host);
            },
          };
          return {
            attemptId: id, result,
            transaction: nativeAttempt({
              client: guarded, localnet, profile, attemptId: id, contractAddress, event: 'Call',
              entrypoint, networkId, maxDust, intentSha256, approve: approves,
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
      }, id);
      assert.equal(submitted, undefined);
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
        const identity = {attemptId: id, transactionId, contractAddress, planSha256};
        let receipt, accepted;
        let casRequests = 0;
        const result = await recoverPair({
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
                      checkNativeReceipt(accepted);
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
                  receipt = finalized(client, 'Call', contractAddress, expected, plan, planSha256);
                  assert.equal(parse(client.advance()).privateRevision, privateRevision);
                  if (!retry) state = client.takeState();
                } finally { client.close(); }
              },
            };
          },
          close() {},
        }, deployed);
        assert.deepEqual(Reflect.ownKeys(result).sort(), ['receipt', 'total']);
        assert.equal(result.receipt.attemptId, id);
        assert.equal(result.receipt.transactionId, transactionId);
        checkInclusion(result.receipt, receipt);
        assert.equal(result.total, expected);
        assert.ok(accepted);
        assert.equal(casRequests, retry ? 0 : 1);
        recoveries++;
        return {result, receipt};
      }
      stage = 'recovery';
      const settled = await recover(false);
      const committed = journal();
      assert.equal(committed.attempts[id].phase, 'Committed');
      const cas = committed.receipts[id];
      assert.ok(cas?.committed && cas.revision === privateRevision &&
        cas.identity.baseRevision === baseRevision && cas.identity.attemptId === id &&
        cas.identity.transactionId === transactionId);
      assert.deepEqual(committed.receipts, {...before.receipts, [id]: cas});
      assert.deepEqual(committed.namespaces, {...before.namespaces,
        [namespace]: {revision: 2, values: {[pairKey]: savedValue(expected)}},
      });
      assert.deepEqual(readSaved(), savedValue(expected));
      closeTarget();
      closeNetwork();

      stage = 'retry';
      const repeated = await recover(true);
      assert.deepEqual(repeated.result, settled.result);
      const {finalizedHeight, finalizedHash, ...included} = settled.receipt;
      const {finalizedHeight: later, finalizedHash: laterHash, ...retried} = repeated.receipt;
      assert.deepEqual(retried, included);
      assert.ok(BigInt(later) >= BigInt(finalizedHeight));
      assert.equal(later === finalizedHeight, laterHash === finalizedHash);
      assert.deepEqual(journal(), committed);
      assert.equal(recoveries, 2);
      assert.equal(broadcasts, 1);
      return {deployment, call: settled.receipt, recoveries, broadcasts, resultChecked: true};
    }
  } finally {
    seed.fill(0);
    try { state?.close(); } finally {
      try { closeTarget(); } finally { closeNetwork(); }
    }
  }
}

await runWorker(import.meta.url, 'node-pair-result-recovery', replay, () => stage);
