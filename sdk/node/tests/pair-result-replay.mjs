import assert from 'node:assert/strict';
import { createHash, randomBytes } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { mkdir, readFile } from 'node:fs/promises';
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

function finalized(client, event, contractAddress, expected, plan, planSha256) {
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
  const {pairBinding, deployPair, submitPair} =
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
    assert.equal(readSaved(), null);
    assert.equal(journal().namespaces[namespace].revision, 1);

    const id = attemptId();
    const before = journal();
    let call;
    let broadcasts = 0;
    let commits = 0;
    let resultChecked = false;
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
        const hostContext = context(id, 'r1');
        const witness = withEntropy(entropy => Witness.begin(
          target, state, callDescriptor, json({...input.public, ...input.private}),
          json(hostContext), currentParameters(), srs, entropy));
        state = undefined;
        let client, result, intentSha256;
        try {
          await driveNativeWitness(witness, hostContext, {
            respond: (name, args, request) => input.respond(name, args, request),
          }, signal);
          const privateResult = withEntropy(entropy => witness.proveResult(entropy));
          try {
            result = parse(privateResult);
            assert.deepEqual(result, {amount: '14'});
          } finally { privateResult.fill(0); }
          intentSha256 = parse(witness.advance()).intentSha256;
          client = withEntropy(entropy => witness.startClient(descriptorBytes, entropy));
        } finally { witness.close(); }
        const guarded = {
          command: name => client.command(name),
          recoveryContext: () => client.recoveryContext(),
          reportServiceFailure: pending => client.reportServiceFailure(pending),
          resolve(pending, host, options) {
            const {operation} = parse(pending);
            if (operation === SUBMIT) {
              assert.equal(++broadcasts, 1);
              assert.deepEqual(journal().namespaces, before.namespaces);
              assert.equal(readSaved(), null);
            }
            if (operation === CAS) {
              assert.equal(++commits, 1);
              assert.equal(readSaved(), null);
              assert.equal(journal().attempts[id].phase, 'AwaitingCas');
            }
            return client.resolve(pending, host, options);
          },
        };
        return {
          attemptId: id, result,
          transaction: nativeAttempt({
            client: guarded, localnet, profile, attemptId: id, contractAddress, event: 'Call',
            entrypoint, networkId, maxDust, intentSha256, approve: approves, checkpoint: () => {},
          }),
          close() {
            try {
              call = finalized(client, 'Call', contractAddress, 14, plan, planSha256);
              assert.equal(parse(client.advance()).privateRevision, 'r2');
              state = client.takeState();
            } finally { client.close(); }
          },
        };
      },
      close() {},
    }, id);
    stage = 'finality';
    checkInclusion(submitted.receipt, call);
    assert.deepEqual(submitted.result, {amount: 14n});
    resultChecked = true;
    assert.equal(broadcasts, 1);
    assert.equal(commits, 1);
    const committed = journal();
    assert.equal(committed.attempts[id].phase, 'Committed');
    assert.ok(committed.receipts[id]?.committed);
    assert.equal(committed.receipts[id].revision, 'r2');
    assert.equal(committed.receipts[id].identity.baseRevision, 'r1');
    assert.deepEqual(committed.namespaces, {...before.namespaces,
      [namespace]: {revision: 2, values: {[pairKey]: savedValue(14)}},
    });
    assert.deepEqual(readSaved(), savedValue(14));
    return {deployment, call, broadcasts, commits, resultChecked};
  } finally {
    seed.fill(0);
    try { state?.close(); } finally {
      try { closeTarget(); } finally { closeNetwork(); }
    }
  }
}

await runWorker(import.meta.url, 'node-pair-result', replay, () => stage);
