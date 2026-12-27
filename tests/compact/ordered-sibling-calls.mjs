import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath, 'pass Compact 0.38.0 and Runtime 0.23.0 paths');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = name => join(root, 'tests/compact', name);
const sha = value => createHash('sha256').update(value).digest('hex');
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/1897-compact-'));

try {
  const calleeDir = join(scratch, 'callee');
  const callerDir = join(scratch, 'caller');
  execFileSync(compactc, ['--feature-ledger-10', source('OrderedSiblingCallee.compact'), calleeDir]);
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source('OrderedSiblingCaller.compact'), callerDir]);
  for (const generated of [calleeDir, callerDir]) {
    const link = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
    mkdirSync(dirname(link), { recursive: true });
    symlinkSync(runtimeDirectory, link, 'dir');
  }
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const calleeModule = await import(pathToFileURL(join(calleeDir, 'contract/index.js')).href);
  const callerModule = await import(pathToFileURL(join(callerDir, 'contract/index.js')).href);
  const calleeInfo = JSON.parse(readFileSync(join(calleeDir, 'compiler/contract-info.json'), 'utf8'));
  const callerInfo = JSON.parse(readFileSync(join(callerDir, 'compiler/contract-info.json'), 'utf8'));
  assert.deepEqual(calleeInfo.circuits.map(circuit => circuit.name), ['advance']);
  assert.deepEqual(calleeInfo.circuits[0].arguments.map(argument => argument.type['type-name']), ['Field']);
  assert.equal(calleeInfo.circuits[0]['result-type']['type-name'], 'Field');
  assert.deepEqual(callerInfo.circuits.map(circuit => circuit.name), ['run']);
  assert.equal(callerInfo.circuits[0].arguments[0].type.name, 'RunningTotal');

  const wallet = '00'.repeat(32);
  const calleeAddress = '11'.repeat(32);
  const callerAddress = '33'.repeat(32);
  const callee = new calleeModule.Contract({});
  const initialCallee = await callee.initialState(runtime.createConstructorContext(null, wallet));
  assert.equal(calleeModule.ledger(initialCallee.currentContractState.data).total, 10n);
  const operation = new runtime.ContractOperation();
  operation.verifierKey = Uint8Array.from(readFileSync(join(calleeDir, 'keys/advance.verifier')));
  initialCallee.currentContractState.setOperation('advance', operation);
  const states = new Map([[calleeAddress, initialCallee.currentContractState]]);
  const caller = new callerModule.Contract({});
  const initialCaller = await caller.initialState(runtime.createConstructorContext(null, wallet));
  const context = runtime.createCircuitContext({
    circuitId: 'run', contractAddress: callerAddress, coinPublicKeyOrZswapState: wallet,
    contractState: initialCaller.currentContractState.data, privateState: null,
    parentBlockHash: '00'.repeat(32),
    crossContract: {
      stateProvider: { async getContractState(_blockHash, address) { return states.get(address); } },
      moduleProvider: { resolve(address) { return states.has(address) ? async () => calleeModule : undefined; } },
    },
  });
  const reference = { bytes: Uint8Array.from(Buffer.from(calleeAddress, 'hex')) };
  const { result, context: after } = await caller.circuits.run(context, reference, 2n, 3n);
  assert.deepEqual(result, [12n, 15n]);
  const claims = [...after.callContext.currentQueryContext.effects.claimedContractCalls]
    .sort((left, right) => Number(left[0] - right[0]));
  assert.equal(claims.length, 2);
  assert.deepEqual(claims.map(claim => claim[0]), [0n, 1n]);
  assert.ok(claims.every(claim => claim[1] === calleeAddress));
  assert.equal(claims[0][2], claims[1][2]);
  assert.notDeepEqual(claims[0][3], claims[1][3]);
  const ordered = claims.map(claim => ({
    sequence: claim[0].toString(), target: claim[1], selector: claim[2],
    commitment: Buffer.from(claim[3]).toString('hex'),
  }));
  assert.ok(ordered.every(claim => claim.commitment.length === 66));

  const staleContext = runtime.createCircuitContext({
    circuitId: 'advance', contractAddress: calleeAddress, coinPublicKeyOrZswapState: wallet,
    contractState: initialCallee.currentContractState.data, privateState: null,
    parentBlockHash: '00'.repeat(32),
  });
  const stale = await callee.circuits.advance(staleContext, 3n);
  assert.equal(stale.result, 13n);

  console.log(JSON.stringify({
    compiler, runtime: runtime.versionString,
    callerAddress, calleeAddress, selector: ordered[0].selector,
    initialTotal: '10', increments: ['2', '3'], observations: ['12', '15'],
    staleSecond: '13', orderedClaims: ordered,
    sourceSha256: {
      callee: sha(readFileSync(source('OrderedSiblingCallee.compact'))),
      caller: sha(readFileSync(source('OrderedSiblingCaller.compact'))),
    },
    generatedJsSha256: {
      callee: sha(readFileSync(join(calleeDir, 'contract/index.js'))),
      caller: sha(readFileSync(join(callerDir, 'contract/index.js'))),
    },
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
