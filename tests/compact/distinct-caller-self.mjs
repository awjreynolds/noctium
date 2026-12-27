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
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/1914-caller-self-'));

try {
  const calleeDir = join(scratch, 'callee');
  const callerDir = join(scratch, 'caller');
  execFileSync(compactc, ['--feature-ledger-10', source('DistinctCallerSelfB.compact'), calleeDir]);
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source('DistinctCallerSelfA.compact'), callerDir]);
  for (const generated of [calleeDir, callerDir]) {
    const link = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
    mkdirSync(dirname(link), { recursive: true });
    symlinkSync(runtimeDirectory, link, 'dir');
  }
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const calleeModule = await import(pathToFileURL(join(calleeDir, 'contract/index.js')).href);
  const callerModule = await import(pathToFileURL(join(callerDir, 'contract/index.js')).href);
  const wallet = '00'.repeat(32);
  const callerAddress = '11'.repeat(32);
  const calleeAddress = '22'.repeat(32);
  const callee = new calleeModule.Contract({});
  const initialCallee = await callee.initialState(runtime.createConstructorContext(null, wallet));
  const operation = new runtime.ContractOperation();
  operation.verifierKey = Uint8Array.from(readFileSync(join(calleeDir, 'keys/inspect.verifier')));
  initialCallee.currentContractState.setOperation('inspect', operation);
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
  const target = { bytes: Uint8Array.from(Buffer.from(calleeAddress, 'hex')) };
  const { result, context: after } = await caller.circuits.run(context, target);
  assert.deepEqual(result, [
    Uint8Array.from(Buffer.from(calleeAddress, 'hex')),
    Uint8Array.from(Buffer.from(callerAddress, 'hex')),
  ]);
  const claims = [...after.callContext.currentQueryContext.effects.claimedContractCalls];
  assert.equal(claims.length, 1);
  assert.equal(claims[0][1], calleeAddress);
  console.log(JSON.stringify({
    compiler, runtime: runtime.versionString, callerAddress, calleeAddress,
    result: [calleeAddress, callerAddress], claimCount: claims.length,
    sourceSha256: {
      caller: sha256(readFileSync(source('DistinctCallerSelfA.compact'))),
      callee: sha256(readFileSync(source('DistinctCallerSelfB.compact'))),
    },
    generatedJsSha256: {
      caller: sha256(readFileSync(join(callerDir, 'contract/index.js'))),
      callee: sha256(readFileSync(join(calleeDir, 'contract/index.js'))),
    },
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
