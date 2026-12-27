import assert from 'node:assert/strict';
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
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/guarded-call-'));

try {
  const calleeDir = join(scratch, 'callee');
  const callerDir = join(scratch, 'caller');
  execFileSync(compactc, ['--feature-ledger-10', source('HelperContractCallee.compact'), calleeDir]);
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source('HelperContractCall.compact'), callerDir]);
  for (const generated of [calleeDir, callerDir]) {
    const link = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
    mkdirSync(dirname(link), { recursive: true });
    symlinkSync(runtimeDirectory, link, 'dir');
  }
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const calleeModule = await import(pathToFileURL(join(calleeDir, 'contract/index.js')).href);
  const callerModule = await import(pathToFileURL(join(callerDir, 'contract/index.js')).href);
  const wallet = '00'.repeat(32);
  const target = '11'.repeat(32);
  const parent = '33'.repeat(32);
  const block = '44'.repeat(32);
  const reference = { bytes: Uint8Array.from(Buffer.from(target, 'hex')) };
  for (const enabled of [false, true]) {
    const caller = new callerModule.Contract({});
    const initial = await caller.initialState(runtime.createConstructorContext(null, wallet));
    const callee = new calleeModule.Contract({});
    const { currentContractState: state } =
      await callee.initialState(runtime.createConstructorContext(null, wallet));
    const operation = new runtime.ContractOperation();
    operation.verifierKey = Uint8Array.from(readFileSync(join(calleeDir, 'keys/move.verifier')));
    state.setOperation('move', operation);
    let loads = 0;
    let fetches = 0;
    const context = runtime.createCircuitContext({
      circuitId: 'forward', contractAddress: parent, coinPublicKeyOrZswapState: wallet,
      contractState: initial.currentContractState.data, privateState: null, parentBlockHash: block,
      crossContract: {
        stateProvider: {
          async getContractState(hash, address) {
            assert.equal(hash, block);
            assert.equal(address, target);
            fetches++;
            return state;
          },
        },
        moduleProvider: {
          resolve(address) {
            assert.equal(address, target);
            loads++;
            return async () => calleeModule;
          },
        },
      },
    });
    const { result, context: after } = await caller.circuits.forward(context, reference, enabled, 3n);
    const claims = [...after.callContext.currentQueryContext.effects.claimedContractCalls].length;
    const total = calleeModule.ledger(enabled ? after.queryContexts[target].state : state.data).total;
    assert.equal(result, enabled ? 13n : 0n);
    assert.equal(total, enabled ? 13n : 10n);
    assert.deepEqual([loads, fetches, claims], Array(3).fill(Number(enabled)));
    console.log({ enabled, result, loads, fetches, claims, total });
  }
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
