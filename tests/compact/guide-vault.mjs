import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/guide-vault.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const runtimeDirectory = resolve(runtimePath);
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'guide-vault-'));

try {
  execFileSync(compactc,
    ['--feature-ledger-10', '--skip-zk', join(root, 'tests/CompactVault/Vault.compact'), scratch]);
  const link = join(scratch, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(link), { recursive: true });
  symlinkSync(runtimeDirectory, link, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(scratch, 'contract/index.js')).href);

  const wallet = '00'.repeat(32);
  const secret = byte => new Uint8Array(32).fill(byte);
  const account = byte => new Uint8Array(createHash('sha256').update(secret(byte)).digest());
  const signer = byte => new Contract({ ownerSecret: ({ privateState }) => [privateState, secret(byte)] });
  const call = async (state, byte, circuitId, ...values) => {
    const context = runtime.createCircuitContext({
      circuitId, contractAddress: runtime.dummyContractAddress(), coinPublicKeyOrZswapState: wallet,
      contractState: state, privateState: null });
    const { context: after } = await signer(byte).circuits[circuitId](context, ...values);
    return after.callContext.currentQueryContext.state;
  };
  const balance = state => ledger(state).balances.lookup(account(1));

  const { currentContractState } = await signer(1).initialState(
    runtime.createConstructorContext(null, wallet), 100n);
  const funded = await call(currentContractState.data, 1, 'deposit', account(1), 40n);
  const paid = await call(funded, 1, 'withdraw', 15n);
  assert.deepEqual([balance(paid), ledger(paid).latest], [25n, 40n]);
  await assert.rejects(call(funded, 1, 'withdraw', 41n), /insufficient balance/);
  const full = await call(funded, 1, 'deposit', account(1), 60n);
  assert.equal(balance(full), 100n);
  await assert.rejects(call(full, 1, 'deposit', account(1), 1n), /account limit exceeded/);
  await assert.rejects(call(funded, 2, 'withdraw', 1n), /expected a cell, received null/);
  console.log(JSON.stringify({ balance: '25', latest: '40', full: '100', refused: 3 }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
