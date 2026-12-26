import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/dual-shielded-receive.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const scratchRoot = join(root, 'build/experiments');
mkdirSync(scratchRoot, { recursive: true });
const scratch = mkdtempSync(join(scratchRoot, 'dual-shielded-receive-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/DualShieldedReceive.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtimeUrl = pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href;
  const contractUrl = pathToFileURL(join(generated, 'contract/index.js')).href;
  const { createCircuitContext, createConstructorContext, dummyContractAddress } = await import(runtimeUrl);
  const { Contract } = await import(contractUrl);
  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const contractAddress = dummyContractAddress();
  const { currentContractState } = await contract.initialState(createConstructorContext(null, walletKey));
  const contextFor = () => createCircuitContext({
    circuitId: 'receiveTwo', contractAddress, coinPublicKeyOrZswapState: walletKey,
    contractState: currentContractState.data, privateState: null,
  });
  const color = new Uint8Array(32).fill(1);
  const first = { color, nonce: new Uint8Array(32).fill(2), value: 5n };
  const second = { color, nonce: new Uint8Array(32).fill(3), value: 7n };
  const firstCommitment = '84a93c4d7971bb71252e9b01a8cc75f4daffdcac90c25c3d3ea484a1b6eae3a0';
  const secondCommitment = '18223d0039cff09052561c92a663fc4fee14698372abf7fe1d15dbe201bf02a2';
  for (const { secondCoin, active, outputs, receives } of [
    { secondCoin: second, active: true, outputs: [first, second],
      receives: [secondCommitment, firstCommitment] },
    { secondCoin: second, active: false, outputs: [first],
      receives: [firstCommitment] },
  ]) {
    const { result, context } = await contract.circuits.receiveTwo(contextFor(), first, secondCoin, active);
    const query = context.callContext.currentQueryContext;
    const offer = context.callContext.currentZswapLocalState;
    assert.deepEqual(result, []);
    assert.deepEqual(offer.inputs, []);
    assert.deepEqual(offer.outputs.map(({ coinInfo }) => coinInfo), outputs);
    for (const output of offer.outputs) {
      assert.equal(output.recipient.is_left, false);
      assert.deepEqual(output.recipient.right.bytes, new Uint8Array(32));
    }
    assert.deepEqual(query.effects.claimedShieldedReceives, receives);
    assert.deepEqual(query.effects.claimedNullifiers, []);
    assert.deepEqual(query.effects.claimedShieldedSpends, []);
  }
  await assert.rejects(() => contract.circuits.receiveTwo(contextFor(), first, first, true),
    error => error?.isCompactError === true, 'one coin was received twice');
  console.log('Dual receive: staged order, exact commitments, repeated coin and inactive call matched');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
