import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/tagged-recipient-collision.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(), /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1635-recipient-collision-'));
try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/TaggedRecipientCollision.compact'), generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const own = '09'.repeat(32);
  const otherA = '17'.repeat(32);
  const otherB = '29'.repeat(32);
  const domain = Uint8Array.from({ length: 32 }, (_, index) => index + 1);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const context = (circuitId, address = own) => runtime.createCircuitContext({
    circuitId, contractAddress: address, coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data, privateState: null,
  });
  const run = async (skipped, suppliedOwn = own, sameBytesIsContract = false) => contract.circuits.distribute(
    context('distribute'), domain, Buffer.from(suppliedOwn, 'hex'), Buffer.from(otherA, 'hex'),
    Buffer.from(otherB, 'hex'), skipped, sameBytesIsContract,
  );
  const { result, context: after } = await run(false);
  assert.deepEqual(result, []);
  const effects = after.callContext.currentQueryContext.effects;
  const [[, color]] = [...effects.unshieldedMints];
  assert.equal(color, 10n);
  const colorHex = Buffer.from([...effects.claimedUnshieldedSpends][0][0][0].raw, 'hex').toString('hex');
  const token = { tag: 'unshielded', raw: colorHex };
  const target = (tag, address) => ({ tag, address });
  assert.deepEqual([...effects.unshieldedMints], [[Buffer.from(domain).toString('hex'), 10n]]);
  assert.deepEqual([...effects.unshieldedInputs], [[token, 17n]]);
  assert.deepEqual([...effects.unshieldedOutputs], [[token, 17n]]);
  assert.deepEqual([...effects.claimedUnshieldedSpends], [
    [[token, target('user', own)], 3n],
    [[token, target('contract', own)], 17n],
    [[token, target('contract', otherA)], 5n],
    [[token, target('contract', otherB)], 2n],
  ]);
  const skippedResult = await run(true);
  const skippedEffects = skippedResult.context.callContext.currentQueryContext.effects;
  assert.deepEqual([...skippedEffects.unshieldedOutputs], [[token, 28n]]);
  assert.deepEqual([...skippedEffects.claimedUnshieldedSpends].find(([[, recipient]]) =>
    recipient.tag === 'user' && recipient.address === otherB),
  [[token, target('user', otherB)], 11n]);
  const contractTagged = await run(false, own, true);
  const contractEffects = contractTagged.context.callContext.currentQueryContext.effects;
  assert.deepEqual([...contractEffects.unshieldedInputs], [[token, 20n]]);
  assert.deepEqual([...contractEffects.claimedUnshieldedSpends].find(([[, recipient]]) =>
    recipient.tag === 'contract' && recipient.address === own),
  [[token, target('contract', own)], 20n]);
  assert.equal([...contractEffects.claimedUnshieldedSpends].some(([[, recipient]]) =>
    recipient.tag === 'user' && recipient.address === own), false);
  for (const [address, amount] of [[otherA, 5n], [otherB, 2n]]) {
    const accepted = await contract.circuits.accept(context('accept', address), Buffer.from(colorHex, 'hex'), amount);
    assert.deepEqual(accepted.result, []);
    assert.deepEqual([...accepted.context.callContext.currentQueryContext.effects.unshieldedInputs], [[token, amount]]);
  }
  await assert.rejects(() => run(false, otherA));
  console.log(JSON.stringify({ fixture: 'tagged-recipient-collision', color: colorHex,
    selfContract: '7', otherContract: '5', sameBytesUser: '3', secondContract: '2',
    totalOutputs: '17', selfCredit: '17', skippedClaim: '11' }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
