import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/unshielded-mint-recipient.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimePath);

const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/, `unexpected Compact compiler: ${compilerVersion}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/UnshieldedMintRecipient.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'unshielded-mint-recipient-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const own = '09'.repeat(32);
  const domain = Uint8Array.from({ length: 32 }, (_, index) => index + 1);
  const amount = 7n;
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet),
  );

  let derivedColor;
  let otherClaim;
  for (const [enabled, isContract, recipientByte, credited] of [
    [true, true, 9, true], [true, true, 23, false], [true, false, 9, false],
    [false, true, 9, false],
  ]) {
    const recipient = new Uint8Array(32).fill(recipientByte);
    const context = runtime.createCircuitContext({
      circuitId: 'mint', contractAddress: own, coinPublicKeyOrZswapState: wallet,
      contractState: currentContractState.data, privateState: null,
    });
    const { result, context: after } = await contract.circuits.mint(
      context, domain, amount, isContract, recipient, enabled,
    );
    const effects = after.callContext.currentQueryContext.effects;
    const color = Buffer.from(result).toString('hex');
    if (!enabled) {
      assert.equal(color, '00'.repeat(32));
      assert.deepEqual([...effects.unshieldedMints], []);
      assert.deepEqual([...effects.unshieldedInputs], []);
      assert.deepEqual([...effects.unshieldedOutputs], []);
      assert.deepEqual([...effects.claimedUnshieldedSpends], []);
      continue;
    }
    derivedColor ??= color;
    assert.equal(color, derivedColor, 'recipient selection does not change the token color');
    const token = { tag: 'unshielded', raw: color };
    const address = Buffer.from(recipient).toString('hex');
    const target = { tag: isContract ? 'contract' : 'user', address };

    assert.deepEqual([...effects.unshieldedMints], [[Buffer.from(domain).toString('hex'), amount]]);
    assert.deepEqual([...effects.unshieldedInputs], credited ? [[token, amount]] : []);
    assert.deepEqual([...effects.unshieldedOutputs], []);
    assert.deepEqual([...effects.claimedUnshieldedSpends], [[[token, target], amount]]);
    if (isContract && recipientByte === 23) otherClaim = { token, target };
  }
  assert.ok(otherClaim);
  const changedDomain = Uint8Array.from(domain);
  changedDomain[31] ^= 1;
  const changed = await contract.circuits.mint(runtime.createCircuitContext({
    circuitId: 'mint', contractAddress: own, coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data, privateState: null,
  }), changedDomain, amount, true, new Uint8Array(32).fill(23), true);
  assert.notEqual(Buffer.from(changed.result).toString('hex'), derivedColor);
  assert.deepEqual([...changed.context.callContext.currentQueryContext.effects.unshieldedMints],
    [[Buffer.from(changedDomain).toString('hex'), amount]]);
  for (const enabled of [true, false]) {
    const received = await contract.circuits.acceptMint(runtime.createCircuitContext({
      circuitId: 'acceptMint', contractAddress: '17'.repeat(32), coinPublicKeyOrZswapState: wallet,
      contractState: currentContractState.data, privateState: null,
    }), Buffer.from(derivedColor, 'hex'), amount, enabled);
    const effects = received.context.callContext.currentQueryContext.effects;
    assert.deepEqual([...effects.unshieldedInputs], enabled ? [[otherClaim.token, amount]] : []);
    assert.deepEqual([...effects.unshieldedMints], []);
    assert.deepEqual([...effects.claimedUnshieldedSpends], []);
  }
  console.log(JSON.stringify({
    fixture: 'unshielded-mint-recipient', derivedColor,
    cases: ['contract-self', 'contract-other', 'user-same-bytes', 'inactive'],
    exactMintSpend: true, selfOnlyCredit: true, outputs: 0,
    otherContractReceive: true, changedDomainChangesColor: true,
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
