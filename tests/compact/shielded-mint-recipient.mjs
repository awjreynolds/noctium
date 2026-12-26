import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { mkdir, mkdtemp, rm, symlink } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/shielded-mint-recipient.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }), /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')));
assert.equal(runtime.versionString, '0.23.0');

const scratch = await mkdtemp(join(tmpdir(), 'noctium-shielded-mint-recipient-'));
try {
  const generated = join(scratch, 'compact');
  const source = fileURLToPath(new URL('./ShieldedMintRecipient.compact', import.meta.url));
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  await mkdir(dirname(runtimeLink), { recursive: true });
  await symlink(runtimeDirectory, runtimeLink, 'dir');
  const { Contract, circuitSignatures } = await import(pathToFileURL(join(generated, 'contract/index.js')));
  assert.deepEqual(circuitSignatures.mint.resultType, {
    tag: 'Struct', name: 'ShieldedCoinInfo', elements: [
      { name: 'nonce', type: { tag: 'Bytes', length: 32 } },
      { name: 'color', type: { tag: 'Bytes', length: 32 } },
      { name: 'value', type: { tag: 'Uint', maxval: '340282366920938463463374607431768211455' } },
    ],
  }, 'Compact returns one ShieldedCoinInfo record with a Uint<128> value');
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const own = '09'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const domain = new Uint8Array(32).fill(3);
  const nonce = new Uint8Array(32).fill(2);
  const makeContext = () => runtime.createCircuitContext({
    circuitId: 'mint', contractAddress: own, coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data, privateState: null,
  });
  const hex = (bytes) => Buffer.from(bytes).toString('hex');
  let derivedColor;
  for (const value of [0n, 5n, (1n << 64n) - 1n]) {
    for (const [route, isContract, address] of [
      ['self', true, new Uint8Array(32).fill(9)],
      ['other-contract', true, new Uint8Array(32).fill(5)],
      ['wallet', false, new Uint8Array(32).fill(9)],
    ]) {
      const { result, context } = await contract.circuits.mint(
        makeContext(), domain, nonce, value, isContract, address,
      );
      const effects = context.callContext.currentQueryContext.effects;
      const outputs = context.callContext.currentZswapLocalState.outputs;
      derivedColor ??= hex(result.color);
      assert.equal(hex(result.color), derivedColor);
      assert.deepEqual(result.nonce, nonce);
      assert.equal(result.value, value);
      assert.deepEqual([...effects.shieldedMints], [[hex(domain), value]]);
      assert.equal(outputs.length, 1);
      assert.deepEqual(outputs[0].coinInfo, result);
      assert.equal(outputs[0].recipient.is_left, !isContract);
      assert.deepEqual(isContract ? outputs[0].recipient.right.bytes : outputs[0].recipient.left.bytes,
        address);
      const amount = Buffer.alloc(16);
      amount.writeBigUInt64LE(value);
      const commitment = createHash('sha256').update(Buffer.concat([
        Buffer.from('midnight:zswap-cc[v1]'), Buffer.from(nonce), Buffer.from(result.color),
        amount, Buffer.from([isContract ? 0 : 1]), Buffer.from(address),
      ])).digest('hex');
      assert.deepEqual(effects.claimedShieldedSpends, [commitment], route);
      assert.deepEqual(effects.claimedShieldedReceives, route === 'self' ? [commitment] : [], route);
      assert.deepEqual(effects.claimedNullifiers, []);
    }
  }
  assert.equal(derivedColor,
    'd738bf22926853c0b8fd6ba18ba4225c55bec03cc154212d85b83e4df2b18cde');
  await assert.rejects(contract.circuits.mint(
    makeContext(), domain, nonce, 1n << 64n, true, new Uint8Array(32).fill(9),
  ));
  await assert.rejects(contract.circuits.mint(
    makeContext(), domain, new Uint8Array(31).fill(2), 5n, true, new Uint8Array(32).fill(9),
  ));
  console.log(JSON.stringify({ fixture: 'shielded-mint-recipient', derivedColor,
    routes: ['self', 'other-contract', 'wallet'], amounts: ['0', '5', '18446744073709551615'],
    exactSpendAndSelfReceive: true }));
} finally {
  await rm(scratch, { recursive: true, force: true });
}
