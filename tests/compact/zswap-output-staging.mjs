import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { mkdir, mkdtemp, rm, symlink } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/zswap-output-staging.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }), /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')));
assert.equal(runtime.versionString, '0.23.0');

const scratch = await mkdtemp(join(tmpdir(), 'noctium-zswap-output-staging-'));
try {
  const generated = join(scratch, 'compact');
  const source = fileURLToPath(new URL('./ShieldedMintRecipient.compact', import.meta.url));
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  await mkdir(dirname(runtimeLink), { recursive: true });
  await symlink(runtimeDirectory, runtimeLink, 'dir');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')));
  const own = '09'.repeat(32);
  const wallet = '00'.repeat(32);
  const contract = new Contract({});
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const makeContext = () => runtime.createCircuitContext({
    circuitId: 'mint', contractAddress: own, coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data, privateState: null,
  });
  const domain = new Uint8Array(32).fill(3);
  const nonce = new Uint8Array(32).fill(2);
  const color = new Uint8Array(Buffer.from(
    'd738bf22926853c0b8fd6ba18ba4225c55bec03cc154212d85b83e4df2b18cde', 'hex'));
  const address = new Uint8Array(Buffer.from(
    'e9f0723125a26b093e3acf6349d60d1e4571eb42aab1d1dd47e2aabfe93435cc', 'hex'));
  const coin = { nonce, color, value: 5n };
  const commitment = (info, isContract) => {
    const amount = Buffer.alloc(16);
    amount.writeBigUInt64LE(info.value);
    return createHash('sha256').update(Buffer.concat([
      Buffer.from('midnight:zswap-cc[v1]'), Buffer.from(info.nonce), Buffer.from(info.color),
      amount, Buffer.from([isContract ? 0 : 1]), Buffer.from(address),
    ])).digest('hex');
  };
  const observed = [];
  for (const isContract of [false, true]) {
    const mint = async value => {
      const { context, result } = await contract.circuits.mint(
        makeContext(), domain, nonce, value, isContract, address);
      return { result, outputs: context.callContext.currentZswapLocalState.outputs,
        spends: context.callContext.currentQueryContext.effects.claimedShieldedSpends };
    };
    const recipient = { is_left: !isContract,
      left: { bytes: isContract ? new Uint8Array(32) : address },
      right: { bytes: isContract ? address : new Uint8Array(32) } };
    const { result, outputs, spends } = await mint(coin.value);
    assert.deepEqual(result, coin);
    assert.deepEqual(outputs, [{ coinInfo: coin, recipient }]);
    const expected = commitment(coin, isContract);
    assert.deepEqual(spends, [expected]);
    observed.push(expected);
    assert.notDeepEqual((await mint(6n)).spends, spends);
  }
  assert.notEqual(observed[0], observed[1], 'recipient tag changes the commitment for identical bytes');
  assert.deepEqual(observed, [
    'b9b64f29318245783de2a4540c1df9067a73d3b5d52cb5d88e4b2173ee4962f6',
    'be2bc4a70598d04f83480f2935c8968344b46977f685ebb19b3b4aa391f26c15',
  ]);
  console.log(JSON.stringify({ fixture: 'zswap-output-staging',
    nonce: Buffer.from(nonce).toString('hex'), color: Buffer.from(color).toString('hex'),
    recipient: Buffer.from(address).toString('hex'), amount: '5',
    walletCommitment: observed[0], contractCommitment: observed[1] }));
} finally {
  await rm(scratch, { recursive: true, force: true });
}
