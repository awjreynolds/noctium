import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/private-record-stage.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtime = resolve(runtimePath);
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
const metadata = JSON.parse(readFileSync(join(runtime, 'package.json')));
assert.equal(metadata.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(metadata.version, '0.23.0');

const source = fileURLToPath(new URL('./PrivateRecordStage.compact', import.meta.url));
const experiments = fileURLToPath(new URL('../../build/experiments', import.meta.url));
mkdirSync(experiments, { recursive: true });
const out = mkdtempSync(join(experiments, '575-compact-'));
try {
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, out]);
  const runtimeLink = join(out, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtime, runtimeLink, 'dir');
  const { createCircuitContext, createConstructorContext, dummyContractAddress } =
    await import(pathToFileURL(join(runtime, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(out, 'contract/index.js')).href);
  const oldReceipt = { amount: 2n, okay: true };
  const newReceipt = { amount: 3n, okay: false };
  const walletKey = '00'.repeat(32);
  async function run(readReceipt) {
    const contract = new Contract({
      readReceipt: ({ privateState }) => [privateState, readReceipt(privateState)],
      stageReceipt: (_, value) => [value, []],
    });
    const { currentContractState } = await contract.initialState(createConstructorContext(oldReceipt, walletKey));
    return contract.circuits.advance(createCircuitContext({
      circuitId: 'advance', contractAddress: dummyContractAddress(),
      coinPublicKeyOrZswapState: walletKey, contractState: currentContractState.data,
      privateState: oldReceipt,
    }), 2n);
  }
  const result = await run(receipt => receipt);
  assert.deepEqual(result.result, [true, 2n]);
  assert.deepEqual(result.context.callContext.currentPrivateState, newReceipt);
  await assert.rejects(() => run(() => oldReceipt), /stale receipt/);
  async function runConditional(stageAgain, staleFinal = false) {
    let reads = 0;
    const stages = [];
    const contract = new Contract({
      readReceipt: ({ privateState }) => {
        reads++;
        return [privateState, staleFinal && reads === 3 ? newReceipt : privateState];
      },
      stageReceipt: (_, value) => {
        stages.push(value);
        return [value, []];
      },
    });
    const { currentContractState } = await contract.initialState(createConstructorContext(oldReceipt, walletKey));
    const context = createCircuitContext({
      circuitId: 'advanceConditional', contractAddress: dummyContractAddress(),
      coinPublicKeyOrZswapState: walletKey, contractState: currentContractState.data,
      privateState: oldReceipt,
    });
    const outcome = () => contract.circuits.advanceConditional(context, 2n, stageAgain);
    if (staleFinal) {
      await assert.rejects(outcome, /stale final receipt/);
      assert.deepEqual(stages, [newReceipt, { amount: 7n, okay: true }]);
      assert.equal(reads, 3);
      return;
    }
    const advanced = await outcome();
    assert.deepEqual(advanced.result, stageAgain ? [3n, false, 7n, true] : [3n, false, 3n, false]);
    assert.deepEqual(advanced.context.callContext.currentPrivateState,
      stageAgain ? { amount: 7n, okay: true } : newReceipt);
    assert.deepEqual(stages, stageAgain ? [newReceipt, { amount: 7n, okay: true }] : [newReceipt]);
    assert.equal(reads, 3);
  }
  await runConditional(false);
  await runConditional(true);
  await runConditional(true, true);
  console.log('Compact reference matched one and two tentative stages, first and final reads, and stale final rejection');
} finally {
  rmSync(out, { recursive: true, force: true });
}
