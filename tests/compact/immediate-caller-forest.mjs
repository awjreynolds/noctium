import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/immediate-caller-forest.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
assert.equal(JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8')).version,
  '0.23.0');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiment = join(root, 'build/experiments/1792-compact-caller-forest');
mkdirSync(experiment, { recursive: true });
const scratch = mkdtempSync(join(experiment, 'oracle-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/ImmediateCallerForest.compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const address = (byte) => new Uint8Array(32).fill(byte);
  const zero = address(0);
  const cases = [];
  async function inspect(name, selfByte, callerByte, enabled, expected) {
    const self = address(selfByte);
    const caller = callerByte === null ? null : address(callerByte);
    const context = runtime.createCircuitContext({
      circuitId: 'inspect', contractAddress: Buffer.from(self).toString('hex'),
      coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data,
      privateState: null,
    });
    if (caller !== null) {
      context.callContext.currentQueryContext.block = {
        ...context.callContext.currentQueryContext.block,
        caller: { tag: 'contract', address: Buffer.from(caller).toString('hex') },
      };
    }
    const { result } = await contract.circuits.inspect(context, enabled);
    assert.deepEqual(result, expected, name);
    cases.push({ name, self: Buffer.from(self).toString('hex'),
      caller: caller === null ? null : Buffer.from(caller).toString('hex'),
      enabled, result: { present: result[0], isContract: result[1],
        contract: Buffer.from(result[2]).toString('hex') } });
  }
  await inspect('B sees A', 22, 11, true, [true, true, address(11)]);
  await inspect('C sees B', 33, 22, true, [true, true, address(22)]);
  await inspect('B guard inactive', 22, 11, false, [false, false, zero]);
  await inspect('C guard inactive', 33, 22, false, [false, false, zero]);
  await inspect('top-level no caller', 11, null, true, [false, false, zero]);

  console.log(JSON.stringify({ cases }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
