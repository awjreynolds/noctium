import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compiler, runtimeArgument] = process.argv.slice(2);
assert.ok(compiler && runtimeArgument,
  'usage: node tests/compact/unshielded-full-width-send.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const reference = JSON.parse(readFileSync(join(root, 'tests/unshielded-full-width-send-cases.json'), 'utf8'));
const runtimeDirectory = resolve(runtimeArgument);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
const version = execFileSync(compiler, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'unshielded-full-width-send-'));
try {
  const compiled = join(scratch, 'compiled');
  execFileSync(compiler, ['--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/UnshieldedSend.compact'), compiled]);
  const runtimeLink = join(compiled, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(compiled, 'contract/index.js')).href);
  const contract = new Contract({});
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, reference.context.wallet));
  const initialState = currentContractState.data.state.encode();
  const color = Buffer.from(reference.context.color, 'hex');
  const makeContext = () => runtime.createCircuitContext({
    circuitId: 'transfer', contractAddress: reference.context.contractAddress,
    coinPublicKeyOrZswapState: reference.context.wallet,
    contractState: currentContractState.data, privateState: null,
  });
  const entries = (map) => [...map].map(([key, amount]) => [key, amount.toString()]);
  const effectsOf = (context) => {
    const effects = context.callContext.currentQueryContext.effects;
    return {
      unshieldedInputs: entries(effects.unshieldedInputs),
      unshieldedOutputs: entries(effects.unshieldedOutputs),
      claimedUnshieldedSpends: entries(effects.claimedUnshieldedSpends),
    };
  };
  for (const testCase of reference.cases) {
    const recipient = Buffer.from(testCase.recipient, 'hex');
    const input = makeContext();
    const { result, context } = await contract.circuits.transfer(
      input, color, BigInt(testCase.amount), testCase.isContract, recipient);
    assert.deepEqual(effectsOf(context), testCase.effects, testCase.name);
    assert.deepEqual(context.callContext.currentQueryContext.state.state.encode(), initialState);
    assert.deepEqual(result, []);
  }
  for (const testCase of reference.cases) {
    const input = makeContext();
    await assert.rejects(
      () => contract.circuits.transfer(input, color, BigInt(reference.overflow),
        testCase.isContract, Buffer.from(testCase.recipient, 'hex')),
      /type error: transfer argument 2 .*expected value of type Uint<0\.\.340282366920938463463374607431768211456>/);
    assert.deepEqual(effectsOf(input), reference.emptyEffects, `${testCase.name} overflow changed effects`);
    assert.deepEqual(input.callContext.currentQueryContext.state.state.encode(), initialState);
  }
  console.log(`Compact ${version}: UInt128.MAX exact tagged effects for three recipients; MAX+1 rejected with empty maps`);
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
