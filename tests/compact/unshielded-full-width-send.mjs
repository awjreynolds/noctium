import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compiler, runtimeArgument] = process.argv.slice(2);
assert.ok(compiler && runtimeArgument,
  'usage: node tests/compact/unshielded-full-width-send.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const evidence = JSON.parse(readFileSync(join(root, 'tests/unshielded-full-width-send-evidence.json'), 'utf8'));
const runtimeDirectory = resolve(runtimeArgument);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
const version = execFileSync(compiler, ['--version'], { encoding: 'utf8' }).trim();
assert.equal(version, evidence.compactCompiler);
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, evidence.compactRuntime);

const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'unshielded-full-width-send-'));
try {
  const compiled = join(scratch, 'compiled');
  execFileSync(compiler, ['--skip-zk', join(root, 'tests/compact/UnshieldedSend.compact'), compiled]);
  const runtimeLink = join(compiled, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(compiled, 'contract/index.js')).href);
  const contract = new Contract({});
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, evidence.context.wallet));
  const initialState = currentContractState.data.state.encode();
  const color = Buffer.from(evidence.context.color, 'hex');
  const makeContext = () => runtime.createCircuitContext({
    circuitId: 'transfer', contractAddress: evidence.context.contractAddress,
    coinPublicKeyOrZswapState: evidence.context.wallet,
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
  for (const testCase of evidence.cases) {
    const recipient = Buffer.from(testCase.recipient, 'hex');
    const input = makeContext();
    const { result, context } = await contract.circuits.transfer(
      input, color, BigInt(testCase.amount), testCase.isContract, recipient);
    assert.deepEqual(effectsOf(context), testCase.effects, testCase.name);
    assert.deepEqual(context.callContext.currentQueryContext.state.state.encode(), initialState);
    assert.deepEqual(result, []);
  }
  for (const testCase of evidence.cases) {
    const input = makeContext();
    await assert.rejects(
      () => contract.circuits.transfer(input, color, BigInt(evidence.overflow),
        testCase.isContract, Buffer.from(testCase.recipient, 'hex')),
      /type error: transfer argument 2 .*expected value of type Uint<0\.\.340282366920938463463374607431768211456>/);
    assert.deepEqual(effectsOf(input), evidence.emptyEffects, `${testCase.name} overflow changed effects`);
    assert.deepEqual(input.callContext.currentQueryContext.state.state.encode(), initialState);
  }
  console.log(`Compact ${version}: UInt128.MAX exact tagged effects for three recipients; MAX+1 rejected with empty maps`);
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
