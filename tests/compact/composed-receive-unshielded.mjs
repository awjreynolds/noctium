import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/composed-receive-unshielded.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1596-composed-receive-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(projectRoot, 'tests/compact/ComposedReceiveUnshielded.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const info = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  const paired = info.circuits.find(circuit => circuit.name === 'pairedReceive');
  assert.deepEqual(paired.arguments.map(argument => argument.name),
    ['firstColor', 'secondColor', 'firstAmount', 'secondAmount', 'secondEnabled']);
  assert.deepEqual(paired.arguments.map(argument => argument.type['type-name']),
    ['Bytes', 'Bytes', 'Uint', 'Uint', 'Boolean']);
  assert.deepEqual(paired.arguments.slice(0, 2).map(argument => argument.type.length), [32, 32]);
  assert.equal(paired.arguments[2].type.maxval, paired.arguments[3].type.maxval);
  assert.equal(paired.result, undefined);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const firstColor = Uint8Array.from({ length: 32 }, (_, index) => index + 1);
  const otherColor = Uint8Array.from({ length: 32 }, (_, index) => index + 33);
  const tokenFor = color => ({ tag: 'unshielded', raw: Buffer.from(color).toString('hex') });
  const tokenA = tokenFor(firstColor);
  const tokenB = tokenFor(otherColor);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const max = (1n << 128n) - 1n;
  const balance = 42n;
  const vectors = [
    { name: 'same color', secondColor: firstColor, firstAmount: 2n, secondAmount: 3n,
      secondEnabled: true, expected: [[tokenA, 5n]] },
    { name: 'different color', secondColor: otherColor, firstAmount: 2n, secondAmount: 3n,
      secondEnabled: true, expected: [[tokenA, 2n], [tokenB, 3n]] },
    { name: 'second disabled', secondColor: firstColor, firstAmount: 2n, secondAmount: 3n,
      secondEnabled: false, expected: [[tokenA, 2n]] },
  ];
  const normalize = entries => [...entries].map(([token, amount]) => [token.raw, amount.toString()])
    .sort(([left], [right]) => left.localeCompare(right));
  const rows = [];
  for (const vector of vectors) {
    const context = runtime.createCircuitContext({
      circuitId: 'pairedReceive',
      contractAddress: '09'.repeat(32),
      coinPublicKeyOrZswapState: wallet,
      contractState: currentContractState.data,
      privateState: null,
    });
    const vm = context.callContext.currentQueryContext;
    vm.block = { ...vm.block, balance: new Map([[tokenA, balance]]) };
    const { context: after } = await contract.circuits.pairedReceive(
      context, firstColor, vector.secondColor,
      vector.firstAmount, vector.secondAmount, vector.secondEnabled,
    );
    const effects = after.callContext.currentQueryContext.effects;
    assert.deepEqual(normalize(effects.unshieldedInputs), normalize(vector.expected));
    assert.deepEqual([...effects.unshieldedOutputs], []);
    assert.deepEqual([...effects.claimedUnshieldedSpends], []);
    rows.push({
      name: vector.name,
      firstColor: tokenA.raw,
      secondColor: tokenFor(vector.secondColor).raw,
      firstAmount: vector.firstAmount.toString(),
      secondAmount: vector.secondAmount.toString(),
      secondEnabled: vector.secondEnabled,
      inputEffects: normalize(effects.unshieldedInputs),
    });
  }
  const wideContext = runtime.createCircuitContext({
    circuitId: 'pairedReceive',
    contractAddress: '09'.repeat(32),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });
  await assert.rejects(() => contract.circuits.pairedReceive(
    wideContext, firstColor, firstColor, 1n << 64n, 3n, true,
  ), /failed to decode for built-in type u64/);
  const invalidContext = runtime.createCircuitContext({
    circuitId: 'pairedReceive',
    contractAddress: '09'.repeat(32),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });
  await assert.rejects(() => contract.circuits.pairedReceive(
    invalidContext, firstColor, firstColor, max + 1n, 3n, true,
  ));
  assert.deepEqual(invalidContext.callProofDataTrace, []);
  const wideColor = Uint8Array.from({ length: 32 }, () => 1);
  const distinctColor = Uint8Array.from({ length: 32 }, () => 2);
  const wideToken = tokenFor(wideColor);
  const distinctToken = tokenFor(distinctColor);
  const taggedEffects = entries => [...entries]
    .map(([token, amount]) => [token.tag, token.raw, amount.toString()])
    .sort((left, right) => left[1].localeCompare(right[1]));
  const newWideContext = () => runtime.createCircuitContext({
    circuitId: 'pairedReceive',
    contractAddress: '09'.repeat(32),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });
  const wideRows = [];
  for (const vector of [
    { name: 'full width with second disabled', secondColor: wideColor,
      secondAmount: 0n, secondEnabled: false, expected: [['unshielded', wideToken.raw, max.toString()]] },
    { name: 'full width with distinct second color', secondColor: distinctColor,
      secondAmount: 1n, secondEnabled: true,
      expected: [['unshielded', wideToken.raw, max.toString()],
        ['unshielded', distinctToken.raw, '1']] },
  ]) {
    const { context: after } = await contract.circuits.pairedReceive(
      newWideContext(), wideColor, vector.secondColor, max, vector.secondAmount,
      vector.secondEnabled,
    );
    const effects = after.callContext.currentQueryContext.effects;
    assert.deepEqual(taggedEffects(effects.unshieldedInputs), vector.expected);
    assert.deepEqual([...effects.unshieldedOutputs], []);
    assert.deepEqual([...effects.claimedUnshieldedSpends], []);
    wideRows.push({
      name: vector.name,
      firstColor: wideToken.raw,
      secondColor: tokenFor(vector.secondColor).raw,
      firstAmount: max.toString(),
      secondAmount: vector.secondAmount.toString(),
      secondEnabled: vector.secondEnabled,
      inputEffects: vector.expected,
    });
  }
  const rejectedContext = newWideContext();
  await assert.rejects(() => contract.circuits.pairedReceive(
    rejectedContext, wideColor, wideColor, max, 0n, true,
  ), /failed to decode for built-in type u64 after successful typecheck/);
  const rejectedEffects = rejectedContext.callContext.currentQueryContext.effects;
  assert.deepEqual(taggedEffects(rejectedEffects.unshieldedInputs), []);
  assert.deepEqual([...rejectedEffects.unshieldedOutputs], []);
  assert.deepEqual([...rejectedEffects.claimedUnshieldedSpends], []);
  const { context: recovered } = await contract.circuits.pairedReceive(
    rejectedContext, wideColor, distinctColor, max, 1n, true,
  );
  const recoveredEffects = recovered.callContext.currentQueryContext.effects;
  assert.deepEqual(taggedEffects(recoveredEffects.unshieldedInputs), wideRows[1].inputEffects);
  assert.deepEqual([...recoveredEffects.unshieldedOutputs], []);
  assert.deepEqual([...recoveredEffects.claimedUnshieldedSpends], []);
  console.log(JSON.stringify({ compiler, runtime: runtime.versionString, rows, wideRows,
    rejectedSameColorZero: {
      firstColor: wideToken.raw,
      secondColor: wideToken.raw,
      firstAmount: max.toString(),
      secondAmount: '0',
      secondEnabled: true,
      error: 'failed to decode for built-in type u64 after successful typecheck',
      inputEffectsAfterRejection: [],
      recoveredInputEffects: wideRows[1].inputEffects,
    },
    rejected: ['wide first amount 2^64 at the u64 ledger accumulation boundary',
      'noncanonical UInt128 amount 2^128'] }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
