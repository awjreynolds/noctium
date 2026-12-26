import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/named-proof-unit.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const runtimeDirectory = resolve(runtimePath);
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/,
  `expected pinned Compact 0.38.0 compiler, got ${version}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const generated = mkdtempSync(join(experiments, '437-named-proof-unit-'));

try {
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(projectRoot, 'tests/compact/NamedProofUnit.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtimeUrl = pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href;
  const contractUrl = pathToFileURL(join(generated, 'contract/index.js')).href;
  const { createCircuitContext, createConstructorContext, dummyContractAddress } = await import(runtimeUrl);
  const { Contract } = await import(contractUrl);
  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(createConstructorContext(null, walletKey));
  const context = (circuitId) => createCircuitContext({
    circuitId,
    contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: currentContractState.data,
    privateState: null,
  });

  const success = await contract.circuits.checkGate(context('checkGate'), true);
  assert.deepEqual(success.result, []);
  let failureMessage;
  await assert.rejects(async () => contract.circuits.checkGate(context('checkGate'), false), (error) => {
    failureMessage = error.message;
    assert.match(failureMessage, /gate denied/);
    return true;
  });
  const nestedGate = (enabled, allowed, secondAllowed) =>
    contract.circuits.checkNestedGate(context('checkNestedGate'), enabled, allowed, secondAllowed);
  assert.equal((await nestedGate(false, false, false)).result, 9n);
  assert.equal((await nestedGate(true, true, true)).result, 7n);
  await assert.rejects(async () => nestedGate(true, false, true), (error) => {
    assert.match(error.message, /first gate denied/);
    return true;
  });
  await assert.rejects(async () => nestedGate(true, true, false), (error) => {
    assert.match(error.message, /second gate denied/);
    return true;
  });

  const conditionalUnit = (choice, first, second) =>
    contract.circuits.checkConditionalUnit(context('checkConditionalUnit'), choice, first, second);
  assert.equal((await conditionalUnit(true, true, false)).result, 7n);
  assert.equal((await conditionalUnit(false, false, true)).result, 7n);
  await assert.rejects(conditionalUnit(true, false, true), (error) => {
    assert.match(error.message, /positive arm denied/);
    return true;
  });
  await assert.rejects(conditionalUnit(false, true, false), (error) => {
    assert.match(error.message, /negative arm denied/);
    return true;
  });

  const unitHelperArgument = (allowed) =>
    contract.circuits.checkUnitHelperArgument(context('checkUnitHelperArgument'), allowed);
  assert.equal((await unitHelperArgument(true)).result, 11n);
  await assert.rejects(unitHelperArgument(false), (error) => {
    assert.match(error.message, /helper argument denied/);
    return true;
  });

  const nestedUnitTuple = (first, second) =>
    contract.circuits.checkNestedUnitTuple(context('checkNestedUnitTuple'), first, second);
  assert.equal((await nestedUnitTuple(true, true)).result, 7n);
  for (const [first, second, message] of [
    [false, true, /outer tuple denied/],
    [true, false, /inner tuple denied/],
    [false, false, /outer tuple denied/],
  ]) {
    await assert.rejects(async () => nestedUnitTuple(first, second), message);
  }

  console.log(JSON.stringify({ success: success.result, failure: failureMessage }));
} finally {
  rmSync(generated, { recursive: true, force: true });
}
