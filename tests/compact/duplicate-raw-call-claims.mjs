import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/duplicate-raw-call-claims.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '2003-duplicate-raw-call-claims-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk',
    join(root, 'tests/compact/DuplicateRawCallClaims.compact'), generated]);
  const link = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(link), { recursive: true });
  symlinkSync(runtimeDirectory, link, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const module = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const wallet = '00'.repeat(32);
  const callerAddress = '33'.repeat(32);
  const target = '11'.repeat(32);
  const selector = '22'.repeat(32);
  const targetValue = { bytes: Uint8Array.from(Buffer.from(target, 'hex')) };
  const selectorValue = Uint8Array.from(Buffer.from(selector, 'hex'));
  const contract = new module.Contract({});
  const initial = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const stateBytes = (data) => {
    const snapshot = new runtime.ContractState();
    snapshot.data = data;
    return snapshot.serialize();
  };
  const initialStateBytes = stateBytes(initial.currentContractState.data);
  const contextFor = () => runtime.createCircuitContext({
    circuitId: 'duplicate', contractAddress: callerAddress,
    coinPublicKeyOrZswapState: wallet,
    contractState: initial.currentContractState.data,
    privateState: null, parentBlockHash: '00'.repeat(32),
  });
  const cases = [];
  for (const [firstEnabled, secondEnabled] of [
    [true, true], [true, false], [false, true], [false, false],
  ]) {
    const { context } = await contract.circuits.duplicate(contextFor(),
      targetValue, selectorValue, firstEnabled, secondEnabled);
    const queryContext = context.callContext.currentQueryContext;
    const claims = [...queryContext.effects.claimedContractCalls]
      .sort((left, right) => Number(left[0] - right[0]));
    const expectedCount = Number(firstEnabled) + Number(secondEnabled);
    assert.equal(claims.length, expectedCount);
    assert.deepEqual(claims.map(claim => claim[0]),
      expectedCount === 2 ? [0n, 1n] : expectedCount === 1 ? [0n] : []);
    for (const claim of claims) {
      assert.equal(claim[1], target);
      assert.equal(claim[2], selector);
      assert.deepEqual([...claim[3]], [68]);
    }
    assert.deepEqual(stateBytes(queryContext.state), initialStateBytes);
    assert.deepEqual(Object.keys(context.contractStates), []);
    cases.push({
      firstEnabled, secondEnabled,
      claims: claims.map(([sequence, address, entryHash, commitment]) => ({
        sequence: sequence.toString(), target: address, selector: entryHash,
        commitment: Buffer.from(commitment).toString('hex'),
      })),
    });
  }
  assert.deepEqual(cases[0].claims[0], { ...cases[0].claims[1], sequence: '0' });
  assert.deepEqual(cases[1].claims, cases[2].claims);
  await assert.rejects(
    contract.circuits.duplicate(contextFor(), targetValue,
      selectorValue.subarray(0, 31), true, true),
    /type error: duplicate argument 2 .*expected value of type Bytes<32>/,
  );
  console.log(JSON.stringify({ compiler, runtime: runtime.versionString,
    callerAddress, target, selector, cases, badSelector: 'typed rejection' }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
