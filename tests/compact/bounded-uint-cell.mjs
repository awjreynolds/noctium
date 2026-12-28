import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import {
  existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync,
} from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { refused } from '../refused.mjs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/bounded-uint-cell.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimePath);
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
assert.equal(JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8')).version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'bounded-uint-cell-'));

function narrowCell(source, original, replacement, filename) {
  const sourceText = readFileSync(source, 'utf8');
  assert.equal(sourceText.split(original).length, 2, 'expected one Cell declaration to narrow');
  const variant = join(scratch, filename);
  writeFileSync(variant, sourceText.replace(original, replacement));
  return variant;
}

try {
  const compactSource = join(root, 'tests/compact/BoundedUintCell.compact');
  const generated = join(scratch, 'compact');
  const compactCompile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', compactSource, generated], { encoding: 'utf8' });
  assert.ifError(compactCompile.error);
  assert.equal(compactCompile.status, 0, compactCompile.stderr || compactCompile.stdout);

  const contractInfo = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  const byteType = { 'type-name': 'Uint', maxval: 255 };
  const sumType = { 'type-name': 'Uint', maxval: 510 };
  assert.deepEqual(contractInfo.ledger.map(({ name, storage, type }) => ({ name, storage, type })),
    [{ name: 'total', storage: 'Cell', type: sumType }]);
  const store = contractInfo.circuits.find(({ name }) => name === 'storeSum');
  const read = contractInfo.circuits.find(({ name }) => name === 'readSum');
  assert.deepEqual(store.arguments.map(({ type }) => type), [byteType, byteType]);
  assert.deepEqual(store['result-type'], sumType);
  assert.deepEqual(read['result-type'], sumType);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet),
  );
  const context = (circuitId, contractState) => runtime.createCircuitContext({
    circuitId, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState, privateState: null,
  });
  const stateBytes = state => {
    const snapshot = new runtime.ContractState();
    snapshot.data = state;
    return Buffer.from(snapshot.serialize());
  };
  assert.equal(ledger(currentContractState.data).total, 0n);
  const beforeStore = stateBytes(currentContractState.data);
  const stored = await contract.circuits.storeSum(context('storeSum', currentContractState.data), 255n, 255n);
  const updated = stored.context.callContext.currentQueryContext.state;
  assert.notDeepEqual(stateBytes(updated), beforeStore, 'valid store must change ledger bytes');
  const readBack = await contract.circuits.readSum(context('readSum', updated));
  assert.equal(stored.result, 510n);
  assert.equal(ledger(updated).total, 510n);
  assert.equal(readBack.result, 510n);

  for (const [argument, left, right] of [[1, 256n, 255n], [2, 255n, 256n]]) {
    const before = stateBytes(updated);
    const submitted = context('storeSum', updated);
    const diagnostic = new RegExp(
      `type error: storeSum argument ${argument} .*expected value of type Uint<0\\.\\.256> but received 256n`,
    );
    await assert.rejects(async () => contract.circuits.storeSum(submitted, left, right), diagnostic);
    assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), before,
      `rejected argument ${argument} changed the submitted query state`);
    assert.deepEqual(stateBytes(updated), before, `rejected argument ${argument} changed the predecessor state`);
  }

  const narrowCompact = narrowCell(compactSource, 'ledger total: Uint<0..511>',
    'ledger total: Uint<0..510>', 'NarrowedBoundedUintCell.compact');
  const rejectCompactPath = join(scratch, 'rejected-compact');
  const rejectCompact = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', narrowCompact, rejectCompactPath],
    { encoding: 'utf8' });
  assert.ifError(rejectCompact.error);
  const compactDiagnostic = rejectCompact.stderr + rejectCompact.stdout;
  assert.equal(rejectCompact.status, 255, compactDiagnostic);
  assert.match(compactDiagnostic, /^Exception: NarrowedBoundedUintCell\.compact line 8 char 9:\s+expected right-hand side of = to have type Uint<0\.\.510> but received Uint<0\.\.511>\s*$/);
  assert.equal(existsSync(rejectCompactPath), false);

  const leanSource = join(root, 'tests/BoundedUintCell.lean');
  const narrowLean = narrowCell(leanSource, 'cell total : UIntRange 511',
    'cell total : UIntRange 510', 'NarrowedBoundedUintCell.lean');
  const rejectLeanPath = join(scratch, 'rejected-native');
  const rejectLean = spawnSync('lake', ['env', 'lean', '--run', 'NoctiumMain.lean', 'compile', narrowLean,
    '--target', 'profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json',
    '--emit', 'ledger', '--output', rejectLeanPath], { cwd: root, encoding: 'utf8' });
  assert.ifError(rejectLean.error);
  const leanDiagnostic = rejectLean.stdout + rejectLean.stderr;
  refused(rejectLean, narrowLean);
  assert.ok(leanDiagnostic.includes(
    narrowLean + ':17:19: error: Noctium expression type mismatch; use an explicit narrowing cast',
  ), leanDiagnostic);
  assert.equal(existsSync(rejectLeanPath), false);

  console.log('Compact ' + version + ' returned and retained 510 for 255 + 255');
  process.stdout.write(compactDiagnostic);
  process.stdout.write(leanDiagnostic);
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
