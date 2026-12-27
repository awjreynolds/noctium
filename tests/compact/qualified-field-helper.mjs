import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/qualified-field-helper.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const compact = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compact, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const testDirectory = dirname(fileURLToPath(import.meta.url));
const source = join(testDirectory, 'QualifiedFieldHelper.compact');
const experiments = resolve(testDirectory, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'qualified-field-helper-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const { createCircuitContext, createConstructorContext, dummyContractAddress } =
    await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
  const context = circuitId => createCircuitContext({
    circuitId,
    contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });

  const amount = 23n;
  const cases = [];
  for (const [units, expected] of [[0n, 23n], [255n, 278n]]) {
    const { result } = await contract.circuits.compare(context('compare'), units, amount);
    const transparent = await contract.circuits.compareTransparent(context('compareTransparent'), units, amount);
    assert.equal(result, expected);
    assert.equal(transparent.result, result);
    cases.push({ units: units.toString(), amount: amount.toString(), result: result.toString() });
  }

  for (const name of ['compare', 'compareTransparent']) {
    await assert.rejects(
      async () => contract.circuits[name](context(name), 256n, amount),
      /argument 1.*expected value of type Uint<.*received 256n/,
    );
  }

  const wrongNominalSource = join(scratch, 'WrongNominalFieldHelper.compact');
  writeFileSync(wrongNominalSource, `${readFileSync(source, 'utf8')}
export pure circuit wrongNominal(units: Uint<8>, amount: OtherQualifiedAmount): QualifiedAmount {
  return addUnits(units, amount);
}
`);
  const wrongNominal = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', wrongNominalSource, join(scratch, 'wrong-nominal')], { encoding: 'utf8' });
  assert.notEqual(wrongNominal.status, 0);
  assert.match(wrongNominal.stderr,
    /no compatible function named addUnits[\s\S]*\(Uint<8>, OtherQualifiedAmount\)[\s\S]*\(Uint<8>, QualifiedAmount\)/);

  console.log(JSON.stringify({
    compact,
    runtime: runtimePackage.version,
    cases,
    wrongNominal: { nominal: 'rejected', transparent: 'accepted' },
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
