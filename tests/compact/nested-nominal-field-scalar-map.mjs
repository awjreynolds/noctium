import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { lstatSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/nested-nominal-field-scalar-map.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'nested-nominal-field-scalar-map-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/NestedNominalFieldScalarMap.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { createCircuitContext, createConstructorContext, dummyContractAddress } = await import(
    pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href,
  );
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
  assert.equal(ledger(currentContractState.data).holdings.size(), 0n);

  const { result, context } = await contract.circuits.writeHolding(createCircuitContext({
    circuitId: 'writeHolding', contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data, privateState: null,
  }), true, 11n, 29n, 73n);
  assert.deepEqual(result, [73n, true]);
  const holdings = ledger(context.callContext.currentQueryContext.state).holdings;
  assert.equal(holdings.size(), 1n);
  assert.equal(holdings.member(11n), true);
  assert.equal(holdings.lookup(11n).size(), 0n);
  assert.equal(holdings.lookup(11n).member(29n), false);

  const validSource = readFileSync(source, 'utf8');
  const rejectedCases = [
    ['wrong-outer-key-alias',
      'export circuit invalidOuter(owner: AssetId): [Field] {\n' +
      '  return [holdings.lookup(disclose(owner)).lookup(disclose(0 as AssetId))];\n}',
      /expected first argument of lookup to have type OwnerId but received AssetId/],
    ['wrong-inner-key-alias',
      'export circuit invalidInner(owner: OwnerId, asset: OtherId): Field {\n' +
      '  return holdings.lookup(disclose(owner)).lookup(disclose(asset));\n}',
      /expected first argument of lookup to have type AssetId but received OtherId/],
  ];
  for (const [name, circuit, diagnostic] of rejectedCases) {
    const wrongSource = join(scratch, `${name}.compact`);
    const rejectedOutput = join(scratch, name);
    writeFileSync(wrongSource, validSource + `\n${circuit}\n`);
    const rejected = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', wrongSource, rejectedOutput], { encoding: 'utf8' });
    assert.notEqual(rejected.status, 0, `${name} unexpectedly compiled`);
    assert.match(rejected.stderr + rejected.stdout, diagnostic, name);
    assert.equal(lstatSync(join(rejectedOutput, 'contract/index.js'), { throwIfNoEntry: false }),
      undefined, `${name} unexpectedly emitted contract/index.js`);
  }

  console.log(JSON.stringify({
    fixture: 'NestedNominalFieldScalarMap', compact: compilerVersion, runtime: runtimePackage.version,
    inputs: { owner: '11', asset: '29', amount: '73', enabled: true },
    outputs: { stored: result[0].toString(), exists: result[1] },
    retainedOwners: holdings.size().toString(), innerEntries: holdings.lookup(11n).size().toString(),
    wrongOuterAliasRejected: true, wrongInnerAliasRejected: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
