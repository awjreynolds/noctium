import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { refused } from '../refused.mjs';

const [compactc, runtimePath, noctium] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/bounded-uint-arithmetic.mjs <compactc-0.38.0> <compact-runtime-0.23.0> [noctium]');
const runtimeDirectory = resolve(runtimePath);
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
assert.equal(JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8')).version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'uint-arithmetic-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/BoundedUintArithmetic.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);

  const contractInfo = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  const addViaHelperInfo = contractInfo.circuits.find(({ name }) => name === 'addViaHelper');
  assert.ok(addViaHelperInfo, 'emitted contract metadata must include addViaHelper');
  assert.deepEqual(addViaHelperInfo.arguments.map(({ type }) => type), [
    { 'type-name': 'Uint', maxval: 255 },
    { 'type-name': 'Uint', maxval: 255 },
  ]);
  assert.deepEqual(addViaHelperInfo['result-type'], { 'type-name': 'Uint', maxval: 510 });

  const sourceText = readFileSync(source, 'utf8');
  for (const [operation, acceptedBound, rejectedBound] of [['sum', 511, 510], ['product', 65026, 65025]]) {
    const type = `Uint<0..${acceptedBound}>`;
    assert.ok(sourceText.includes(type));
    const narrowerSource = join(scratch, `${operation}.compact`);
    writeFileSync(narrowerSource, sourceText.replace(type, `Uint<0..${rejectedBound}>`));
    const rejected = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', narrowerSource, join(scratch, operation)],
      { encoding: 'utf8' });
    assert.equal(rejected.status, 255, `Uint<0..${rejectedBound}> must reject the Uint<8> ${operation}`);
    assert.ok((rejected.stderr + rejected.stdout).includes(`actual return type ${type}`),
      rejected.stderr || rejected.stdout);
  }

  const narrowedHelperSourceText = sourceText.replace(
    'pure circuit acceptBoundedSum(value: Uint<0..511>): Uint<0..511>',
    'pure circuit acceptBoundedSum(value: Uint<0..510>): Uint<0..511>',
  );
  assert.notEqual(narrowedHelperSourceText, sourceText,
    'helper parameter narrowing must leave the declared return type unchanged');
  const narrowedHelperSource = join(scratch, 'narrowed-helper-parameter.compact');
  const narrowedHelperOutput = join(scratch, 'narrowed-helper-parameter');
  writeFileSync(narrowedHelperSource, narrowedHelperSourceText);
  const narrowedHelperCompile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', narrowedHelperSource,
    narrowedHelperOutput], { encoding: 'utf8' });
  const narrowedHelperDiagnostic = narrowedHelperCompile.stderr + narrowedHelperCompile.stdout;
  assert.equal(narrowedHelperCompile.status, 255,
    'Uint<0..510> helper parameter must reject the Uint<0..511> addition argument');
  assert.equal(existsSync(join(narrowedHelperOutput, 'contract/index.js')), false);
  assert.match(narrowedHelperDiagnostic,
    /^Exception: narrowed-helper-parameter\.compact line 42 char 10:\s+no compatible function named acceptBoundedSum is in scope at this call[\s\S]*supplied argument types:\s*\(Uint<0\.\.511>\)[\s\S]*declared argument types for function at line 33 char 1:\s*\(Uint<0\.\.510>\)/);

  for (const [fixture, diagnostic] of [
    ['BoundedUintDeclaredZeroTooNarrow.compact', /actual return type Uint<0\.\.511>.*declared return type Uint<8>/s],
    ['BoundedUintMaxAddBitRejected.compact', /resulting value might exceed largest representable Uint value/],
  ]) {
    const rejected = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', join(root, 'tests/compact', fixture),
      join(scratch, fixture.replace(/\.compact$/, ''))], { encoding: 'utf8' });
    assert.equal(rejected.status, 255, `${fixture} must be rejected`);
    assert.match(rejected.stderr + rejected.stdout, diagnostic);
  }

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet),
  );
  const context = (circuitId) => runtime.createCircuitContext({
    circuitId, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data,
    privateState: null,
  });

  assert.equal((await contract.circuits.add8(context('add8'), 255n, 255n)).result, 510n);
  assert.equal((await contract.circuits.multiply8(context('multiply8'), 255n, 255n)).result, 65_025n);
  assert.equal((await contract.circuits.subtract8(context('subtract8'), 255n, 1n)).result, 254n);
  assert.equal((await contract.circuits.subtract8(context('subtract8'), 255n, 0n)).result, 255n);
  await assert.rejects(contract.circuits.subtract8(context('subtract8'), 0n, 1n));

  assert.equal((await contract.circuits.addZeroLiteral(context('addZeroLiteral'), 255n)).result, 255n);
  assert.equal((await contract.circuits.addZeroRange(context('addZeroRange'), 255n, 0n)).result, 255n);
  const uint248Max = (1n << 248n) - 1n;
  const multiplyMaxByBit = async (bit) =>
    (await contract.circuits.multiplyMaxByBit(context('multiplyMaxByBit'), uint248Max, bit)).result;
  const maximumProduct = await multiplyMaxByBit(1n);
  const zeroProduct = await multiplyMaxByBit(0n);
  assert.equal(maximumProduct, uint248Max);
  assert.equal(zeroProduct, 0n);
  await assert.rejects(multiplyMaxByBit(2n),
    /multiplyMaxByBit argument 2.*expected value of type Uint<0\.\.2> but received 2n/);
  console.log(JSON.stringify({
    case: 'UINT-MAX-MUL-BIT',
    compact: version,
    runtime: runtime.versionString,
    value: uint248Max.toString(),
    results: [
      { bit: '1', result: maximumProduct.toString() },
      { bit: '0', result: zeroProduct.toString() },
    ],
    rejectedBit: '2',
  }));
  assert.equal((await contract.circuits.addMaxToZero(context('addMaxToZero'), uint248Max, 0n)).result,
    uint248Max);
  assert.equal((await contract.circuits.addSmall(context('addSmall'), 255n, 255n)).result, 510n);
  assert.equal((await contract.circuits.addViaHelper(context('addViaHelper'), 255n, 255n)).result, 510n);
  console.log(`Compact ${version} matched Uint bounds, helper argument rejection, and runtime addition cases`);

  if (noctium) {
    const fixture = readFileSync(join(root, 'tests/BoundedUintHelper.lean'), 'utf8');
    const guard = /^\/-- .* -\/\n#guard_msgs \(substring := true\) in\n/m;
    assert.equal(fixture.split(guard).length, 2, 'expected one guarded rejection');
    const leanSource = join(scratch, 'NarrowedHelperArgument.lean');
    const leanOutput = join(scratch, 'native-narrowed-helper');
    const compileNarrowedLean = (guardReplacement) => {
      writeFileSync(leanSource, fixture.replace(guard, guardReplacement));
      const compile = spawnSync(noctium, ['compile', leanSource,
        '--target', 'profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json',
        '--emit', 'ledger', '--output', leanOutput], { cwd: root, encoding: 'utf8' });
      assert.ifError(compile.error);
      refused(compile, leanSource);
      assert.equal(existsSync(leanOutput), false);
      return compile.stdout + compile.stderr;
    };
    const errorAt = (line) => `${leanSource}:${line}:0: error: :1:1: no compatible helper overload 'acceptBoundedSum'`;
    const diagnostic = compileNarrowedLean('\n\n');
    assert.equal(diagnostic.split('\n')[0], errorAt(58));

    // The same error at a neighboring line is outside the qualified location.
    const shifted = compileNarrowedLean('\n\n\n');
    const shiftedError = shifted.split('\n')[0];
    assert.notEqual(shiftedError, errorAt(58));
    assert.equal(shiftedError, errorAt(59));

    process.stdout.write(narrowedHelperDiagnostic);
    process.stdout.write(diagnostic);
  }
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
