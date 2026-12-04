import assert from 'node:assert/strict';
import {execFileSync, spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [compactc, runtimePath, nativePath, receiptPath, mode] = process.argv.slice(2);
assert.ok(compactc && runtimePath && nativePath && receiptPath && ['--write', '--verify'].includes(mode),
  'usage: node tests/compact/curve25519-typed-admission.mjs <compactc-0.36.1> <runtime-0.21.0> <fresh-native-dir> <receipt.json> <--write|--verify>');
const compiler = execFileSync(compactc, ['--version', '--verbose'], {encoding: 'utf8'}).trim();
assert.match(compiler, /^release:\s+0\.36\.1$/m);
assert.match(compiler, /^commit-hash:\s+7fa3a117c5e7efe9d2c51da04263e5f0b3509144$/m);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/GenericForeignCurveModule.compact');
const leanSource = join(root, 'tests/modules/ForeignCurveGenericIdentity.lean');
const sha256 = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const scratchRoot = join(root, 'build/experiments');
mkdirSync(scratchRoot, {recursive: true});
const scratch = mkdtempSync(join(scratchRoot, '2166-curve25519-typed-admission-'));
try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--skip-zk', source, generated], {encoding: 'utf8'});
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const manifest = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  assert.equal(manifest['compiler-version'], '0.36.1');
  assert.equal(manifest['compiler-commit'], '7fa3a117c5e7efe9d2c51da04263e5f0b3509144');
  for (const [name, type] of [
    ['curve25519PointIdentity', 'Curve25519Point'],
    ['curve25519BaseIdentity', 'Curve25519Base'],
    ['curve25519ScalarIdentity', 'Curve25519Scalar'],
  ]) {
    const circuit = manifest.circuits.find(entry => entry.name === name);
    assert.ok(circuit, `missing ${name}`);
    assert.equal(circuit.arguments[0].type['type-name'], type);
    assert.equal(circuit['result-type']['type-name'], type);
  }
  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const {pureCircuits} = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const p = (1n << 255n) - 19n;
  const q = (1n << 252n) + 27742317777372353535851937790883648493n;
  const generator = runtime.curve25519MulGenerator(1n);
  const expectedGenerator = {
    x: 15112221349535400772501151409588531511454012693041857206046113283949847762202n,
    y: 46316835694926478169428394003475163141307993866256225615783033603165251855960n,
  };
  assert.deepEqual(generator, expectedGenerator);
  const encode = value => typeof value === 'bigint' ? value.toString()
    : {x: value.x.toString(), y: value.y.toString()};
  const cases = [];
  for (const [name, type, label, input, admit] of [
    ['curve25519PointIdentity', 'Curve25519Point', 'generator', generator, true],
    ['curve25519PointIdentity', 'Curve25519Point', 'orderTwo', {x: 0n, y: p - 1n}, false],
    ['curve25519BaseIdentity', 'Curve25519Base', 'five', 5n, true],
    ['curve25519BaseIdentity', 'Curve25519Base', 'modulus', p, false],
    ['curve25519ScalarIdentity', 'Curve25519Scalar', 'six', 6n, true],
    ['curve25519ScalarIdentity', 'Curve25519Scalar', 'modulus', q, false],
  ]) {
    if (admit) {
      const result = pureCircuits[name](input);
      assert.deepEqual(result, input);
      cases.push({name, type, label, input: encode(input), stage: 'returned', result: encode(result)});
    } else {
      let rejection;
      try { pureCircuits[name](input); } catch (error) { rejection = error; }
      assert.ok(rejection, `${name} admitted ${label}`);
      assert.equal(rejection.name, 'CompactError');
      assert.match(rejection.message, new RegExp(`^type error: ${name} argument 1 at GenericForeignCurveModule\\.compact`));
      cases.push({name, type, label, input: encode(input), stage: 'typed argument admission',
        error: rejection.message});
    }
  }
  const native = resolve(nativePath);
  const artifacts = {};
  for (const name of ['curve25519PointIdentity', 'curve25519BaseIdentity', 'curve25519ScalarIdentity']) {
    const stem = `ForeignCurveGenericIdentity.${name}`;
    for (const extension of ['impact.json', 'zkir']) {
      const filename = `${stem}.${extension}`;
      artifacts[filename] = sha256(join(native, filename));
    }
  }
  const receipt = {
    fixture: 'ForeignCurveGenericIdentity',
    compactCompiler: '0.36.1',
    compactCommit: '7fa3a117c5e7efe9d2c51da04263e5f0b3509144',
    compactRuntime: runtimePackage.version,
    target: 'midnight-ledger-9-zkir-3.2.1',
    sourceSha256: {
      'tests/compact/GenericForeignCurveModule.compact': sha256(source),
      'tests/modules/ForeignCurveGenericIdentity.lean': sha256(leanSource),
    },
    artifactsSha256: artifacts,
    modulus: {base: p.toString(), scalar: q.toString()},
    orderTwoCompressed: `ec${'ff'.repeat(30)}7f`,
    cases,
    replay: [
      'set -euo pipefail',
      'mkdir -p "$PWD/build/experiments"',
      'scratch=$(mktemp -d "$PWD/build/experiments/2166-typed-admission-XXXXXX")',
      'trap \'rm -rf -- "$scratch"\' EXIT',
      'lake build Noctium.Cli Noctium.Compiler Noctium.Frontend',
      'lake env lean --run NoctiumMain.lean compile tests/modules/ForeignCurveGenericIdentity.lean --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger --output "$scratch/native"',
      'node tests/compact/curve25519-typed-admission.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" "$scratch/native" runtime/tests/fixtures/curve25519-typed-admission/receipt.json --verify',
      'NOCTIUM_CURVE25519_TYPED_ADMISSION_DIR="$scratch/native" cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline --no-default-features --features zkir-321 --test curve25519_typed_admission -- --ignored --nocapture',
      'python3 scripts/check-compact-capability-register.py',
    ],
    retestTrigger: 'Rerun all three direct typed entrypoints when either host changes point subgroup admission, field canonical admission, or artifact binding; retain both outcomes if they diverge.',
  };
  if (mode === '--verify') {
    assert.deepEqual(JSON.parse(readFileSync(receiptPath, 'utf8')), receipt,
      'recorded Compact result or source/artifact pin differs from fresh replay');
  } else {
    writeFileSync(receiptPath, `${JSON.stringify(receipt, null, 2)}\n`);
  }
  console.log(JSON.stringify({receipt: receiptPath, cases: cases.map(({name, label, stage}) => ({name, label, stage}))}));
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
