import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { refused } from '../refused.mjs';

const [compactc, runtimePath, noctium] = process.argv.slice(2);
assert.ok(compactc && runtimePath && noctium,
  'usage: node tests/compact/fixed-byte-index-diagnostic.mjs <compactc-0.38.0> <compact-runtime-0.23.0> <noctium>');
const compactVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compactVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const noctiumBinary = resolve(noctium);
const runtimeVersion = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8')).version;
assert.equal(runtimeVersion, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const leanVersionOutput = execFileSync('lake', ['env', 'lean', '--version'], { cwd: root, encoding: 'utf8' }).trim();
assert.match(leanVersionOutput, /version 4\.35\.0/);
const leanVersion = '4.35.0';
const compactSource = readFileSync(join(root, 'tests/compact/FixedByteIndexDiagnostic.compact'), 'utf8');
const leanSource = readFileSync(join(root, 'tests/FixedByteIndexDiagnostic.lean'), 'utf8');
const profile = join(root, 'profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json');
const leanEnv = { ...process.env, LEAN_PATH: resolve(dirname(noctiumBinary), '../lib/lean') };
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'fixed-byte-index-diagnostic-'));

function compile(kind, label, source) {
  const dir = join(scratch, `${kind}-${label}`);
  mkdirSync(dir);
  const name = kind === 'compact' ? 'FixedByteIndexDiagnostic.compact' : 'FixedByteIndexDiagnostic.lean';
  writeFileSync(join(dir, name), source);
  const command = kind === 'compact'
    ? [compactc, ['--feature-ledger-10', '--skip-zk', name, 'output']]
    : [noctiumBinary, ['compile', name, '--target', profile, '--emit', 'ledger', '--output', 'output']];
  const result = spawnSync(command[0], command[1], {
    cwd: dir, env: kind === 'lean' ? leanEnv : process.env, encoding: 'utf8',
  });
  assert.ifError(result.error);
  return {
    dir, output: join(dir, 'output'),
    status: result.status, stdout: result.stdout, stderr: result.stderr,
    command: kind === 'compact'
      ? 'compactc --feature-ledger-10 --skip-zk FixedByteIndexDiagnostic.compact output'
      : 'noctium compile FixedByteIndexDiagnostic.lean --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --emit ledger --output output',
  };
}

function reject(kind, label, source, expectedLine) {
  const result = compile(kind, label, source);
  if (kind === 'compact') assert.equal(result.status, 255, `${kind} ${label} did not refuse index 3`);
  else refused(result, `${kind} ${label} did not refuse index 3`);
  assert.equal(existsSync(result.output), false, `${kind} ${label} published output`);
  const diagnostic = result.stdout + result.stderr;
  const span = kind === 'compact'
    ? diagnostic.match(/FixedByteIndexDiagnostic\.compact line (\d+) char (\d+):/)
    : diagnostic.match(/FixedByteIndexDiagnostic\.lean:(\d+):(\d+): error:/);
  assert.ok(span, diagnostic);
  assert.equal(Number(span[1]), expectedLine, diagnostic);
  const category = kind === 'compact'
    ? 'constant byte index outside declared Bytes width'
    : 'byteAt static bounds check';
  assert.match(diagnostic, kind === 'compact'
    ? /index|bound|range|length/i : /byte index must be less than the byte string length 3/);
  return {
    command: result.command, exitCode: result.status,
    category, span: { line: Number(span[1]), column: Number(span[2]) },
    diagnostic: diagnostic.trim(), outputDirectoryAbsent: true,
  };
}

try {
  const compactPositive = compile('compact', 'accepted', compactSource);
  assert.equal(compactPositive.status, 0, compactPositive.stderr || compactPositive.stdout);
  const leanPositive = compile('lean', 'accepted', leanSource);
  assert.equal(leanPositive.status, 0, leanPositive.stdout + leanPositive.stderr);
  const compactInfo = JSON.parse(readFileSync(join(compactPositive.output, 'compiler/contract-info.json'), 'utf8'));
  const selected = compactInfo.circuits.find(circuit => circuit.name === 'selected');
  assert.ok(selected);
  assert.deepEqual(selected.arguments.map(argument => argument.type), [{ 'type-name': 'Bytes', length: 3 }]);
  assert.deepEqual(selected['result-type'], { 'type-name': 'Uint', maxval: 255 });

  const manifest = JSON.parse(readFileSync(join(leanPositive.output, 'noctium.json'), 'utf8'));
  const nativePlan = JSON.parse(readFileSync(join(leanPositive.output,
    'FixedByteIndexDiagnostic.selected.impact.json'), 'utf8'));
  const nativeCircuit = nativePlan.circuit;
  assert.equal(nativeCircuit.name, 'fixedByteIndexDiagnostic');
  assert.deepEqual(nativeCircuit.inputs.map(input => input.type), ['Bytes<3>']);
  assert.deepEqual(nativeCircuit.outputs.map(output => output.type), ['UIntRange<256>']);
  assert.deepEqual(nativePlan.returns.map(output => output.type), ['UIntRange<256>']);
  assert.ok(existsSync(join(leanPositive.output, 'FixedByteIndexDiagnostic.selected.zkir')));

  const cargoArgs = ['test', '--locked', '--offline', '--manifest-path',
    join(root, 'runtime/Cargo.toml'),
    '--test', 'fixed_byte_index_diagnostic', '--no-run', '--message-format=json'];
  const nativeBuild = spawnSync('cargo', cargoArgs, { cwd: root, encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024 });
  assert.ifError(nativeBuild.error);
  assert.equal(nativeBuild.status, 0, nativeBuild.stderr || nativeBuild.stdout);
  const executables = nativeBuild.stdout.split('\n').filter(line => line.startsWith('{')).map(line => JSON.parse(line))
    .filter(message => message.reason === 'compiler-artifact'
      && message.target?.name === 'fixed_byte_index_diagnostic' && message.executable)
    .map(message => message.executable);
  assert.equal(executables.length, 1, nativeBuild.stdout);
  const nativeTest = spawnSync(executables[0],
    ['emitted_fixed_byte_index_returns_99', '--exact', '--ignored', '--nocapture'], {
      cwd: root, encoding: 'utf8',
      env: { ...process.env, NOCTIUM_FIXED_BYTE_INDEX_DIR: leanPositive.output },
    });
  assert.ifError(nativeTest.error);
  assert.equal(nativeTest.status, 0, nativeTest.stdout + nativeTest.stderr);
  assert.match(nativeTest.stdout, /test emitted_fixed_byte_index_returns_99 \.\.\. ok/);

  const runtimeLink = join(compactPositive.output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(compactPositive.output, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const context = runtime.createCircuitContext({
    circuitId: 'selected', contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data,
    privateState: null,
  });
  const compactResult = (await contract.circuits.selected(context, Uint8Array.of(0x11, 0x2a, 0x63))).result;
  assert.equal(compactResult, 99n);
  assert.match(leanSource, /\.bytes 3 \[0x11, 0x2a, 0x63\]/);
  assert.match(leanSource, /\.uint 255 99/);

  const compactInvalid = compactSource.replace('source[2]', 'source[3]');
  const leanInvalid = `${leanSource.replace('byteAt(source, 2)', 'byteAt(source, 3)')
    .split('\nprivate def fixedByteIndexContext')[0]}\n`;
  assert.notEqual(compactInvalid, compactSource);
  assert.notEqual(leanInvalid, leanSource);
  const original = {
    compact: reject('compact', 'original', compactInvalid, 5),
    noctium: reject('lean', 'original', leanInvalid, 8),
  };
  const shifted = {
    compact: reject('compact', 'shifted', compactInvalid.replace('  return source[3];', '\n  return source[3];'), 6),
    noctium: reject('lean', 'shifted', leanInvalid.replace('  output selected', '\n  output selected'), 9),
  };
  assert.equal(shifted.compact.span.line, original.compact.span.line + 1);
  assert.equal(shifted.noctium.span.line, original.noctium.span.line + 1);

  const evidence = {
    versions: { compact: compactVersion, runtime: runtimeVersion, lean: leanVersion,
      target: manifest.targetProfile.name, ledger: manifest.targetProfile.ledger,
      zkir: manifest.targetProfile.zkir },
    accepted: {
      compact: { command: compactPositive.command, argumentType: selected.arguments[0].type,
        resultType: selected['result-type'], result: compactResult.toString() },
      noctium: { command: leanPositive.command, inputType: nativeCircuit.inputs[0].type,
        outputType: nativeCircuit.outputs[0].type, result: 99,
        execution: 'Fresh emitted Impact/ZKIR relation prepared and checked by Rust runtime; public return result is 99',
        nativeCommand: 'cargo test --locked --offline --manifest-path runtime/Cargo.toml --test fixed_byte_index_diagnostic --no-run --message-format=json; run emitted test executable with --exact --ignored --nocapture' },
    },
    rejected: { original, shifted },
  };
  const expectedPath = join(root, 'tests/compact/FixedByteIndexDiagnostic.expected.json');
  if (process.env.RECORD_FIXED_BYTE_INDEX_DIAGNOSTIC === '1') {
    writeFileSync(expectedPath, `${JSON.stringify(evidence, null, 2)}\n`);
  }
  const expected = JSON.parse(readFileSync(expectedPath, 'utf8'));
  assert.deepEqual(evidence, expected);
  console.log(JSON.stringify(evidence, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
