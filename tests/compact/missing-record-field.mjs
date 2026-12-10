import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { isAbsolute, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const [compactBinary, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactBinary && runtimeDirectory && isAbsolute(compactBinary) && isAbsolute(runtimeDirectory),
  'usage: node tests/compact/missing-record-field.mjs <absolute-compactc.bin> <absolute-compact-runtime-package>');

const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const hashFile = path => sha256(readFileSync(path));
const toolSha256 = {
  compactBinary: hashFile(compactBinary),
  runtimePackage: hashFile(join(runtimeDirectory, 'package.json')),
  runtimeEntry: hashFile(join(runtimeDirectory, 'dist/index.js')),
};
assert.deepEqual(toolSha256, {
  compactBinary: '7163339074b2c2fb499711f101b2d00688b604b44962d25de7868513b22bdd48',
  runtimePackage: 'f4d286ae68ad1d88b631db52f4c78b390a4e3c8732722be2f79e224c0183525c',
  runtimeEntry: 'f59514c653cc7f267b44e898a11aa0f81f7fbc7418011cb3513ae4b7119ca10f',
}, 'Compact compiler or Runtime input digest differs');
const compactVersion = execFileSync(compactBinary, ['--version'], { encoding: 'utf8' }).trim();
assert.equal(compactVersion, '0.36.1 (7fa3a117c 2026-11-11)');
const runtime = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtime.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtime.version, '0.21.0');

const root = fileURLToPath(new URL('../../', import.meta.url));
const leanVersion = execFileSync('lake', ['env', 'lean', '--version'], {
  cwd: root, encoding: 'utf8',
}).trim();
assert.match(leanVersion, /^Lean \(version 4\.35\.0,/);

const fixtures = {
  compact: 'tests/compact/UnknownRecordField.compact',
  noctium: 'tests/UnknownRecordField.lean',
};
const profile = 'profiles/midnight-ledger-9-zkir-3.2.1-target.json';
const compactSource = readFileSync(join(root, fixtures.compact), 'utf8');
const leanSource = readFileSync(join(root, fixtures.noctium), 'utf8');
function replaceExactly(source, oldText, newText) {
  assert.equal(source.split(oldText).length, 2, `expected one occurrence of ${oldText}`);
  return source.replace(oldText, newText);
}

const omittedCompact = replaceExactly(compactSource, '    c: marker,\n', '');
const omittedLean = replaceExactly(leanSource, '    b := true,\n    c := add(seed, 3)\n', '    b := true\n');
const variants = {
  omitted: { compact: omittedCompact, noctium: omittedLean },
  shifted: {
    compact: replaceExactly(omittedCompact, '  return disclose(Reading {', '\n  return disclose(Reading {'),
    noctium: replaceExactly(omittedLean, '  let reading := record(Payload readingWire, {',
      '\n  let reading := record(Payload readingWire, {'),
  },
};

const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '2325-missing-record-field-'));
function compile(kind, label, generatedSource) {
  const directory = join(scratch, `${kind}-${label}`);
  mkdirSync(directory);
  const output = join(directory, 'out');
  const compact = kind === 'compact';
  let source = fixtures[kind];
  if (generatedSource !== undefined) {
    source = join(directory, compact ? 'UnknownRecordField.compact' : 'UnknownRecordField.lean');
    writeFileSync(source, generatedSource);
  }
  const [command, args] = compact
    ? [compactBinary, ['--skip-zk', source, output]]
    : ['lake', ['env', 'lean', '--run', 'NoctiumMain.lean', 'compile', source,
      '--target', profile, '--emit', 'ledger', '--emit', 'witness', '--output', output]];
  const result = spawnSync(command, args, { cwd: root, encoding: 'utf8' });
  assert.ifError(result.error);
  return { status: result.status, output, diagnostics: result.stdout + result.stderr };
}

function accept(kind, artifacts) {
  const result = compile(kind, 'complete');
  assert.equal(result.status, 0, result.diagnostics);
  return Object.fromEntries(artifacts.map(path => [path, hashFile(join(result.output, path))]));
}

function reject(kind, label, source, expectedSpan) {
  const result = compile(kind, label, source);
  assert.ok(result.status > 0, `${kind} ${label} unexpectedly compiled or exited without a status`);
  assert.equal(existsSync(result.output), false, `${kind} ${label} created an output directory`);
  const compact = kind === 'compact';
  const first = compact
    ? result.diagnostics.match(/^(?:Exception|Error|Warning)\b[^\r\n]*(?:\r?\n[ \t]+[^\r\n]*)*/m)?.[0]
    : result.diagnostics.split('\n').find(line => line.includes(': error:'));
  const match = compact
    ? first?.match(/^Exception: (?:.*\/)?UnknownRecordField\.compact line (\d+) char (\d+):\s+(value for element c is missing\b[\s\S]*)$/)
    : first?.match(/UnknownRecordField\.lean:(\d+):(\d+): error: (missing record field 'c')$/);
  assert.ok(match, result.diagnostics);
  const span = { line: Number(match[1]), column: Number(match[2]) };
  assert.deepEqual(span, expectedSpan, result.diagnostics);
  return {
    firstDiagnostic: match[3].replace(/\s+/g, ' '),
    span,
    exitCode: result.status,
    executableArtifactsAbsent: true,
    sourceSha256: sha256(source),
  };
}

try {
  const acceptedArtifactSha256 = {
    compact: accept('compact', ['contract/index.js', 'compiler/contract-info.json']),
    noctium: accept('noctium', ['noctium.json', 'UnknownRecordField.inspect.impact.json',
      'UnknownRecordField.inspect.zkir', 'UnknownRecordField.inspect.witness.json',
      'UnknownRecordField.inspect.witness.control.json']),
  };
  const observed = {
    omitted: {
      compact: reject('compact', 'omitted', variants.omitted.compact, { line: 14, column: 19 }),
      noctium: reject('noctium', 'omitted', variants.omitted.noctium, { line: 27, column: 17 }),
    },
    shifted: {
      compact: reject('compact', 'shifted', variants.shifted.compact, { line: 15, column: 19 }),
      noctium: reject('noctium', 'shifted', variants.shifted.noctium, { line: 28, column: 17 }),
    },
  };
  const inputs = [...Object.values(fixtures), profile, 'tests/compact/missing-record-field.mjs'];
  console.log(JSON.stringify({
    versions: { compact: compactVersion, runtime: runtime.version, lean: '4.35.0', ledger: '9.1.0.1', zkir: '3.2.1' },
    toolSha256,
    sourceSha256: Object.fromEntries(inputs.map(path => [path, hashFile(join(root, path))])),
    acceptedArtifactSha256,
    observed,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
