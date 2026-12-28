import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { refused } from '../refused.mjs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/unknown-record-field.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compactVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.equal(compactVersion, '0.38.0 (d542da7d7 2026-12-18)');
const runtimePackage = JSON.parse(readFileSync(join(resolve(runtimePath), 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const profile = join(root, 'profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json');
const compactSource = readFileSync(join(root, 'tests/compact/UnknownRecordField.compact'), 'utf8');
const leanSource = readFileSync(join(root, 'tests/UnknownRecordField.lean'), 'utf8');
const replaceExactly = (source, oldText, newText) => {
  assert.equal(source.split(oldText).length - 1, 1, `expected one replacement for ${oldText}`);
  return source.replace(oldText, newText);
};
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const compactRejected = replaceExactly(compactSource,
  '    c: marker,\n', '    c: marker,\n    mistyped: 1,\n');
const leanRejected = replaceExactly(leanSource,
  '    c := add(seed, 3)\n', '    c := add(seed, 3),\n    mistyped := 1\n');
const variants = {
  original: { compact: compactRejected, lean: leanRejected, compactLine: 18, leanLine: 31 },
  shifted: {
    compact: replaceExactly(compactRejected,
      '  return disclose(Reading {', '\n  return disclose(Reading {'),
    lean: replaceExactly(leanRejected,
      '  let reading := record(Payload readingWire, {',
      '\n  let reading := record(Payload readingWire, {'),
    compactLine: 19,
    leanLine: 32,
  },
};

const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '2125-unknown-record-field-'));
function compile(kind, label, source) {
  const directory = join(scratch, `${kind}-${label}`);
  mkdirSync(directory);
  const name = kind === 'compact' ? 'UnknownRecordField.compact' : 'UnknownRecordField.lean';
  const sourcePath = label === 'accepted'
    ? kind === 'compact' ? `tests/compact/${name}` : `tests/${name}`
    : join(directory, name);
  const output = join(directory, 'out');
  if (label === 'accepted') assert.equal(readFileSync(join(root, sourcePath), 'utf8'), source);
  else writeFileSync(sourcePath, source);
  const command = kind === 'compact'
    ? [compactc, ['--feature-ledger-10', '--skip-zk', sourcePath, output]]
    : ['lake', ['env', 'lean', '--run', 'NoctiumMain.lean', 'compile', sourcePath,
      '--target', profile, '--emit', 'ledger', '--emit', 'witness', '--output', output]];
  const result = spawnSync(command[0], command[1], {
    cwd: root, encoding: 'utf8', maxBuffer: 16 * 1024 * 1024,
  });
  assert.ifError(result.error);
  return { ...result, output, diagnostic: result.stdout + result.stderr };
}
function firstCompactDiagnostic(diagnostic) {
  const first = diagnostic.match(/^(?:Exception|Error|Warning)\b[^\r\n]*(?:\r?\n[ \t]+[^\r\n]*)?/m)?.[0];
  return first?.match(/^Exception: (?:[^\r\n]*\/)?UnknownRecordField\.compact line (\d+) char (\d+):[ \t]*(?:\r?\n[ \t]+)?value for unrecognized field named mistyped\b/);
}
function reject(kind, label, source, expectedLine, expectedColumn) {
  const result = compile(kind, label, source);
  if (kind === 'compact') assert.equal(result.status, 255, `${kind} ${label} did not refuse the field`);
  else refused(result, `${kind} ${label} did not refuse the field`);
  assert.equal(existsSync(result.output), false, `${kind} ${label} published output`);
  const first = kind === 'compact'
    ? firstCompactDiagnostic(result.diagnostic)
    : result.diagnostic.match(/UnknownRecordField\.lean:(\d+):(\d+): error: unknown record field 'mistyped'/);
  assert.ok(first, result.diagnostic);
  assert.equal(Number(first[1]), expectedLine, result.diagnostic);
  assert.equal(Number(first[2]), expectedColumn, result.diagnostic);
  if (kind === 'lean') {
    const firstError = result.diagnostic.split('\n').find(line => line.includes(': error:'));
    assert.match(firstError, /unknown record field 'mistyped'/);
  }
  return {
    category: kind === 'compact' ? 'unrecognized field' : 'unknown record field',
    span: { line: Number(first[1]), column: Number(first[2]) },
    exitCode: result.status,
    executableArtifactsAbsent: true,
  };
}

try {
  const acceptedCompact = compile('compact', 'accepted', compactSource);
  assert.equal(acceptedCompact.status, 0, acceptedCompact.diagnostic);
  const compactArtifacts = ['contract/index.js', 'compiler/contract-info.json'];
  for (const file of compactArtifacts) assert.ok(existsSync(join(acceptedCompact.output, file)), file);
  const acceptedLean = compile('lean', 'accepted', leanSource);
  assert.equal(acceptedLean.status, 0, acceptedLean.diagnostic);
  const nativeArtifacts = ['UnknownRecordField.inspect.impact.json',
    'UnknownRecordField.inspect.zkir', 'UnknownRecordField.inspect.witness.json',
    'UnknownRecordField.inspect.witness.control.json', 'noctium.json'];
  for (const file of nativeArtifacts) {
    assert.ok(existsSync(join(acceptedLean.output, file)), file);
  }
  const rejected = Object.fromEntries(Object.entries(variants).map(([label, variant]) => [
    label,
    {
      compact: reject('compact', label, variant.compact, variant.compactLine, 5),
      noctium: reject('lean', label, variant.lean, variant.leanLine, 4),
    },
  ]));
  console.log(JSON.stringify({
    versions: { compact: compactVersion, runtime: runtimePackage.version, lean: '4.35.0',
      ledger: '10.1.0.0-rc.2', zkir: '4.0.0-rc.2' },
    inputSha256: {
      compact: sha256(compactSource), lean: sha256(leanSource),
      rejectedCompact: sha256(compactRejected), rejectedLean: sha256(leanRejected),
      shiftedCompact: sha256(variants.shifted.compact),
      shiftedLean: sha256(variants.shifted.lean),
    },
    accepted: {
      compact: Object.fromEntries(compactArtifacts.map(file =>
        [file, sha256(readFileSync(join(acceptedCompact.output, file)))])),
      noctium: Object.fromEntries(nativeArtifacts.map(file =>
        [file, sha256(readFileSync(join(acceptedLean.output, file)))])),
    },
    rejected,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
