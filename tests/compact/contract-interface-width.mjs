import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/contract-interface-width.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const compactVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compactVersion, /^0\.36\.1 \(7fa3a117c/);
const runtime = resolve(runtimePath);
assert.equal(JSON.parse(readFileSync(join(runtime, 'package.json'), 'utf8')).version, '0.21.0');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const scratch = 'build/experiments/contract-interface-width';
const compactSource = 'tests/compact/ContractInterfaceWidth.compact';
const noctiumSource = 'tests/ContractInterfaceWidth.lean';
const compactText = readFileSync(join(root, compactSource), 'utf8');
const noctiumText = readFileSync(join(root, noctiumSource), 'utf8');
const sha256 = (path) => createHash('sha256').update(readFileSync(join(root, path))).digest('hex');
const run = (command, args) => {
  const result = spawnSync(command, args, { cwd: root, encoding: 'utf8' });
  assert.ifError(result.error);
  assert.notEqual(result.status, null);
  return { status: result.status, output: (result.stdout + result.stderr).trim() };
};
const compactArgs = (source, output) => ['--skip-zk', source, output];
const nativeArgs = (source, output) => ['exe', 'noctium', 'compile', source,
  '--target', 'profiles/midnight-ledger-9-zkir-3.2.1-target.json',
  '--emit', 'ledger', '--output', output];

function withoutCompactLauncher(entry) {
  const launcherEnd = entry.command.lastIndexOf(' --skip-zk ');
  assert.ok(launcherEnd > 0, 'expected a Compact launcher followed by --skip-zk');
  return { ...entry, command: entry.command.slice(launcherEnd + 1) };
}

function comparableEvidence(evidence) {
  return {
    ...evidence,
    compactControl: withoutCompactLauncher(evidence.compactControl),
    compactDiagnostics: evidence.compactDiagnostics.map(withoutCompactLauncher),
  };
}

assert.equal(existsSync(join(root, scratch)), false, `${scratch} is owned by another run`);
mkdirSync(join(root, scratch), { recursive: true });
try {
  const compactOut = `${scratch}/compact-control`;
  const compactControl = run(compactc, compactArgs(compactSource, compactOut));
  assert.equal(compactControl.status, 0, compactControl.output);
  const compactInfoPath = `${compactOut}/compiler/contract-info.json`;
  const compactInfo = JSON.parse(readFileSync(join(root, compactInfoPath), 'utf8'));
  assert.deepEqual(compactInfo.contracts.map(({ name }) => name), ['NarrowWidth']);
  assert.deepEqual(compactInfo.contracts[0].circuits.map(({ name }) => name), ['update']);
  assert.deepEqual(compactInfo.circuits.map(({ name }) => name), ['update', 'extra', 'forward']);
  const update = compactInfo.circuits[0];
  assert.deepEqual(update.arguments[0].type, { 'type-name': 'Uint', maxval: 255 });
  assert.deepEqual(update['result-type'], { 'type-name': 'Uint', maxval: 255 });
  const forward = compactInfo.circuits[2];
  assert.equal(forward.arguments[0].type.name, 'NarrowWidth');
  const runtimeLink = join(root, compactOut, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtime, runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(root, compactOut, 'contract/index.js')).href);
  assert.equal(pureCircuits.extra(), 7n);

  const noctiumOut = `${scratch}/noctium-control`;
  const noctiumControl = run('lake', nativeArgs(noctiumSource, noctiumOut));
  assert.equal(noctiumControl.status, 0, noctiumControl.output);
  const noctiumInfoPath = `${noctiumOut}/noctium.json`;
  const noctiumInfo = JSON.parse(readFileSync(join(root, noctiumInfoPath), 'utf8'));
  assert.deepEqual(noctiumInfo.contracts.find(({ name }) => name === 'WidthImplementation')
    .entrypoints.map(({ name }) => name), ['update', 'extra']);
  assert.deepEqual(noctiumInfo.contracts.find(({ name }) => name === 'NarrowWidthBridge')
    .entrypoints.map(({ name }) => name), ['forward']);

  const compactCases = [
    ['signature', compactText.replace('export circuit update(amount: Uint<8>): Uint<8>',
      'export circuit update(amount: Uint<16>): Uint<8>').replace('return amount;',
      'return amount as Uint<8>;'), /first argument is Uint<16> rather than Uint<8>/],
    ['result', compactText.replace('export circuit update(amount: Uint<8>): Uint<8>',
      'export circuit update(amount: Uint<8>): Uint<16>'), /return type is Uint<16> rather than Uint<8>/],
    ['arity', compactText.replace('export circuit update(amount: Uint<8>): Uint<8> {\n  return amount;',
      'export circuit update(): Uint<8> {\n  return 0 as Uint<8>;'), /takes 0 arguments rather than 1/],
    ['purity', compactText.replace('export circuit update(amount:', 'export pure circuit update(amount:'),
      /declared pure, and a circuit declared in a contract type must have a proof/],
    ['cross-nominal-assignment', compactText + '\nexport circuit assignWide(value: WideWidth): NarrowWidth {\n  const narrowed: NarrowWidth = value;\n  return narrowed;\n}\n',
      /mismatch between actual type contract WideWidth<[\s\S]*declared type contract NarrowWidth<[\s\S]*of const binding/],
    ['cross-nominal-call', compactText + '\nexport circuit callWide(target: WideWidth, amount: Uint<8>): Uint<8> {\n  return forward(disclose(target), disclose(amount));\n}\n',
      /no compatible function named forward[\s\S]*supplied argument types:[\s\S]*WideWidth<[\s\S]*declared argument types[\s\S]*NarrowWidth</],
  ];
  const compactDiagnostics = compactCases.map(([name, source, expected]) => {
    assert.notEqual(source, compactText, name);
    const sourcePath = `${scratch}/${name}.compact`;
    const outputPath = `${scratch}/${name}-out`;
    writeFileSync(join(root, sourcePath), source);
    const result = run(compactc, compactArgs(sourcePath, outputPath));
    assert.notEqual(result.status, 0, name);
    assert.match(result.output, expected, name);
    assert.equal(existsSync(join(root, outputPath, 'contract/index.js')), false);
    return { case: name, command: `${compactc} ${compactArgs(sourcePath, outputPath).join(' ')}`,
      status: result.status, diagnostic: result.output, sourceSha256: sha256(sourcePath) };
  });

  const noctiumCases = [
    ['cross-nominal-conversion', 'noctium_circuit wideAsNarrow',
      /contract reference must match the declared interface/],
    ['changed-result', 'noctium_implements WidthImplementation implements WrongWidthResult',
      /entry 'update' does not match interface 'WrongWidthResult'/],
    ['changed-arity', 'noctium_implements WidthImplementation implements WrongWidthArity',
      /entry 'update' does not match interface 'WrongWidthArity'/],
  ];
  const noctiumDiagnostics = noctiumCases.map(([name, command, expected]) => {
    const guard = `#guard_msgs (substring := true) in\n${command}`;
    assert.ok(noctiumText.includes(guard));
    const sourcePath = `${scratch}/${name}.lean`;
    writeFileSync(join(root, sourcePath), noctiumText.replace(guard, `\n${command}`));
    const result = run('lake', ['env', 'lean', sourcePath]);
    assert.notEqual(result.status, 0, name);
    assert.match(result.output, expected, name);
    return { case: name, command: `lake env lean ${sourcePath}`,
      status: result.status, diagnostic: result.output, sourceSha256: sha256(sourcePath) };
  });
  const evidence = {
    compactVersion, runtimeVersion: '0.21.0', leanVersion: '4.35.0',
    target: 'profiles/midnight-ledger-9-zkir-3.2.1-target.json',
    compactControl: {
      command: `${compactc} ${compactArgs(compactSource, compactOut).join(' ')}`,
      sourceSha256: sha256(compactSource), contractInfoSha256: sha256(compactInfoPath),
      declaredInterface: compactInfo.contracts[0].name,
      declaredMethods: compactInfo.contracts[0].circuits.map(({ name }) => name),
      circuits: compactInfo.circuits.map(({ name }) => name), pureExtraResult: 7,
      acceptedCall: 'forward(target: NarrowWidth, amount: Uint<8>) calls target.update',
    },
    noctiumControl: {
      command: `lake ${nativeArgs(noctiumSource, noctiumOut).join(' ')}`,
      sourceSha256: sha256(noctiumSource), manifestSha256: sha256(noctiumInfoPath),
      implementedEntries: ['update', 'extra'], narrowBridgeEntry: 'forward',
    },
    compactDiagnostics, noctiumDiagnostics,
    conclusion: 'Both pinned compilers admit extra implementation entries and reject conversion between differently named wider and narrower typed references. The pinned reference describes width subtyping, while the pinned compiler enforces nominal identity for values.',
  };
  const retainedEvidence = JSON.parse(readFileSync(
    join(root, 'tests/contract-interface-width-evidence.json'), 'utf8'));
  assert.deepEqual(comparableEvidence(evidence), comparableEvidence(retainedEvidence),
    'contract interface width evidence mismatch');
  console.log('Pinned width controls and nine focused rejection cases matched the retained evidence');
} finally {
  rmSync(join(root, scratch), { recursive: true, force: true });
}
