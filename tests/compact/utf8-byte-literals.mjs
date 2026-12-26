import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/utf8-byte-literals.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1861-utf8-byte-literals-'));
const source = name => join(root, `tests/compact/${name}.compact`);
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const compile = name => {
  const output = join(scratch, name);
  const result = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source(name), output], { encoding: 'utf8' });
  return { output, status: result.status, diagnostic: (result.stderr || result.stdout).trim() };
};
try {
  const accepted = compile('Utf8ByteLiterals');
  assert.equal(accepted.status, 0, accepted.diagnostic);
  const narrowLiteral = compile('Utf8ByteLiteralsInvalid');
  assert.equal(narrowLiteral.status, 255);
  assert.match(narrowLiteral.diagnostic,
    /cannot pad "é" to length 1 since its utf8-equivalent already exceeds that length/);
  assert.equal(existsSync(narrowLiteral.output), false);
  const narrowDestination = compile('Utf8ByteLiteralsInvalidDestination');
  assert.equal(narrowDestination.status, 255);
  assert.match(narrowDestination.diagnostic,
    /mismatch between actual return type Bytes<2> and declared return type Bytes<1>/);
  assert.equal(existsSync(narrowDestination.output), false);

  const infoBytes = readFileSync(join(accepted.output, 'compiler/contract-info.json'));
  const info = JSON.parse(infoBytes);
  assert.equal(info['compiler-commit'], 'd542da7d7b9ea109ecf73f44eca43e7bdeedcc56');
  assert.deepEqual(info.circuits.find(circuit => circuit.name === 'inspect')['result-type'], {
    'type-name': 'Tuple', types: [
      { 'type-name': 'Bytes', length: 2 },
      { 'type-name': 'Bytes', length: 4 },
    ],
  });
  const declarationBytes = readFileSync(join(accepted.output, 'contract/index.d.ts'));
  assert.match(declarationBytes.toString(), /inspect\(\): \[Uint8Array, Uint8Array\]/);
  const runtimeLink = join(accepted.output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(accepted.output, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const inspected = await contract.circuits.inspect(runtime.createCircuitContext({
    circuitId: 'inspect', contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data, privateState: null,
  }));
  const actual = inspected.result.map(value => Array.from(value));
  assert.deepEqual(actual, [[0xc3, 0xa9], [0xc3, 0xa9, 0, 0]]);

  console.log(JSON.stringify({
    compiler, runtime: runtimePackage.version,
    sources: Object.fromEntries([
      'Utf8ByteLiterals', 'Utf8ByteLiteralsInvalid', 'Utf8ByteLiteralsInvalidDestination',
    ].map(name => [name, sha(readFileSync(source(name)))])),
    abi: ['Bytes<2>', 'Bytes<4>'],
    result: actual,
    rejected: {
      oneByteLiteral: narrowLiteral.diagnostic,
      oneByteDestination: narrowDestination.diagnostic,
      outputDirectoriesAbsent: true,
    },
    compactContractInfoSha256: sha(infoBytes),
    compactDeclarationSha256: sha(declarationBytes),
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
