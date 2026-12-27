import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/zero-width-casts.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'zero-width-casts-'));
const source = name => join(root, `tests/compact/${name}.compact`);
const sourceSha256 = name => createHash('sha256').update(readFileSync(source(name))).digest('hex');
const compile = name => {
  const output = join(scratch, name);
  const result = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source(name), output], { encoding: 'utf8' });
  return { output, status: result.status, diagnostic: (result.stderr || result.stdout).trim() };
};
try {
  const control = compile('ZeroWidthCastControl');
  assert.equal(control.status, 0, control.diagnostic);
  const byteToField = compile('ZeroWidthByteToField');
  const fieldToByte = compile('ZeroWidthFieldToByte');
  assert.equal(byteToField.status, 255);
  assert.equal(fieldToByte.status, 255);
  assert.match(byteToField.diagnostic,
    /ZeroWidthByteToField\.compact line 5 char 10:\s+cannot cast from type Bytes<0> to type Field/);
  assert.match(fieldToByte.diagnostic,
    /ZeroWidthFieldToByte\.compact line 5 char 10:\s+cannot cast from type Field to type Bytes<0>/);
  assert.equal(existsSync(byteToField.output), false);
  assert.equal(existsSync(fieldToByte.output), false);

  const runtimeLink = join(control.output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { createCircuitContext, createConstructorContext, dummyContractAddress } = await import(
    pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href,
  );
  const { Contract } = await import(pathToFileURL(join(control.output, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
  const invoke = (name, value) => contract.circuits[name](createCircuitContext({
    circuitId: name,
    contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  }), value);
  const widthOne = (await invoke('roundTrip', Uint8Array.of(255))).result;
  const ordinaryZero = (await invoke('ordinaryZero', new Uint8Array())).result;
  assert.deepEqual(widthOne, Uint8Array.of(255));
  assert.deepEqual(ordinaryZero, new Uint8Array());

  console.log(JSON.stringify({
    compact: compilerVersion,
    runtime: runtimePackage.version,
    sources: Object.fromEntries([
      'ZeroWidthCastControl', 'ZeroWidthByteToField', 'ZeroWidthFieldToByte',
    ].map(name => [name, sourceSha256(name)])),
    control: { widthOne: Array.from(widthOne), ordinaryZero: Array.from(ordinaryZero) },
    rejections: {
      byteToField: {
        stage: 'type checking before output generation',
        span: 'ZeroWidthByteToField.compact line 5 char 10',
        diagnostic: byteToField.diagnostic,
        outputDirectoryAbsent: true,
      },
      fieldToByte: {
        stage: 'type checking before output generation',
        span: 'ZeroWidthFieldToByte.compact line 5 char 10',
        diagnostic: fieldToByte.diagnostic,
        outputDirectoryAbsent: true,
      },
    },
    rejectedOutputDirectoriesAbsent: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
