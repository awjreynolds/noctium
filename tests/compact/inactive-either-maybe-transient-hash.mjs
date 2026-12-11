import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/inactive-either-maybe-transient-hash.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const runtimeDirectory = resolve(runtimeArgument);
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.36\.1 \(7fa3a117c/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'inactive-either-maybe-hash-'));
try {
  const generated = join(scratch, 'generated');
  const source = join(root, 'tests/compact/InactiveEitherMaybeTransientHash.compact');
  const compile = spawnSync(compactc, ['--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.21.0');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const state = (await contract.initialState(runtime.createConstructorContext(null, wallet)))
    .currentContractState.data;
  const digest = async (value) => {
    const context = runtime.createCircuitContext({
      circuitId: 'digest',
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: state,
      privateState: null,
    });
    return (await contract.circuits.digest(context, value)).result;
  };
  const expected = [
    '19584868895050131298296772012854336096394368780182814542264274115202489259739',
    '31340569602648673116460048105597893991040094570635035070439033090037165333142',
    '43144654258392424463911494820057113209035019984891679995849406473162262758164',
  ];
  const actual = [];
  for (const value of [0n, 17n, 255n]) {
    actual.push(String(await digest({
      is_left: true,
      left: false,
      right: { is_some: false, value },
    })));
  }
  assert.deepEqual(actual, expected);
  assert.equal(new Set(actual).size, 3);
  await assert.rejects(digest({
    is_left: true,
    left: false,
    right: { is_some: false, value: 256n },
  }));
  console.log(JSON.stringify({ values: [0, 17, 255], digests: actual, rejected: 256 }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
