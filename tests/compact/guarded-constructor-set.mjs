import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync} from 'node:fs';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node guarded-constructor-set.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimeArgument);
const compilerVersion = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/, `unexpected Compact compiler: ${compilerVersion}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/GuardedConstructorSet.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, {recursive: true});
const scratch = mkdtempSync(join(experiments, 'guarded-constructor-set-'));

try {
  const generated = join(scratch, 'compiled');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {encoding: 'utf8'});
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const {Contract, ledger} = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const owner = new Uint8Array(32).fill(19);
  const otherOwner = new Uint8Array(32).fill(23);
  const stateBytes = state => {
    const snapshot = new runtime.ContractState();
    snapshot.data = state;
    return Buffer.from(snapshot.serialize());
  };

  const constructorEncodings = [];
  for (const enabled of [true, false]) {
    const initial = await contract.initialState(
      runtime.createConstructorContext(null, walletKey), owner, enabled,
    );
    const state = initial.currentContractState.data;
    constructorEncodings.push(stateBytes(state));
    const privileged = ledger(state).privileged;
    assert.equal(privileged.member(owner), enabled);
    assert.equal(privileged.member(otherOwner), false);
    assert.equal(privileged.size(), enabled ? 1n : 0n);

    const inspect = async (target) => {
      const before = stateBytes(state);
      const call = await contract.circuits.inspect(runtime.createCircuitContext({
        circuitId: 'inspect', contractAddress: runtime.dummyContractAddress(),
        coinPublicKeyOrZswapState: walletKey, contractState: state, privateState: null,
      }), target);
      assert.deepEqual(stateBytes(state), before, 'inspect changed the predecessor state');
      assert.deepEqual(stateBytes(call.context.callContext.currentQueryContext.state), before,
        'inspect returned different ledger bytes');
      return call.result;
    };
    assert.equal(await inspect(owner), enabled);
    assert.equal(await inspect(otherOwner), false);
  }
  const [enabledEncoding, disabledEncoding] = constructorEncodings;
  assert.notDeepEqual(enabledEncoding, disabledEncoding, 'the constructor guard must change ledger bytes');

  console.log(`Compact ${compilerVersion} conditionally seeded the privileged Set`);
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
