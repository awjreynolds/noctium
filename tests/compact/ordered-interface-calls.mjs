import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/ordered-interface-calls.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1592-ordered-interface-'));
try {
  const targetDir = join(scratch, 'target');
  const callerDir = join(scratch, 'caller');
  execFileSync(compactc, ['--feature-ledger-10', join(root, 'tests/compact/NamedInterface.compact'), targetDir]);
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/OrderedInterfaceCaller.compact'), callerDir,
  ]);
  for (const generated of [targetDir, callerDir]) {
    const link = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
    mkdirSync(dirname(link), { recursive: true });
    symlinkSync(runtimeDirectory, link, 'dir');
  }
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const targetModule = await import(pathToFileURL(join(targetDir, 'contract/index.js')).href);
  const callerModule = await import(pathToFileURL(join(callerDir, 'contract/index.js')).href);
  const targetInfo = JSON.parse(readFileSync(join(targetDir, 'compiler/contract-info.json'), 'utf8'));
  const callerInfo = JSON.parse(readFileSync(join(callerDir, 'compiler/contract-info.json'), 'utf8'));
  const method = targetInfo.circuits.find(circuit => circuit.name === 'readPair');
  assert.equal(method.arguments[0].type['type-name'], 'Tuple');
  assert.deepEqual(method.arguments[0].type.types.map(type => type['type-name']), ['Uint', 'Boolean']);
  assert.deepEqual(method['result-type'].types.map(type => type['type-name']), ['Uint', 'Boolean']);
  const callerMethod = callerInfo.circuits.find(circuit => circuit.name === 'forward');
  assert.deepEqual(callerMethod.arguments.slice(0, 2).map(argument => argument.type.name),
    ['AmountService', 'AmountService']);

  const wallet = '00'.repeat(32);
  const firstAddress = '11'.repeat(32);
  const secondAddress = '22'.repeat(32);
  const callerAddress = '33'.repeat(32);
  const reference = address => ({ bytes: Uint8Array.from(Buffer.from(address, 'hex')) });
  const key = Uint8Array.from(readFileSync(join(targetDir, 'keys/readPair.verifier')));
  const targetStates = new Map();
  for (const address of [firstAddress, secondAddress]) {
    const target = new targetModule.Contract({});
    const initial = await target.initialState(runtime.createConstructorContext(null, wallet));
    const operation = new runtime.ContractOperation();
    operation.verifierKey = key;
    initial.currentContractState.setOperation('readPair', operation);
    targetStates.set(address, initial.currentContractState);
  }
  const caller = new callerModule.Contract({});
  const initialCaller = await caller.initialState(runtime.createConstructorContext(null, wallet));
  const crossContract = {
    stateProvider: {
      async getContractState(_blockHash, address) { return targetStates.get(address); },
    },
    moduleProvider: {
      resolve(address) {
        return targetStates.has(address) ? async () => targetModule : undefined;
      },
    },
  };
  const contextFor = () => runtime.createCircuitContext({
    circuitId: 'forward',
    contractAddress: callerAddress,
    coinPublicKeyOrZswapState: wallet,
    contractState: initialCaller.currentContractState.data,
    privateState: null,
    parentBlockHash: '00'.repeat(32),
    crossContract,
  });
  const run = async secondEnabled => {
    const { result, context } = await caller.circuits.forward(
      contextFor(), reference(firstAddress), reference(secondAddress), secondEnabled,
      7n, true, 9n, false,
    );
    assert.deepEqual(result, [[7n, true], secondEnabled ? [9n, false] : [0n, false]]);
    const claims = context.callContext.currentQueryContext.effects.claimedContractCalls;
    assert.equal(claims.length, secondEnabled ? 2 : 1);
    const orderedClaims = [...claims].sort((left, right) => Number(left[0] - right[0]));
    assert.deepEqual(orderedClaims.map(claim => claim[0]), secondEnabled ? [0n, 1n] : [0n]);
    assert.deepEqual(orderedClaims.map(claim => claim[1]),
      secondEnabled ? [firstAddress, secondAddress] : [firstAddress]);
    assert.ok(orderedClaims.every(claim => claim[2] === orderedClaims[0][2]));
    if (secondEnabled) {
      assert.notDeepEqual(orderedClaims[0][3], orderedClaims[1][3]);
    }
    return {
      result: result.map(group => [group[0].toString(), group[1]]),
      claims: orderedClaims.map(claim => ({
        sequence: claim[0].toString(), target: claim[1], selector: claim[2],
      })),
    };
  };
  const active = await run(true);
  const inactive = await run(false);
  console.log(JSON.stringify({ compiler, runtime: runtime.versionString,
    interface: 'AmountService.readPair([Uint8, Boolean]) -> [Uint8, Boolean]',
    activeCommitmentsDistinct: true,
    active, inactive }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
