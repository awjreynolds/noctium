import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [generatedDirectory] = process.argv.slice(2);
const runtimeDirectory = process.env.NOCTIUM_COMPACT_RUNTIME_DIR;
assert.ok(generatedDirectory && runtimeDirectory,
  'pass generated Compact directory and set NOCTIUM_COMPACT_RUNTIME_DIR');
const runtimePackage = JSON.parse(readFileSync(resolve(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');
const runtime = await import(pathToFileURL(resolve(runtimeDirectory, 'dist/index.js')).href);
assert.equal(runtime.versionString, '0.23.0');
const { Contract, ledger, pureCircuits } = await import(
  pathToFileURL(resolve(generatedDirectory, 'contract/index.js')).href,
);
const oracle = JSON.parse(readFileSync(
  new URL('../../sdk/swift/Tests/NoctiumTests/Fixtures/ForeignPointMerklePath/compact.json',
    import.meta.url), 'utf8',
));
const scalarVectors = oracle.filter(({ leaf }) => leaf.type === 'Secp256r1Scalar');
assert.equal(scalarVectors.length, 2);
const [zeroVector, oneVector] = scalarVectors;
const ROOT = '16513985350471895405034118975452176211571932232101708916376751074754561958312';
const ZERO_CANDIDATE = '35734388770706037965419088983234587329655180963606935885597261560364317588468';
assert.deepEqual(zeroVector.leaf.bytes, Array(32).fill(0));
assert.deepEqual(oneVector.leaf.bytes, [1, ...Array(31).fill(0)]);
assert.equal(oneVector.root, ROOT);
assert.equal(zeroVector.root, ZERO_CANDIDATE);

const contract = new Contract({});
const wallet = '00'.repeat(32);
const initial = await contract.initialState(runtime.createConstructorContext(null, wallet));
const empty = initial.currentContractState.data;
const context = () => runtime.createCircuitContext({
  circuitId: 'appendR1Scalar',
  contractAddress: runtime.dummyContractAddress(),
  coinPublicKeyOrZswapState: wallet,
  contractState: empty,
  privateState: null,
});
const modulus = BigInt('0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551');
await assert.rejects(() => contract.circuits.appendR1Scalar(context(), modulus),
  /type error: appendR1Scalar argument 1 .*Secp256r1Scalar/);

const appended = await contract.circuits.appendR1Scalar(context(), 1n);
const tree = ledger(appended.context.callContext.currentQueryContext.state).r1ScalarTree;
const indexed = tree.pathForLeaf(0n, 1n);
const searched = tree.findPathForLeaf(1n);
assert.deepEqual(searched, indexed);
assert.deepEqual(indexed.path, [
  { sibling: { field: 0n }, goes_left: true },
  { sibling: { field: 0n }, goes_left: true },
]);
assert.equal(tree.root().field.toString(), ROOT);
assert.equal(pureCircuits.r1ScalarRoot(indexed).toString(), ROOT);
assert.equal(tree.findPathForLeaf(0n), undefined);
const zeroIndexed = tree.pathForLeaf(0n, 0n);
assert.deepEqual(zeroIndexed.path, indexed.path);
assert.equal(pureCircuits.r1ScalarRoot(zeroIndexed).toString(), ZERO_CANDIDATE);

assert.throws(() => pureCircuits.r1ScalarRoot({ ...indexed, leaf: modulus }),
  /type error: r1ScalarRoot argument 1 .*Secp256r1Scalar/);

console.log(JSON.stringify({
  runtime: runtimePackage.version,
  scalarOne: { root: ROOT, indexed: true, searched: true,
    steps: indexed.path.map(({ sibling, goes_left }) => ({
      sibling: sibling.field.toString(), goesLeft: goes_left,
    })) },
  scalarZero: { searched: false, indexedCandidateRoot: ZERO_CANDIDATE },
  modulusRejectedByAppend: true,
  modulusRejectedByTypedPath: true,
}));
