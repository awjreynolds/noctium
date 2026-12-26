import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath, mode] = process.argv.slice(2);
assert.ok(compactc && runtimePath && [undefined, '--write'].includes(mode),
  'usage: node tests/compact/curve-merkle.mjs <compactc-0.38.0> <compact-runtime-0.23.0> [--write]');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const fixture = join(root, 'runtime/tests/fixtures/merkle-curve-leaves/compact-0.38.0.json');
const swiftFixture = join(root,
  'sdk/swift/Tests/NoctiumTests/Fixtures/ForeignPointMerklePath/compact.json');
const experiments = join(root, 'build/experiments');
const wallet = '00'.repeat(32);
const edwardsIdentity = { x: 0n, y: 1n };

const mixedSchema = {
  typeFingerprint: 'NoctiumCompositeTypeV1;r15:MixedMerkleLeafNoctiumCompositeLayoutV1;1;'
    + 'R15:MixedMerkleLeaf2;f3:tagb3;f7:detailst3;[sBsU65535;e10:LeafMarker]1;'
    + 'E10:LeafMarker1;V4:Only0;',
  schemaVersion: 1,
  layout: { kind: 'struct', id: 'MixedMerkleLeaf', fields: [
    { name: 'tag', layout: { length: 3, kind: 'bytes' } },
    { name: 'details', layout: { kind: 'tuple', items: [
      { leaf: { kind: 'bool' }, kind: 'scalar' },
      { leaf: { maximum: '65535', kind: 'uint' }, kind: 'scalar' },
      { variants: [{ name: 'Only', fields: [] }], kind: 'enum', id: 'LeafMarker' },
    ] } },
  ] },
  counts: { leaves: 6, layoutNodes: 7, expandedNodes: 10 },
};
const mixedValue = { kind: 'struct', id: 'MixedMerkleLeaf', fields: [
  { name: 'tag', value: { kind: 'bytes', values: [12, 0, 0] } },
  { name: 'details', value: { kind: 'tuple', items: [
    { kind: 'bool', value: true },
    { kind: 'uint', maximum: '65535', value: '258' },
    { kind: 'enum', id: 'LeafMarker', variant: 'Only', fields: [] },
  ] } },
] };

function jubjubCases(rt) {
  const generator = {
    x: 47805549206756120863994733988949966563868680443409072344285414365387721651928n,
    y: 10883866336127360287053583923937114185802477515052223349661086820822299756070n,
  };
  return [
    { tree: 'scalars', append: 'appendScalar', pathRoot: 'scalarPathRoot', value: 7n,
      type: rt.CompactTypeJubjubScalar, leaf: { kind: 'jubjubScalar', value: '7' } },
    ...[edwardsIdentity, generator].map((value) => ({
      tree: 'points', append: 'appendPoint', pathRoot: 'pointPathRoot', value,
      type: rt.CompactTypeJubjubPoint,
      leaf: { kind: 'jubjubPoint', x: value.x.toString(), y: value.y.toString() } })),
  ];
}

function foreignCases(rt) {
  const weierstrassIdentity = [{ x: 0n, y: 0n, identity: true }, Array(33).fill(0)];
  const curves = [
    ['Secp256k1', 'k1', rt.secp256k1MulGenerator(1n), weierstrassIdentity,
      '0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798'],
    ['Secp256r1', 'r1', rt.secp256r1MulGenerator(1n), weierstrassIdentity,
      '036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296'],
    ['Curve25519', 'c255', rt.curve25519MulGenerator(1n),
      [edwardsIdentity, [1, ...Array(31).fill(0)]], `58${'66'.repeat(31)}`],
  ];
  return curves.flatMap(([curve, prefix, generator, identity, generatorHex]) => {
    const numbers = [0, 1].map((value) => [BigInt(value), [value, ...Array(31).fill(0)]]);
    const points = [[generator, [...Buffer.from(generatorHex, 'hex')]], identity];
    return [['Base', numbers], ['Scalar', numbers], ['Point', points]].flatMap(([role, values]) =>
      values.map(([value, bytes]) => ({
        tree: `${prefix}${role}Tree`, pathRoot: `${prefix}${role}Root`, value,
        append: `append${prefix[0].toUpperCase()}${prefix.slice(1)}${role}`,
        type: rt[`CompactType${curve}${role}`],
        leaf: { kind: 'foreign', type: `${curve}${role}`, bytes } })));
  });
}

function structType(fields) {
  return {
    alignment: () => fields.flatMap(([, type]) => type.alignment()),
    toValue: (value) => fields.flatMap(([read, type]) => type.toValue(read(value))),
  };
}

function structCases(rt) {
  const curveLeaf = { point: edwardsIdentity, scalar: 0n };
  const curveType = structType([
    [(leaf) => leaf.point, rt.CompactTypeJubjubPoint],
    [(leaf) => leaf.scalar, rt.CompactTypeSecp256k1Scalar],
  ]);
  const mixedType = structType([
    [(leaf) => leaf.tag, new rt.CompactTypeBytes(3)],
    [(leaf) => leaf.details[0], rt.CompactTypeBoolean],
    [(leaf) => leaf.details[1], new rt.CompactTypeUnsignedInteger(65535n, 2)],
    [(leaf) => leaf.details[2], new rt.CompactTypeEnum(0, 1)],
  ]);
  const mixedLeaf = { tag: new Uint8Array([12, 0, 0]), details: [true, 258n, 0] };
  return [
    { tree: 'curveLeaves', append: 'appendCurveLeaf', pathRoot: 'curveLeafPathRoot',
      value: curveLeaf, type: curveType, leaf: { kind: 'fab', value: {
        value: curveType.toValue(curveLeaf).map((atom) => [...atom]),
        alignment: curveType.alignment() } } },
    { tree: 'mixedLeaves', append: 'appendMixedLeaf', pathRoot: 'mixedLeafPathRoot',
      value: mixedLeaf, type: mixedType, leaf: { kind: 'structured',
        schemaJson: JSON.stringify(mixedSchema), valueJson: JSON.stringify(mixedValue) } },
  ];
}

async function treeWith(rt, { Contract, ledger }, item) {
  const contract = new Contract({});
  const initial = await contract.initialState(rt.createConstructorContext(null, wallet));
  const { context } = await contract.circuits[item.append](rt.createCircuitContext({
    circuitId: item.append, contractAddress: rt.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: initial.currentContractState.data,
    privateState: null,
  }), item.value);
  return { ...item, tree: ledger(context.callContext.currentQueryContext.state)[item.tree] };
}

function leafHashOf(rt, { type, value }) {
  const leafHash = createHash('sha256').update('mdn:lh')
    .update(rt.toBinaryRepr(type, value)).digest('hex');
  const native = rt.leafHash({ value: type.toValue(value), alignment: type.alignment() });
  assert.equal(Buffer.from(native.value[0]).toString('hex'), leafHash);
  return leafHash;
}

function checkPaths(pureCircuits, item, others) {
  const path = item.tree.pathForLeaf(0n, item.value);
  assert.deepEqual(item.tree.findPathForLeaf(item.value), path);
  assert.equal(pureCircuits[item.pathRoot](path), item.tree.root().field);
  for (const other of others) {
    assert.equal(item.tree.findPathForLeaf(other.value), undefined);
    const replaced = item.tree.pathForLeaf(0n, other.value);
    assert.equal(pureCircuits[item.pathRoot](replaced), other.tree.root().field);
  }
}

mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'curve-merkle-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/CurveMerkle.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const rt = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const compiled = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const items = await Promise.all([...jubjubCases(rt), ...foreignCases(rt), ...structCases(rt)]
    .map((item) => treeWith(rt, compiled, item)));
  const vectors = items.map((item) => {
    const others = items.filter((other) => other !== item && other.append === item.append);
    checkPaths(compiled.pureCircuits, item, others);
    return { leaf: item.leaf, leafHash: leafHashOf(rt, item), root: item.tree.root().field.toString() };
  });
  const lines = vectors.map((vector) => `    ${JSON.stringify(vector)}`).join(',\n');
  const output = `{\n  "compiler": ${JSON.stringify(compiler)},\n`
    + `  "runtime": "${runtimePackage.version}",\n  "vectors": [\n${lines}\n  ]\n}\n`;
  const curveKinds = ['jubjubScalar', 'jubjubPoint', 'foreign'];
  const curveVectors = vectors.filter(({ leaf }) => curveKinds.includes(leaf.kind));
  const files = [[fixture, output], [swiftFixture, `${JSON.stringify(curveVectors)}\n`]];
  for (const [file, text] of files) {
    if (mode === '--write') writeFileSync(file, text);
    assert.equal(readFileSync(file, 'utf8'), text, `recorded Merkle leaf values differ in ${file}`);
  }
  console.log(`Compact 0.38.0 gives the ${vectors.length} recorded leaf hashes and roots`);
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
