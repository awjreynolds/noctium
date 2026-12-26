import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';

const [compactc, runtimeDirectory, resultPath] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory && resultPath,
  'usage: node tests/compact/named-ecdsa-corpus.mjs <compactc-0.38.0> <runtime-0.23.0> <results.json>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1631-ecdsa-compact-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/NamedECDSACorpus.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(resolve(runtimeDirectory), runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const vectors = [
    {
      id: 'k1', stem: 'ReadableECDSA.k1', provider: 'keySignatureK1',
      record: 'Secp256k1EcdsaSignature', scalar: 'Secp256k1Scalar',
      digest: '4b688df40bcedbe641ddb16ff0a1842d9c67ea1c3bf63f3e0471baa664531d1a',
      r: '241097efbf8b63bf145c8961dbdf10c310efbb3b2676bbc0f8b08505c9e2f795',
      s: '021006b7838609339e8b415a7f9acb1b661828131aef1ecbc7955dfb01f3ca0e',
      order: 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141n,
      generatorX: '79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798',
      generatorY: '483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8',
      keyX: '779dd197a5df977ed2cf6cb31d82d43328b790dc6b3b7d4437a427bd5847dfcd',
      keyY: 'e94b724a555b6d017bb7607c3e3281daf5b1699d6ef4124975c9237b917d426f',
      zeroSFailure: 'secp256k1 scalar field has no inverse for 0',
    },
    {
      id: 'r1', stem: 'ReadableECDSA.r1', provider: 'keySignatureR1',
      record: 'Secp256r1EcdsaSignature', scalar: 'Secp256r1Scalar',
      digest: '44acf6b7e36c1342c2c5897204fe09504e1e2efb1a900377dbc4e7a6a133ec56',
      r: 'f3ac8061b514795b8843e3d6629527ed2afd6b1f6a555a7acabb5e6f79c8c2ac',
      s: '8bf77819ca05a6b2786c76262bf7371cef97b218e96f175a3ccdda2acc058903',
      order: 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551n,
      generatorX: '6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296',
      generatorY: '4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5',
      keyX: '1ccbe91c075fc7f4f033bfa248db8fccd3565de94bbfb12f3c59ff46c271bf83',
      keyY: 'ce4014c68811f9a21a1fdb2c0e6113e06db7ca93b7404e78dc7ccd5ca89a4ca9',
      zeroSFailure: 'secp256r1 scalar field has no inverse for 0',
    },
  ];
  const hex32 = (value) => value.toString(16).padStart(64, '0');
  const cases = vectors.map((vector) => {
    const digest = Buffer.from(vector.digest, 'hex');
    const changedDigest = Buffer.from(digest);
    changedDigest[0] ^= 1;
    const signature = { r: BigInt(`0x${vector.r}`), s: BigInt(`0x${vector.s}`) };
    const alternate = { r: signature.r, s: vector.order - signature.s };
    const key = { x: BigInt(`0x${vector.keyX}`), y: BigInt(`0x${vector.keyY}`), identity: false };
    const echo = pureCircuits[`echo${vector.id.toUpperCase()}`];
    const verify = pureCircuits[`verify${vector.id.toUpperCase()}`];
    for (const [label, value] of [['known', signature], ['alternate', alternate]]) {
      assert.deepEqual(echo(value), value, `${vector.id} ${label} named echo`);
      assert.deepEqual(Object.keys(echo(value)), ['r', 's'], 'ordered signature fields');
      assert.equal(verify(digest, value, key), true, `${vector.id} ${label} valid`);
      assert.equal(verify(changedDigest, value, key), false, `${vector.id} ${label} changed digest`);
    }
    assert.equal(verify(digest, { ...signature, r: 0n }, key), false, `${vector.id} zero r`);
    assert.throws(() => verify(digest, { ...signature, s: 0n }, key),
      (error) => error?.name === 'CompactError' && error.message === vector.zeroSFailure,
      `${vector.id} zero s`);
    // Private key 1 and nonce 1 give r = s = generator x for digest zero.
    const generatorX = BigInt(`0x${vector.generatorX}`);
    const generatorY = BigInt(`0x${vector.generatorY}`);
    const generator = { x: generatorX, y: generatorY, identity: false };
    const reductionSignature = { r: generatorX, s: generatorX };
    const reductionDigests = {
      zero: '00'.repeat(32),
      order: hex32(vector.order),
      orderPlusOne: hex32(vector.order + 1n),
      reversedOrder: Buffer.from(hex32(vector.order), 'hex').reverse().toString('hex'),
    };
    const reductionResults = { zero: true, order: true, orderPlusOne: false, reversedOrder: false };
    for (const [name, hex] of Object.entries(reductionDigests)) {
      assert.equal(verify(Buffer.from(hex, 'hex'), reductionSignature, generator),
        reductionResults[name], `${vector.id} digest ${name}`);
    }
    return {
      id: vector.id, stem: vector.stem, provider: vector.provider,
      record: vector.record, scalar: vector.scalar,
      digest: vector.digest, changedDigest: changedDigest.toString('hex'),
      key: `${(Number(key.y & 1n) + 2).toString(16).padStart(2, '0')}${vector.keyX}`,
      r: vector.r, s: vector.s, alternateS: hex32(alternate.s),
      valid: true, changedValid: false, zeroR: false,
      zeroSFailure: vector.zeroSFailure,
      digestReduction: {
        key: `${(Number(generatorY & 1n) + 2).toString(16).padStart(2, '0')}${vector.generatorX}`,
        r: vector.generatorX, s: vector.generatorX,
        digests: reductionDigests, results: reductionResults,
      },
    };
  });
  writeFileSync(resultPath, JSON.stringify({ compiler, runtime: runtimePackage.version, cases }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
