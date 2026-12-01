import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/shielded-send-result.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.36\.1 \(7fa3a117c/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const scratchRoot = join(root, 'build/experiments');
mkdirSync(scratchRoot, { recursive: true });
const scratch = mkdtempSync(join(scratchRoot, 'shielded-send-result-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/ShieldedSendResult.compact');
  const compile = spawnSync(compactc, ['--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const { createCircuitContext, createConstructorContext, dummyContractAddress } = await import(
    pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href,
  );
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
  const contextFor = (state, circuitId) => createCircuitContext({
    circuitId, contractAddress: dummyContractAddress(), coinPublicKeyOrZswapState: wallet,
    contractState: state, privateState: null,
  });
  const coin = {
    nonce: new Uint8Array(32).fill(2),
    color: new Uint8Array(32).fill(1),
    value: 5n,
  };
  const seeded = await contract.circuits.seed(contextFor(currentContractState.data, 'seed'), coin);
  const state = seeded.context.callContext.currentQueryContext.state;
  const other = { bytes: new Uint8Array(32).fill(4) };
  const walletRecipient = { bytes: new Uint8Array(32).fill(3) };
  const hex = bytes => Buffer.from(bytes).toString('hex');
  const coinJSON = value => ({ nonce: hex(value.nonce), color: hex(value.color), value: String(value.value) });
  const sentNonce = '92411b27a7fe195f0f94f46bab957487031cb2702b4e6015adebe924fe246500';
  const changeNonce = '0283a70d7732a940d63ebf3957495f2549236d165e604aa67a59d7eb746f4b00';
  const color = '01'.repeat(32);
  const nullifier = 'd119520f9cd70fb3b835e7421773629b1991e38d642ff9b6b69eb9ed1bf86c24';
  const cases = [];

  for (const [name, recipient] of [
    ['sendSelf', null], ['sendOther', other], ['sendWallet', walletRecipient],
  ]) {
    for (const amount of [0n, 2n, 5n]) {
      const args = recipient === null ? [coin.nonce, amount] : [coin.nonce, recipient, amount];
      const { result, context } = await contract.circuits[name](contextFor(state, name), ...args);
      const changePresent = amount < coin.value;
      const expectedSent = { nonce: sentNonce, color, value: String(amount) };
      const expectedChange = changePresent
        ? { nonce: changeNonce, color, value: String(coin.value - amount) }
        : { nonce: '00'.repeat(32), color: '00'.repeat(32), value: '0' };
      assert.deepEqual(coinJSON(result.sent), expectedSent);
      assert.equal(result.change.is_some, changePresent);
      assert.deepEqual(coinJSON(result.change.value), expectedChange);

      const query = context.callContext.currentQueryContext;
      const offer = context.callContext.currentZswapLocalState;
      assert.deepEqual(query.effects.claimedNullifiers, [nullifier]);
      assert.equal(offer.inputs.length, 1);
      assert.equal(offer.inputs[0].mt_index, 0n);
      assert.deepEqual(coinJSON(offer.inputs[0]), coinJSON(coin));
      assert.equal(offer.outputs.length, changePresent ? 2 : 1);
      assert.deepEqual(coinJSON(offer.outputs[0].coinInfo), expectedSent);
      const sentRecipient = offer.outputs[0].recipient;
      assert.equal(sentRecipient.is_left, name === 'sendWallet');
      assert.equal(hex(sentRecipient.is_left ? sentRecipient.left.bytes : sentRecipient.right.bytes),
        name === 'sendSelf' ? '00'.repeat(32) : name === 'sendOther' ? '04'.repeat(32) : '03'.repeat(32));
      if (changePresent) {
        assert.deepEqual(coinJSON(offer.outputs[1].coinInfo), expectedChange);
        assert.equal(offer.outputs[1].recipient.is_left, false);
        assert.equal(hex(offer.outputs[1].recipient.right.bytes), '00'.repeat(32));
      }
      assert.equal(query.effects.claimedShieldedSpends.length, changePresent ? 2 : 1);
      assert.equal(query.effects.claimedShieldedReceives.length,
        (name === 'sendSelf' ? 1 : 0) + (changePresent ? 1 : 0));
      for (const claim of query.effects.claimedShieldedReceives) {
        assert.ok(query.effects.claimedShieldedSpends.includes(claim));
      }
      cases.push({
        recipient: name.slice(4).toLowerCase(), amount: String(amount),
        result: { change: { is_some: changePresent, value: expectedChange }, sent: expectedSent },
        claimedNullifiers: query.effects.claimedNullifiers,
        claimedShieldedReceives: [...query.effects.claimedShieldedReceives].sort(),
        claimedShieldedSpends: [...query.effects.claimedShieldedSpends].sort(),
      });
    }
    const rejected = contextFor(state, name);
    const args = recipient === null ? [coin.nonce, 6n] : [coin.nonce, recipient, 6n];
    await assert.rejects(contract.circuits[name](rejected, ...args),
      /result of subtraction would be negative/);
    assert.deepEqual(rejected.callContext.currentQueryContext.effects.claimedNullifiers, []);
    assert.deepEqual(rejected.callContext.currentQueryContext.effects.claimedShieldedSpends, []);
    assert.deepEqual(rejected.callContext.currentQueryContext.effects.claimedShieldedReceives, []);
    assert.equal(rejected.callContext.currentZswapLocalState.currentIndex, 0n);
    assert.deepEqual(rejected.callContext.currentZswapLocalState.inputs, []);
    assert.deepEqual(rejected.callContext.currentZswapLocalState.outputs, []);
  }

  const result = { fixture: 'ShieldedSendResult', compact: compiler,
    sourceSha256: createHash('sha256').update(readFileSync(source)).digest('hex'),
    runtime: runtimePackage.version, cases, overspendRejected: ['self', 'other', 'wallet'] };
  const fixturePath = join(root, 'tests/fixtures/shielded-send-result/compact-0.36.1.json');
  if (process.env.NOCTIUM_RECORD_SHIELDED_SEND_RESULT === '1') {
    mkdirSync(dirname(fixturePath), { recursive: true });
    writeFileSync(fixturePath, `${JSON.stringify(result, null, 2)}\n`);
  } else {
    const fixture = JSON.parse(readFileSync(fixturePath, 'utf8'));
    assert.deepEqual(result, fixture);
  }
  console.log('Shielded send result: 9 exact return/claim cases and 3 overspend rejections matched');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
