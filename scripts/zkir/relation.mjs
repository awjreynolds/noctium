// Shared by the standalone relation checks. Raw witnesses bypass the Noctium evaluator.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFile} from 'node:fs/promises';
import * as ledger from '@midnightntwrk/ledger-v10';
import {Zkir, check} from '@midnightntwrk/zkir-v4';

const {createProvingPayload, maxField} = ledger;
const packageFile = name =>
  readFile(new URL(`node_modules/@midnightntwrk/zkir-v4/${name}`, import.meta.url));
const checkerPackage = JSON.parse(await packageFile('package.json'));
const bindingInput = 42n;

export {Zkir, check, ledger};
export const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
export const checker = {
  nativeVersion: checkerPackage.version,
  checkerWasmSha256: sha256(await packageFile('midnight_zkir_wasm_bg.wasm')),
};

function littleEndian(value, count) {
  return Buffer.from(Array.from({length: count}, (_, index) =>
    Number((value >> BigInt(8 * index)) & 255n)));
}

function compact(value) {
  const n = BigInt(value);
  assert.ok(n >= 0n && n <= maxField(), 'transcript values must be canonical field integers');
  if (n < 64n) return littleEndian(n << 2n, 1);
  if (n < 16384n) return littleEndian((n << 2n) | 1n, 2);
  if (n < 1073741824n) return littleEndian((n << 2n) | 2n, 4);
  const count = Math.ceil(n.toString(16).length / 2);
  return Buffer.concat([Buffer.from([((count - 4) << 2) | 3]), littleEndian(n, count)]);
}

const vector = values => Buffer.concat([compact(values.length), ...values.map(compact)]);

/** Encode a proof preimage without entrypoint inputs, inner proofs or a commitment. */
export function preimage(witness) {
  const location = Buffer.from('noctium/standalone-relation');
  return Buffer.concat([Buffer.from('midnight:proof-preimage[v2]:'), vector([]),
    vector(witness.private), vector(witness.publicInputs), vector(witness.publicReads),
    vector([]), compact(bindingInput), Buffer.from([0]), compact(location.length), location]);
}

/** Parse a circuit. `run` returns the Impact activity and throws for a rejected witness. */
export function relation(json) {
  const circuit = Zkir.fromJson(json);
  const material = {
    ir: circuit.serialize(), proverKey: new Uint8Array(), verifierKey: new Uint8Array(),
  };
  const run = witness => check(preimage(witness), {lookupKey: async () => material});
  return {k: circuit.getK(), ir: Buffer.from(material.ir), run};
}

async function request(server, circuit, witness, proverKey, verifierKey) {
  const response = await fetch(new URL('/prove', server), {method: 'POST', redirect: 'error',
    body: createProvingPayload(preimage(witness), bindingInput,
      {ir: circuit.ir, proverKey, verifierKey}),
    signal: AbortSignal.timeout(120_000)});
  return {status: response.status, body: Buffer.from(await response.arrayBuffer())};
}

/**
 * Prove one witness with the loopback proof server, which verifies the proof with the verifier key
 * that it gets. The server must refuse the same witness with the verifier key of another circuit.
 */
export async function prove(circuit, witness, proverPath, verifierPath, otherVerifierPath) {
  const server = new URL(process.env.NOCTIUM_PROOF_SERVER ?? 'http://127.0.0.1:26300');
  assert.ok(['http:', 'https:'].includes(server.protocol) &&
    ['127.0.0.1', 'localhost', '[::1]'].includes(server.hostname) &&
    !server.username && !server.password, 'relation proving requires a loopback proof server');
  const [proverKey, verifierKey, otherVerifierKey] =
    await Promise.all([proverPath, verifierPath, otherVerifierPath].map(path => readFile(path)));
  assert.ok(!verifierKey.equals(otherVerifierKey), 'the other verifier key is the same key');
  const {status, body} = await request(server, circuit, witness, proverKey, verifierKey);
  assert.equal(status, 200, `proof server HTTP ${status}: ${body.toString().slice(0, 2048)}`);
  assert.ok(body.length > 0, 'the proof server returned an empty proof');
  const refusal = await request(server, circuit, witness, proverKey, otherVerifierKey);
  assert.equal(refusal.status, 400,
    `proof server HTTP ${refusal.status} for the verifier key of another circuit`);
  assert.match(refusal.body.toString(), /Invalid outer proof/);
  return body;
}
