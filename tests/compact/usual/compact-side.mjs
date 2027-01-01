import { execFile } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { promisify } from 'node:util';
import { ledgerValues, publicActions } from './public-actions.mjs';
import { writtenAt } from './source-text.mjs';

const start = promisify(execFile);
const WALLET = '00'.repeat(32);
const load = path => import(pathToFileURL(path).href);

let failedQuery;
let watched;

function watchQueries(context) {
  if (watched === context) return;
  watched = context;
  const { query } = context;
  context.query = function watchedQuery(...values) {
    try {
      return query.apply(this, values);
    } catch (error) {
      [failedQuery] = values;
      throw error;
    }
  };
}

/** Compiles a twin and returns its generated contract with the seconds that it took. */
export async function compileTwin({ compiler, runtime }, source, output) {
  const started = performance.now();
  await start(compiler, ['--feature-ledger-10', '--skip-zk', source, output]);
  const seconds = (performance.now() - started) / 1000;
  const generated = await load(join(output, 'contract/index.js'));
  const library = await load(resolve(runtime, 'dist/index.js'));
  watchQueries(library.QueryContext.prototype);
  return { generated, seconds, output, runtime: library, source: readFileSync(source, 'utf8') };
}

const argument = value => typeof value === 'string' ? Buffer.from(value, 'hex') : value;
function given(values, name) {
  if (values[name] === undefined) throw new Error(`no value for ${name}`);
  return values[name];
}

const passed = (types, values) => Object.keys(types)
  .map(name => argument(given(values, name)))
  .map(value => Buffer.isBuffer(value) ? new Uint8Array(value) : value);

function plain(value) {
  if (value instanceof Uint8Array) return Buffer.from(value).toString('hex');
  if (typeof value === 'object') {
    return [...value].map(([key, entry]) => [plain(key), plain(entry)]).sort();
  }
  return String(value);
}

function stored(twin, data) {
  const fields = twin.generated.ledger(data);
  return Object.fromEntries(Object.keys(fields).sort().map(name => [name, plain(fields[name])]));
}

const returned = result => Array.isArray(result) && !result.length ? [] : [plain(result)];

const keyBytes = ({ value }) => Buffer.from(value.value[0]);

function failure({ message }, { generated, source }, data) {
  const [, line] = message.match(/\.compact line (\d+) char \d+: cast /) ?? [];
  if (line) return { failed: writtenAt(source, Number(line)) };
  if (!failedQuery) return {};
  const [place, key] = failedQuery.filter(step => step.idx).flatMap(({ idx }) => idx.path);
  const names = Object.keys(generated.ledger(data));
  return { failed: {
    read: names[keyBytes(place)[0] ?? 0], key: key && keyBytes(key).toString('hex') } };
}

const REFUSALS = [
  /^failed assert: /, /^type error: /, /^Error: expected a cell, received null$/,
  /\.compact line \d+ char \d+: cast from Field or Uint value to smaller Uint value failed: /,
];
const refuses = ({ name, message }) =>
  name === 'CompactError' && REFUSALS.some(form => form.test(message));

const refusal = ({ message }) => ({
  accepted: false, asserted: message.startsWith('failed assert: '),
  text: message.replace(/^(Error|failed assert): /, ''),
});

/** Returns the answer of a twin to a deployment and, when it accepts, the state that it stores. */
export async function deployTwin({ generated, runtime }, contract, values) {
  try {
    const deployed = await new generated.Contract({}).initialState(
      runtime.createConstructorContext(null, WALLET),
      ...passed(contract.constructor.types, values));
    const state = deployed.currentContractState.data;
    return { state, answer: { accepted: true, state: stored({ generated }, state) } };
  } catch (error) {
    if (!refuses(error)) throw error;
    return { answer: refusal(error) };
  }
}

/** Returns the answer of a twin to one call from a state, and the state after it. */
export async function callTwin(twin, contract, state, step) {
  const { generated, runtime } = twin;
  const context = runtime.createCircuitContext({
    circuitId: step.entry, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: WALLET, contractState: state, privateState: null,
    time: step.time,
  });
  failedQuery = undefined;
  try {
    const done = await new generated.Contract({}).circuits[step.entry](context,
      ...passed(contract.entries[step.entry].types, step.inputs));
    const after = done.context.callContext.currentQueryContext.state;
    const [proof] = done.context.callProofDataTrace;
    return { state: after, answer: {
      accepted: true, returned: returned(done.result), state: stored(twin, after),
      actions: publicActions(proof.publicTranscript),
      ...ledgerValues({ ...proof, events: done.context.events }),
    } };
  } catch (error) {
    if (!refuses(error)) throw error;
    return { state, answer: { ...refusal(error), ...failure(error, twin, state),
      state: stored(twin, state) } };
  }
}

/** Returns the state in the bytes of a contract that a ledger stored, and its fields. */
export function installedState(twin, bytes) {
  const state = twin.runtime.ContractState.deserialize(new Uint8Array(bytes)).data;
  return { state, fields: stored(twin, state) };
}

async function play(twin, contract, sequence) {
  const deployed = await deployTwin(twin, contract, sequence.deploy);
  const answers = [deployed.answer];
  let { state } = deployed;
  if (!state) return answers;
  for (const step of sequence.steps) {
    const done = await callTwin(twin, contract, state, step);
    answers.push(done.answer);
    ({ state } = done);
  }
  return answers;
}

/** Returns the answers of a twin to all call lists. */
export async function compactAnswers(twin, contract, sequences) {
  const answers = [];
  for (const sequence of sequences) answers.push(await play(twin, contract, sequence));
  return answers;
}
