import { execFileSync } from 'node:child_process';
import { readFileSync, writeFileSync } from 'node:fs';
import { delimiter, dirname, join } from 'node:path';
import { ROOT } from './inventory.mjs';
import { ledgerValues, publicActions } from './public-actions.mjs';
import { mapReads, writtenAt } from './source-text.mjs';

/** The arguments that each entry publishes, by a reviewed list. */
export const PUBLIC = JSON.parse(
  readFileSync(join(import.meta.dirname, 'public.json'), 'utf8'));
const NOCTIUM = join(ROOT, '.lake/build/bin/noctium');
const TARGET = execFileSync('bash',
  ['-euc', 'source scripts/cargo-target.sh "$PWD"; printf %s "$CARGO_TARGET_DIR"'],
  { encoding: 'utf8', cwd: ROOT });
const REPLAY = join(TARGET, 'debug/noctium-replay');
const LARGE = { encoding: 'utf8', cwd: ROOT, maxBuffer: 2 ** 30 };

function run(program, options, more = {}) {
  try {
    return execFileSync(program, options, { ...LARGE, ...more });
  } catch (error) {
    if (error.status === undefined) throw error;
    throw new Error(`${program} ${options[0]}: ${error.stdout}${error.stderr}`);
  }
}

const given = types => Object.entries(types).map(([name, type]) =>
  `(${name} := ← ${type.length ? 'bytes' : 'number'} arguments "${name}")`).join(' ');

function driver({ name, constructor, entries }, calls, answers) {
  const deployment = given(constructor.types);
  const actions = Object.entries(entries).map(([entry, { types }]) =>
    `    | "${entry}" => return ${name}.${entry} ${given(types)}`);
  return `import Contract
import Calls
open Noctium.Testing UsualContracts
test_interface ${name}

def subject : Subject ${name} where
  deploy arguments := do ${name}.deploy ${deployment}
  refuseDeploy arguments := do ${name}.refuseDeploy ${deployment}
  action entry arguments := do
    match entry with
${actions.join('\n')}
    | _ => throw s!"unknown entry {entry}"

def main : IO Unit := run subject ${JSON.stringify(calls)} ${JSON.stringify(answers)}
`;
}

const sent = value => typeof value === 'bigint' ? String(value) : [...Buffer.from(value, 'hex')];
const inputs = values =>
  Object.fromEntries(Object.entries(values).map(([name, value]) => [name, sent(value)]));

/** Compiles the shared Lean program for the call lists and returns the Lean search path. */
export function prepareLean(scratch) {
  const search = run('lake', ['env', 'printenv', 'LEAN_PATH']).trim();
  run('lake', ['env', 'lean', '-o', join(scratch, 'Calls.olean'),
    join(import.meta.dirname, 'Calls.lean')]);
  return search;
}

/** Compiles a Noctium contract and returns its output with the seconds that it took. */
export function compileNoctium(contract, scratch) {
  const source = join(ROOT, contract.noctium);
  const artifacts = join(scratch, 'artifacts');
  const started = performance.now();
  run(NOCTIUM, ['compile', source, '--output', artifacts]);
  const seconds = (performance.now() - started) / 1000;
  run('lake', ['env', 'lean', `--root=${dirname(source)}`, '-o', join(scratch, 'Contract.olean'),
    source]);
  return { artifacts, scratch, seconds };
}

function plain(value) {
  if (Array.isArray(value)) {
    return value.map(([key, entry]) => [plain(key), plain(entry)]).sort();
  }
  return value.kind === 'bytes' ? Buffer.from(value.values).toString('hex') : String(value);
}

/** Returns the fields of a state that the native runtime decoded, in plain text. */
export const stored = fields => Object.fromEntries(
  Object.keys(fields).sort().map(name => [name, plain(fields[name])]));

const UNPREPARED = 'map key already present (source mismatch). The source stopped at an earlier assertion.';

function refusedBy(row, judged) {
  if (!judged?.failed) return row.preparationRefusal ? 'host' : 'circuit';
  if (judged.failed.includes(UNPREPARED)) return 'source';
  throw new Error(`${row.contract}.${row.operation}: ${judged.failed}`);
}

/** Returns the text of an argument that a call publishes. */
export function publishedText(value) {
  if (typeof value === 'string') return `Bytes 32 0x${value.replace(/(00)+$/, '')}`;
  const digits = value.toString(16);
  const bytes = Buffer.from(digits.padStart(digits.length + digits.length % 2, '0'), 'hex');
  return `field 0x${value ? bytes.reverse().toString('hex') : ''}`;
}

/** Splits off the public arguments and says whether a call shows all of them first. */
export function withoutPublished(actions, values) {
  const expected = values.map(publishedText);
  if (!expected.length) return { actions };
  const published = expected.every((text, index) =>
    actions[index]?.[0] === 'read' && actions[index][1] === text && actions[index][2] === text);
  return { published, actions: published ? actions.slice(expected.length) : actions };
}

const bytesOf = value => publishedText(value).split('0x')[1];

function failedRead(source, { operation, preparationRefusal, refusalSite }, step) {
  if (preparationRefusal !== 'missingKey') return {};
  const [map, key] = mapReads(source, operation)[refusalSite.number - 1];
  if (map !== refusalSite.field) throw new Error(`${operation}: ${map} is not the failed map`);
  return { failed: { read: map, key: bytesOf(step.inputs[key]) } };
}

function failedCast(source, text) {
  const [, line] = text.match(/^A cast, sum or product exceeds .*\n.*\.lean:(\d+):\d+/) ?? [];
  return line ? { failed: writtenAt(source, Number(line)) } : {};
}

function answer({ row, message, stopped }, judged, before, { source, step, published }) {
  if (stopped) {
    return { accepted: false, text: stopped, state: before, by: 'source',
      ...failedCast(source, stopped) };
  }
  if (judged?.failed && !row.refused) throw new Error(JSON.stringify([judged, row]));
  if (row.deployed) return { accepted: true, state: stored(row.after) };
  if (row.refusedDeployment) {
    const text = message.replace(/^Deployment refused: (.*) at .*$/, '$1');
    return { accepted: false, text, by: 'host' };
  }
  if (row.refused) {
    const by = refusedBy(row, judged);
    return { accepted: false, text: message, state: stored(row.after), by,
      ...failedRead(source, row, step) };
  }
  return {
    accepted: true, returned: Object.values(row.outputs).map(plain), state: stored(row.after),
    ...withoutPublished(publicActions(judged.program), published), ...ledgerValues(judged),
  };
}

/** Returns the answers of the source and of its compiled circuit, which must agree. */
export function noctiumAnswers(contract, sequences, { artifacts, scratch }, search) {
  const [calls, answers, program] = ['calls.json', 'answers.json', 'Driver.lean']
    .map(name => join(scratch, name));
  writeFileSync(calls, JSON.stringify(sequences.map(({ deploy, steps }) => ({
    deploy: inputs(deploy), steps: steps.map(step => ({ ...step, inputs: inputs(step.inputs) })),
  }))));
  writeFileSync(program, driver(contract, calls, answers));
  const path = [scratch, dirname(scratch), search].join(delimiter);
  run('lake', ['env', 'lean', '--run', program], { env: { ...process.env, LEAN_PATH: path } });
  const played = JSON.parse(readFileSync(answers, 'utf8'));
  const rows = played.flat().filter(({ row }) => row).map(({ row }) => row);
  const programs = JSON.parse(run(REPLAY, ['replay', artifacts, '--transcripts'],
    { input: JSON.stringify(rows) }));
  const source = readFileSync(join(ROOT, contract.noctium), 'utf8');
  return played.map((list, place) => {
    let before;
    return list.map((one, index) => {
      const step = sequences[place].steps[index - 1];
      const published = step && PUBLIC[`${contract.name}.${step.entry}`]
        .map(name => step.inputs[name]);
      const next = answer(one, one.row && programs.shift(), before, { source, step, published });
      before = next.state;
      return next;
    });
  });
}

/** Returns k and rows of each entry of a compiled Noctium contract. */
export function noctiumSizes({ name, entries }, { artifacts }) {
  const said = run(REPLAY, ['cost', artifacts]);
  return Object.fromEntries(Object.keys(entries).map(entry => {
    const [, rows, k] = said.match(new RegExp(`^${name}\\.${entry} rows=(\\d+) k=(\\d+)`, 'm'));
    return [entry, { k: Number(k), rows: Number(rows) }];
  }));
}
