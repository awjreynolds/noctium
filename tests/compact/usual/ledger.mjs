import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync }
  from 'node:fs';
import { join, resolve } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { callTwin, compileTwin, deployTwin, installedState } from './compact-side.mjs';
import { difference } from './compare.mjs';
import { CONTRACTS } from './contracts.mjs';
import { ROOT, changedInputs, ledgerInventory } from './inventory.mjs';
import { PUBLIC, stored, withoutPublished } from './noctium-side.mjs';
import { PLANNED } from './planned.mjs';
import { publicActions } from './public-actions.mjs';
import { LEDGER } from './table.mjs';

const TYPES = { unit: [], UInt32: ['Bytes 4'] };
const EVENTS = { 8: 'paused' };
const contractOf = name => CONTRACTS.find(contract => contract.name === name);
const given = value => value.kind === 'bytes'
  ? Buffer.from(value.values).toString('hex') : BigInt(value);

function inputsOf({ id, contract, entry, inputs }) {
  const { types } = entry ? contractOf(contract).entries[entry] : contractOf(contract).constructor;
  assert.deepEqual(Object.keys(inputs).sort(), Object.keys(types).sort(), `${id}: arguments`);
  return Object.fromEntries(Object.entries(inputs).map(([name, value]) => [name, given(value)]));
}

const eventOf = ({ version, tag, payload }) =>
  [version, EVENTS[tag] ?? `kind ${tag}`, `Bytes ${payload.length / 2} 0x${payload}`];

function shown({ host, sealed, event }, place, inputs) {
  const program = sealed.program.filter(step => !step.noop);
  return {
    accepted: true, returned: host.outputWords, types: TYPES[host.type] ?? [host.type],
    output: host.atoms.map(atom => `0x${atom}`), events: event ? [eventOf(event)] : [],
    ...withoutPublished(publicActions(program), PUBLIC[place].map(name => inputs[name])),
  };
}

/** Returns what a saved network run shows of each deployment and call, in its order. */
export function ledgerCalls(steps, rows, refusals = PLANNED.refusals) {
  assert.deepEqual(rows.map(({ id }) => id), steps.map(({ id }) => id), 'other saved calls');
  const lanes = {};
  return steps.map((step, index) => {
    const row = rows[index];
    const inputs = inputsOf(step);
    const place = step.entry && `${step.contract}.${step.entry}`;
    const before = lanes[step.lane];
    const accepted = Boolean(row.receipt);
    const state = stored(row.state);
    const bytes = row.receipt?.contractState ?? before?.bytes;
    lanes[step.lane] = { bytes, id: row.sealed.id, sha256: row.stateSha256 };
    const { id, contract, entry } = step;
    const call = { id, expected: refusals[id], contract, entry, place, inputs, bytes,
      before: before?.bytes, unchanged: before?.sha256 === row.stateSha256,
      time: (row.inclusion ?? row.refusal.before).time };
    if (!place) return { ...call, answer: { accepted, state } };
    if (before.id === row.sealed.id) return { ...call, again: true, answer: { accepted, state } };
    const proved = shown(row, place, inputs);
    if (accepted) return { ...call, answer: { ...proved, state } };
    return { ...call, answer: { accepted, state }, proved: { ...proved, time: row.proof.time } };
  });
}

function requireRefusal({ id, expected }, { accepted, asserted, text }) {
  if (accepted || (asserted && text === expected)) return;
  const kind = asserted ? 'assertion' : 'error';
  throw new Error(`${id}: Compact's JavaScript stopped with the ${kind} "${text}", ` +
    (expected ? `expected the assertion "${expected}"` : 'expected no refusal'));
}

/** Returns the parts in which Compact's answers to one saved call differ from the ledger's. */
export function ledgerDifferences(call, compact) {
  const parts = [];
  const found = (one, other, name = '') => difference(one, other, [], {}).parts
    .forEach(part => parts.push(`${name}${part}`));
  if (call.again) {
    if (call.answer.accepted) parts.push('one transaction accepted twice');
  } else {
    requireRefusal(call, compact.answer);
    const { text: _, ...answer } = compact.answer;
    found(answer, call.answer);
  }
  if (call.proved) {
    requireRefusal(call, compact.proved);
    const { time: _, ...proved } = call.proved;
    const { state: __, ...before } = compact.proved;
    found(before, proved, 'as proved: ');
  }
  if (!call.answer.accepted && !call.unchanged) parts.push('state after a refusal');
  found({ accepted: true, state: compact.installed }, { accepted: true, state: call.answer.state },
    'stored bytes: ');
  return parts;
}

const unseen = () => ({ calls: 0, accepted: 0, refused: 0, sentAgain: 0, different: 0 });

/** Returns the counts for each entry, and a text for each difference. */
export function judgeLedger(calls, answers) {
  const entries = Object.fromEntries(CONTRACTS.flatMap(({ name, entries: own }) =>
    Object.keys(own).map(entry => [`${name}.${entry}`, unseen()])));
  const problems = [];
  for (const [index, call] of calls.entries()) {
    const parts = ledgerDifferences(call, answers[index]);
    const count = entries[call.place];
    if (call.again) count.sentAgain += 1;
    else if (count) {
      count.calls += 1;
      count[call.answer.accepted ? 'accepted' : 'refused'] += 1;
    }
    if (!parts.length) continue;
    const hit = count ? [count] : Object.entries(entries)
      .filter(([place]) => place.startsWith(`${call.contract}.`)).map(([, one]) => one);
    for (const one of hit) one.different += 1;
    problems.push(`${call.id}: ${parts.join(', ')}\n  Compact ${JSON.stringify(answers[index])}\n` +
      `  Ledger ${JSON.stringify({ ...call.answer, proved: call.proved })}`);
  }
  for (const [place, { accepted }] of Object.entries(entries)) {
    if (!accepted) problems.push(`${place}: no saved call that the ledger accepted`);
  }
  return { entries, problems };
}

/** Returns the problem of a kept result that differs from this one with the same files, if any. */
export const claimProblems = (kept, inputs, entries) =>
  changedInputs(kept, inputs).length || isDeepStrictEqual(kept.entries, entries)
    ? [] : ['docs/compatibility/compact-ledger.json claims another result'];

async function compactAnswer(twin, call) {
  const contract = contractOf(call.contract);
  const installed = installedState(twin, call.bytes).fields;
  if (!call.place) return { ...await deployTwin(twin, contract, call.inputs), installed };
  const at = time => callTwin(twin, contract, installedState(twin, call.before).state,
    { entry: call.entry, inputs: call.inputs, time });
  if (call.again) return { installed };
  const { answer } = await at(call.time);
  return { answer, installed, ...call.proved && { proved: (await at(call.proved.time)).answer } };
}

async function compactAnswersTo(calls, tools, scratch) {
  symlinkSync(resolve(tools.runtime, '../..'), join(scratch, 'node_modules'));
  const twins = {};
  for (const { name, twin = name } of CONTRACTS) {
    twins[name] = await compileTwin(tools, join(import.meta.dirname, `${twin}.compact`),
      join(scratch, name));
  }
  const answers = [];
  for (const call of calls) {
    const { state: _, ...answer } = await compactAnswer(twins[call.contract], call);
    answers.push(answer);
  }
  return answers;
}

async function main([compiler, runtime, plan, saved, mode]) {
  const [steps, record] = [plan, saved].map(path => JSON.parse(readFileSync(path, 'utf8')));
  const calls = ledgerCalls(steps, record.capture.rows);
  const parent = join(ROOT, 'build/experiments');
  mkdirSync(parent, { recursive: true });
  const scratch = mkdtempSync(join(parent, 'usual-ledger-'));
  try {
    const answers = await compactAnswersTo(calls, { compiler, runtime }, scratch);
    const { entries, problems } = judgeLedger(calls, answers);
    const { commit, versions: { nodeLedger, targetLedger }, captureSha256 } = record;
    const inputs = ledgerInventory();
    if (mode === '--write') {
      const kept = { schemaVersion: 1, commit, nodeLedger, targetLedger, captureSha256, inputs,
        entries };
      writeFileSync(LEDGER, `${JSON.stringify(kept, null, 1)}\n`);
    } else {
      problems.push(...claimProblems(JSON.parse(readFileSync(LEDGER, 'utf8')), inputs, entries));
    }
    for (const [place, { calls: compared, accepted, refused, sentAgain, different }]
      of Object.entries(entries)) {
      console.log(`${place}: ${compared} calls, ${accepted} accepted, ${refused} refused, ` +
        `${sentAgain} sent again, ${different} different`);
    }
    for (const problem of problems) process.stderr.write(`${problem}\n`);
    if (problems.length) process.exitCode = 1;
  } finally {
    rmSync(scratch, { recursive: true });
  }
}

if (import.meta.main) await main(process.argv.slice(2));
