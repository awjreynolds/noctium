import { isDeepStrictEqual } from 'node:util';

const MEASURED = ['returned', 'state', 'actions', 'failed', 'types', 'output', 'events'];
const PUBLISHED = 'published arguments';

const outside = ({ length, largest }, value) =>
  length ? value.length !== 2 * length : value < 0n || value > largest;

function contextOf(contract, sequence, index) {
  const step = sequence.steps[index - 1];
  const [types, values] = step ? [contract.entries[step.entry].types, step.inputs]
    : [contract.constructor.types, sequence.deploy];
  const names = Object.keys(types);
  const wrong = names.findIndex(name => outside(types[name], values[name]));
  return {
    phase: step ? 'call' : 'constructor', entry: step?.entry ?? 'Contract state constructor',
    contract: contract.twin ?? contract.name, place: `${contract.name}.${step?.entry}`,
    argument: String(wrong + 1), name: names[wrong],
  };
}

function fits(pattern, text, context) {
  const found = text.match(new RegExp(pattern));
  return found && Object.entries(found.groups ?? {})
    .every(([name, value]) => context[name] === value);
}

function listed(differences, compact, noctium, context) {
  return differences.find(row => row.compact &&
    (!row.entries || row.entries.includes(context.place)) &&
    (!row.sameOperation || (compact.failed && noctium.failed)) &&
    fits(row.compact, compact.text, context) && fits(row.noctium, noctium.text, context))?.name;
}

/** Returns the parts in which two answers differ, and the name of a listed difference. */
export function difference(compact, noctium, differences, context) {
  if (compact === undefined || noctium === undefined) return { parts: ['number of answers'] };
  if (compact.accepted !== noctium.accepted) return { parts: ['verdict'] };
  const parts = MEASURED.filter(part => !isDeepStrictEqual(compact[part], noctium[part]));
  if (noctium.published === false) return { parts: [PUBLISHED, ...parts] };
  if (noctium.published) return { parts, name: PUBLISHED };
  if (compact.text === noctium.text) return { parts };
  const name = listed(differences, compact, noctium, context);
  return name ? { parts, name } : { parts: ['text', ...parts] };
}

function describe(contract, sequence, index, parts, [compact, noctium]) {
  const step = sequence.steps[index - 1];
  const call = step ? `${step.entry} (call ${index})` : 'deployment';
  const tell = answer => JSON.stringify(answer && Object.fromEntries(
    ['accepted', 'text', ...parts].map(part => [part, answer[part]])));
  return `${contract.name} ${call}, list "${sequence.rule}": ${parts.join(', ')}\n` +
    `  Compact ${tell(compact)}\n  Noctium ${tell(noctium)}`;
}

/** Compares all answers of both sides and returns counts for each entry and what is unlisted. */
export function compare(contract, sequences, compact, noctium, differences) {
  const counts = Object.fromEntries(['constructor', ...Object.keys(contract.entries)]
    .map(name => [name, { calls: 0, accepted: 0,
      refused: { circuit: 0, host: 0, source: 0 }, listed: {}, texts: [] }]));
  const unlisted = [];
  for (const [place, sequence] of sequences.entries()) {
    const sides = [compact[place], noctium[place]];
    const due = sides[0][0]?.accepted ? sequence.steps.length + 1 : 1;
    for (let index = 0; index < Math.max(due, ...sides.map(side => side.length)); index += 1) {
      const answers = sides.map(side => side[index]);
      const entry = sequence.steps[index - 1]?.entry ?? 'constructor';
      const { parts, name } = difference(
        ...answers, differences, contextOf(contract, sequence, index));
      const count = counts[entry];
      count.calls += 1;
      if (answers[1]?.accepted) count.accepted += 1;
      else if (answers[1]) count.refused[answers[1].by] += 1;
      if (name) count.listed[name] = (count.listed[name] ?? 0) + 1;
      else if (answers[1]?.text) count.texts.push(answers[1].text);
      if (parts.length) {
        unlisted.push({ entry, parts, text: describe(contract, sequence, index, parts, answers) });
      }
    }
  }
  for (const count of Object.values(counts)) count.texts = [...new Set(count.texts)].sort();
  return { counts, unlisted };
}

/** Returns the calls that were made to break one check and were refused with another text. */
export function missedChecks(contract, sequences, answers) {
  return sequences.flatMap(({ expected }, place) => {
    if (!expected || answers[place][expected.answer]?.text === expected.text) return [];
    const found = answers[place][expected.answer]?.text ?? 'accepted';
    return [`${contract.name}: the call for "${expected.text}" gave "${found}"`];
  });
}

const STATED = /^\s*assert\b.*,\s*"([^"]+)"\s*$|^\s*assert\(.*,\s*"([^"]+)"\);\s*$/;

/** Returns the texts of all checks in a source, in their order. */
export const statedChecks = source =>
  source.split('\n').map(line => line.match(STATED)).filter(Boolean)
    .map(([, noctium, compact]) => noctium ?? compact);
