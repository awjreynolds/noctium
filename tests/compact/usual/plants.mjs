import { valuePlants } from './value-plants.mjs';

const CHECK = /^\s*assert\(.*\);$/;
const LIMIT = /(\w+) ([<>]=?) (\w+)/;
const TIME = /(blockTime(?:Lt|Gte))\((\w+)\)/;
const WRITE = /^\s*(\w+\.insert\(.*\)|\w+ = .*|emit\(.*\));$/;

function moved(line, up) {
  if (TIME.test(line)) return line.replace(TIME, `$1($2 ${up ? '+' : '-'} 1 as Uint<64>)`);
  return line.replace(LIMIT, (_, value, sign, limit) => {
    if (/^\d+$/.test(limit)) return `${value} ${sign} ${BigInt(limit) + (up ? 1n : -1n)}`;
    return up ? `${value} ${sign} ${limit} + 1` : `${value} + 1 ${sign} ${limit}`;
  });
}

function changesOf(line) {
  if (EVENT.test(line)) return ['event removed', 'other event'];
  if (RESULT.test(line)) return ['result changed'];
  if (!CHECK.test(line)) return [];
  if (!TIME.test(line) && !LIMIT.test(line)) return ['check removed'];
  const lowest = line.match(LIMIT)?.[3] === '0';
  return ['check removed', 'limit one higher', ...(lowest ? [] : ['limit one lower'])];
}

const EVENT = /^\s*emit\(Paused \{\}\);$/;
const RESULT = /^(\s*return )(.*);$/;
const REFUSAL = ['verdict', 'text'];

const CHANGE = {
  'check removed': () => '',
  'limit one higher': line => moved(line, true),
  'limit one lower': line => moved(line, false),
  'event removed': () => '',
  'other event': line => line.replace('Paused', 'Unpaused'),
  'result changed': line => line.replace(RESULT, '$1($2 + 1) as Uint<32>;'),
};

const shows = line => {
  if (CHECK.test(line)) return REFUSAL;
  return [RESULT.test(line) ? 'returned' : 'events'];
};

const KEY = /\.(lookup|member|insert)\((disclose\(\w+\)|\w+)/g;
const NUMBER = /(?:(\w+): |\bas )Uint<(\d+)>/g;
const ANY = ['verdict', 'text', 'failed', 'returned', 'state', 'actions'];

const edited = (line, { index, 0: found }, text) =>
  line.slice(0, index) + text + line.slice(index + found.length);

const wrongKeys = (line, { missing, other }) => [...line.matchAll(KEY)].flatMap(match => {
  const [, use, name] = match;
  return [['wrong key', other], ['wrong key for one account',
    `(${name} == ${missing} ? ${other} : ${name})`]]
    .map(([plant, wrong]) => (
      { plant: `${plant} in ${use}`, shows: ANY, line: edited(line, match, `.${use}(${wrong}`) }));
});

const narrower = declared =>
  [...new Set([8, 16, 32, declared - 1])].filter(width => width < declared);

const narrowed = line => [...line.matchAll(NUMBER)].flatMap(match => {
  const [found, name, declared] = match;
  return narrower(Number(declared)).map(width => ({
    plant: `number in ${name ?? 'a cast'} narrowed to ${width} bits`, shows: REFUSAL,
    line: edited(line, match, found.replace(/<\d+>/, `<${width}>`)),
  }));
});

function keyAndNumberPlants(lines, keys) {
  let within = '';
  return lines.flatMap((line, index) => {
    if (/^(export circuit|constructor)\b/.test(line)) within = 'arguments';
    const found = within ? [...narrowed(line), ...wrongKeys(line, keys)] : [];
    if (within === 'arguments' && /\{$/.test(line)) within = 'body';
    if (line === '}') within = '';
    return found.map(({ line: changed, ...plant }) => ({
      ...plant, line: index + 1, text: line.trim(),
      source: lines.with(index, changed).join('\n'),
    }));
  });
}

/** Returns copies of a twin with one planted difference in each. */
export function plants(source, keys) {
  const lines = source.split('\n');
  const entries = lines.findIndex(line => /^export circuit/.test(line));
  const wrongValues = [...keyAndNumberPlants(lines, keys), ...valuePlants(lines)];
  return [...wrongValues, ...lines.flatMap((line, index) => {
    const at = { line: index + 1, text: line.trim() };
    if (index < entries && !CHECK.test(line)) return [];
    const changed = changesOf(line).map(plant => ({
      ...at, plant, shows: shows(line),
      source: lines.with(index, CHANGE[plant](line)).join('\n'),
    }));
    const next = lines[index + 1] ?? '';
    if (index < entries || !WRITE.test(line) || !WRITE.test(next)) return changed;
    return [...changed, {
      ...at, plant: 'two writes swapped', shows: ['actions'],
      source: lines.with(index, next).with(index + 1, line).join('\n'),
    }];
  })];
}
