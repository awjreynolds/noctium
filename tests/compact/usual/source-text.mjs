const bare = source => source.replace(/\/-[\s\S]*?-\//g, '').split('\n')
  .filter(line => line.trim() && !/^\s*(--|\/\/)/.test(line));

/** Returns the number of lines without blank lines and comments. */
export const lines = source => bare(source).length;

/** Returns the names of the arguments that an entry marks as public, in their order. */
export function publicArguments(source, entry) {
  const all = bare(source).map(line => line.trim());
  const [, group] = all.map(line => line.match(/^entry (\w+) uses (\w+) where$/))
    .find(found => found?.[1] === entry).slice(1);
  const from = all.indexOf(`noctium_circuit ${group} where`) + 1;
  return all.slice(from, all.indexOf('end', from))
    .map(line => line.match(/^public (\w+) :/)?.[1]).filter(Boolean);
}

const WRITTEN = /(\w+)\.insert\(|\binsert (\w+)\[|^\s*(\w+) = |\bwrite (\w+) :=/;

/** Returns the entry around a line and the field that the line writes. */
export function writtenAt(source, line) {
  const all = source.split('\n').slice(0, line);
  const entry = all.map(text => text.match(/^(?:export circuit|\s*entry) (\w+)/)?.[1])
    .findLast(Boolean);
  return { entry, write: all.at(-1).match(WRITTEN)?.slice(1).find(Boolean) };
}

/** Returns the map and the key argument of each read of a map in an entry, in their order. */
export function mapReads(source, entry) {
  const all = bare(source).map(line => line.trim());
  const body = all.slice(all.findIndex(line => line.startsWith(`entry ${entry} `)));
  return body.slice(0, body.indexOf('end'))
    .map(line => line.match(/\bread (\w+)\[(\w+)\] as /)?.slice(1)).filter(Boolean);
}

/** Says whether an entry states the condition of an assert again on a line below it. */
export function form(source, entry) {
  const all = bare(source);
  const from = all.findIndex(line => line.trim().startsWith(`entry ${entry} `));
  const body = all.slice(from, from + all.slice(from).findIndex(line => line === '  end'));
  const asserted = [];
  for (const line of body.map(text => text.trim())) {
    if (asserted.some(condition => line.startsWith(`when ${condition} `))) {
      return 'condition repeated';
    }
    const [, condition] = line.match(/^assert (.*), "/) ?? [];
    if (condition) asserted.push(condition);
  }
  return 'stated once';
}

/** Returns the names of the entries that a source of either language declares, in their order. */
export const entryNames = source =>
  [...source.matchAll(/^(?:export circuit|  entry) (\w+)\b/gm)].map(([, name]) => name);
