/**
 * Report every name in a JavaScript or TypeScript file that nothing in the file, the language or
 * its host defines, and every import of a name that its file does not export. Such a line stops
 * the program when it runs.
 *
 * usage: node scripts/check-unbound-names.mjs [CHECKOUT]
 * It needs `npm ci --prefix sdk/typescript --ignore-scripts`. FRAGMENTS names the files whose text
 * a replay adds to other files before it runs them. BROWSER_FILES may use the BROWSER_NAMES.
 */
import { execFileSync } from 'node:child_process';
import { existsSync, readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import path from 'node:path';

const HOME = path.resolve(import.meta.dirname, '..');
const ROOT = path.resolve(process.argv[2] ?? HOME);
const SDK = path.join(HOME, 'sdk/typescript');
const ts = createRequire(path.join(SDK, 'package.json'))('typescript');
const TESTS = 'sdk/typescript/test/';
const WORKER = 'sdk/web/tests/transaction-replay.mjs';
const FRAGMENTS = {
  [`${TESTS}park-accepted.mjs`]: [WORKER],
  [`${TESTS}park-exchanged.mjs`]: [WORKER],
  [`${TESTS}exchange-cases.mjs`]: [WORKER, `${TESTS}park-exchanged.mjs`],
};
const BROWSER_FILES = ['sdk/web/', 'runtime/web/', ...Object.keys(FRAGMENTS),
  `${TESTS}generated/private-claim-readback.ts`, `${TESTS}installed/browser.mjs`,
  `${TESTS}interrupt-browser-writer.mjs`];
const BROWSER_NAMES = new Set(['close', 'document', 'IDBDatabase', 'IDBObjectStore', 'IDBRequest',
  'IDBTransactionMode', 'indexedDB', 'location', 'postMessage', 'Worker', 'WorkerGlobalScope']);
const UNBOUND = new Set([2304, 2503, 2552, 2584, 2592, 2593, 2868, 18004]);
const NOT_EXPORTED = new Set([2305, 2459, 2614, 2724]);
const EXTENSIONS = ['js', 'cjs', 'mjs', 'ts', 'cts', 'mts', 'jsx', 'tsx'];

function sourceFiles() {
  const patterns = EXTENSIONS.map(name => `*.${name}`);
  const listed = execFileSync('git', ['ls-files', '-z', '--cached', '--others',
    '--exclude-standard', '--', ...patterns], { cwd: ROOT, encoding: 'utf8' });
  return listed.split('\0').filter(name => name && existsSync(path.join(ROOT, name)));
}

function read(name) {
  return readFileSync(path.join(ROOT, name), 'utf8');
}

function textBefore(name) {
  return (FRAGMENTS[name] ?? []).map(part => `${read(part)}\n`).join('');
}

function withoutSuppressions(text) {
  return text.replaceAll('@ts-', '@no-');
}

function compile(names) {
  const options = {
    allowJs: true, checkJs: true, noEmit: true, skipLibCheck: true, jsx: ts.JsxEmit.Preserve,
    target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.NodeNext, lib: ['lib.esnext.d.ts'],
    types: ['node'], typeRoots: [path.join(SDK, 'node_modules/@types')],
  };
  const files = new Map(names.map(name => [path.join(ROOT, name), name]));
  const host = ts.createCompilerHost(options, true);
  const load = host.getSourceFile;
  host.getSourceFile = (file, target, ...rest) => {
    const name = files.get(file);
    if (!name) return load(file, target, ...rest);
    const text = withoutSuppressions(textBefore(name) + read(name));
    return ts.createSourceFile(file, text, target, true);
  };
  return ts.createProgram([...files.keys()], options, host);
}

function faults(program, name) {
  const source = program.getSourceFile(path.join(ROOT, name));
  const start = textBefore(name).length;
  const firstLine = source.getLineAndCharacterOfPosition(start).line;
  const browser = BROWSER_FILES.some(known =>
    known.endsWith('/') ? name.startsWith(known) : name === known);
  const found = [];
  for (const row of program.getSemanticDiagnostics(source)) {
    const word = source.text.slice(row.start, row.start + row.length);
    const missing = NOT_EXPORTED.has(row.code);
    if (row.start < start || !(missing || UNBOUND.has(row.code))) continue;
    if (browser && BROWSER_NAMES.has(word)) continue;
    const line = source.getLineAndCharacterOfPosition(row.start).line - firstLine + 1;
    found.push(missing ? `${name}:${line}: no such export: ${word}`
      : `${name}:${line}: nothing defines ${word}`);
  }
  if (program.getSyntacticDiagnostics(source).some(row => row.code < 2000))
    found.push(`${name}: the file cannot be parsed, so its names are not checked`);
  return new Set(found);
}

const names = sourceFiles();
const program = compile(names);
const found = names.flatMap(name => [...faults(program, name)]);
if (found.length) {
  console.error(found.join('\n'));
  process.exitCode = 1;
} else {
  console.log(`Every name in ${names.length} JavaScript and TypeScript files is defined.`);
}
