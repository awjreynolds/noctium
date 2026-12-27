import { execFileSync } from 'node:child_process';
import { writeFileSync } from 'node:fs';
import { checkout, params } from './stack.mjs';

const manifest = 'runtime/Cargo.toml';
export const profile = 'profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json';

export const run = (command, args, options = {}) =>
  execFileSync(command, args, { cwd: checkout, stdio: ['ignore', 'inherit', 'inherit'], ...options });
export const read = (command, args, options) =>
  run(command, args, { stdio: ['ignore', 'pipe', 'inherit'], encoding: 'utf8', ...options });
export const env = { ...process.env, MIDNIGHT_PP: params };
export const cargo = (command, ...args) =>
  ['+1.100.0', command, '--locked', '--manifest-path', manifest, '--features', 'localnet', ...args];

/** The commit of a checkout without changes. */
export function commit() {
  run('python3', ['-B', 'scripts/cargo_target.py']);
  const changed = read('git', ['status', '--porcelain', '--untracked-files=no']).trim();
  if (changed) throw new Error(`Commit these changes before a recorded run:\n${changed}`);
  return read('git', ['rev-parse', 'HEAD']).trim();
}

/** Compile a contract and build what a run needs, without a stack. */
export function prepare(work, source) {
  run('python3', ['-B', 'scripts/cargo_target.py']);
  run('lake', ['exe', 'noctium', 'compile', source, '--emit', 'ledger', '--output', `${work}/compiled`]);
  run(process.execPath, ['scripts/zkir/bootstrap-native.mjs', `${work}/zkir`]);
  run('cargo', cargo('build', '--bin', 'noctium-bundle'));
  const output = read('cargo', cargo('test', '--lib', '--no-run', '--message-format=json'), { env });
  return preparedTestExecutable(output);
}

export function preparedTestExecutable(output) {
  let events;
  try {
    events = output.split('\n').filter(Boolean).map((line) => JSON.parse(line));
  } catch {
    throw new Error('Cargo emitted non-JSON test build output');
  }
  const candidates = events.filter(({ reason, target, profile, executable }) =>
    reason === 'compiler-artifact' && target?.name === 'noctium_runtime' && profile?.test === true && executable);
  if (candidates.length !== 1) throw new Error(`Cargo reported ${candidates.length} runtime test executables`);
  return candidates[0].executable;
}

/** The digest of the built compiler, for a source without changes. */
export const builtCompiler = (source) =>
  JSON.parse(read('python3', ['-B', 'scripts/compiler_identity.py', 'built', source, profile])).compilerDigest;

/** Make the bundle of one entry. Returns the digest of its manifest. */
export function bundle(work, source, entry, compilerDigest, output) {
  const files = [
    ['source', source, `${checkout}/${source}`],
    ['profile', 'target.json', `${checkout}/${profile}`],
    ['metadata', 'noctium.json', `${work}/compiled/noctium.json`],
    ['abi', 'noctium_native.h', `${checkout}/runtime/include/noctium_native.h`],
    ['toolchain', 'native-zkir.json', `${work}/zkir/build-manifest.json`],
    ['circuit', `${entry}.zkir`, `${work}/compiled/${entry}.zkir`],
    ['plan', `${entry}.impact.json`, `${work}/compiled/${entry}.impact.json`],
  ].map(([role, name, input]) => ({ role, name, input }));
  writeFileSync(`${work}/recipe.json`, JSON.stringify({ schemaVersion: 2, compilerDigest, files }));
  const assembled = read('cargo', cargo('run', '--quiet', '--bin', 'noctium-bundle', '--', 'assemble',
    `${work}/recipe.json`, output), { env });
  return JSON.parse(assembled).manifestSha256;
}
