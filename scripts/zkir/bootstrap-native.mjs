// Build the independent upstream ZKIR CLI. Requires Rust 1.100.0, Git, and a native C toolchain.
import { spawn } from 'node:child_process';
import { access, copyFile, mkdir, readFile, writeFile } from 'node:fs/promises';
import { resolve, join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { createHash } from 'node:crypto';
import { homedir } from 'node:os';

const [requestedDirectory, ...rest] = process.argv.slice(2);
if (!requestedDirectory || requestedDirectory.startsWith('-') || rest.length)
  throw new Error('usage: node scripts/zkir/bootstrap-native.mjs OUTPUT_DIRECTORY');
const { releases } = JSON.parse(await readFile(new URL('../../midnight-releases.json', import.meta.url)));
const release = releases.find(({ name }) => name === 'zkir');
const { repository, commit: revision, version: requestedVersion } = release;
const cliVersion = release.crates['midnight-zkir'];
const rust = '1.100.0';
const directory = resolve(requestedDirectory);
const source = resolve(process.env.NOCTIUM_ZKIR_SOURCE ?? join(directory, 'source'));
const cargo = process.env.NOCTIUM_CARGO ?? 'cargo';
const env = { ...process.env, CARGO_BUILD_JOBS: process.env.CARGO_BUILD_JOBS ?? '4' };
function run(command, args, cwd, capture = false) {
  return new Promise((resolvePromise, reject) => {
    const child = spawn(command, args, { cwd, env, stdio: ['ignore', capture ? 'pipe' : 'inherit', 'inherit'] });
    let result = '';
    if (capture) child.stdout.on('data', (chunk) => { result += chunk; });
    child.on('error', reject);
    child.on('close', (code, signal) => code === 0 ? resolvePromise(result.trim()) : reject(new Error(`${command} failed (${signal ?? code})`)));
  });
}
const digest = async (path) => createHash('sha256').update(await readFile(path)).digest('hex');
async function cacheRoot() {
  // The pinned tool does not depend on the checkout, so worktrees share its build.
  const named = env.CARGO_TARGET_DIR !== env.NOCTIUM_DEFAULT_CARGO_TARGET;
  if (env.CARGO_TARGET_DIR && named) return resolve(source, env.CARGO_TARGET_DIR);
  if (env.NOCTIUM_CHECKOUT) return resolve(env.NOCTIUM_CHECKOUT, 'runtime/target');
  const checkout = fileURLToPath(new URL('../../', import.meta.url));
  try {
    await access(join(checkout, '.git'));
  } catch (error) {
    if (error.code !== 'ENOENT') throw error;
    return join(checkout, 'runtime/target');
  }
  const common = await run('git', ['rev-parse', '--path-format=absolute', '--git-common-dir'], checkout, true);
  return join(dirname(common), 'runtime/target');
}
await mkdir(directory, { recursive: true });
try { await access(join(source, '.git')); }
catch {
  await run('git', ['clone', '--filter=blob:none', '--no-checkout', repository, source], directory);
  await run('git', ['checkout', '--detach', revision], source);
}
if (await run('git', ['rev-parse', 'HEAD'], source, true) !== revision) throw new Error('ZKIR source is not the pinned official revision');
if (await run('git', ['status', '--porcelain', '--untracked-files=no'], source, true)) throw new Error('Refusing modified ZKIR source');
// Two revisions can publish the same package version and binary name. A shared Cargo
// fingerprint could then reuse the executable of the other revision.
const target = join(await cacheRoot(), 'zkir', revision);
env.CARGO_TARGET_DIR = target;
env.CARGO_BUILD_BUILD_DIR = env.CARGO_BUILD_BUILD_DIR
  ? resolve(source, env.CARGO_BUILD_BUILD_DIR, 'zkir', revision) : target;
const cargoHome = resolve(env.CARGO_HOME ?? join(homedir(), '.cargo'));
env.CARGO_ENCODED_RUSTFLAGS = [[target, '/target'], [cargoHome, '/cargo']]
  .map(([path, name]) => `--remap-path-prefix=${path}=${name}`).join('\x1f');
await run(cargo, [`+${rust}`, 'build', '--release', '--locked', '--package', 'midnight-zkir', '--features', 'binary'], source);
await mkdir(join(directory, 'bin'), { recursive: true });
const binary = join(directory, 'bin', process.platform === 'win32' ? 'zkir.exe' : 'zkir');
await copyFile(join(target, 'release', process.platform === 'win32' ? 'zkir.exe' : 'zkir'), binary);
const version = await run(binary, ['--version'], directory, true);
if (version !== `midnight-zkir ${cliVersion}`) throw new Error(`Unexpected native compiler version: ${version}`);
const manifest = { repository, revision, rust, host: `${process.platform}-${process.arch}`, requestedVersion,
  releaseLabel: requestedVersion, expectedCliVersion: cliVersion, version, binary,
  binarySha256: await digest(binary), cargoLockSha256: await digest(join(source, 'Cargo.lock')),
  command: 'cargo +1.100.0 build --release --locked --package midnight-zkir --features binary' };
await writeFile(join(directory, 'build-manifest.json'), JSON.stringify(manifest, null, 2) + '\n');
console.log(JSON.stringify(manifest, null, 2));
