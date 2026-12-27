import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../../..');
const header = 'pragma language_version 0.30;\nimport CompactStandardLibrary;\n';

export async function withCompact(program, check) {
  const [compactc, runtimePath] = process.argv.slice(2);
  assert.ok(compactc && runtimePath,
    `usage: node tests/compact/${program}.mjs <compactc-0.38.0> <compact-runtime-0.23.0>`);
  assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
    /^0\.38\.0 \(d542da7d7/);
  const runtimeDirectory = resolve(runtimePath);
  const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
  assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
  assert.equal(runtimePackage.version, '0.23.0');

  const experiments = join(root, 'build/experiments');
  mkdirSync(experiments, { recursive: true });
  const scratch = mkdtempSync(join(experiments, `${program}-`));

  const run = (source, output, { flags = [], environment = {} } = {}) => {
    const { COMPACT_PATH: _, ...inherited } = process.env;
    const result = spawnSync(compactc,
      ['--feature-ledger-10', '--skip-zk', ...flags, source, output],
      { encoding: 'utf8', env: { ...inherited, ...environment } });
    return { output, status: result.status,
      message: (result.stderr + result.stdout).trim().replace(/\s+/g, ' ') };
  };
  const compile = (name, body, options) => {
    const source = join(scratch, `${name}.compact`);
    writeFileSync(source, header + body);
    return run(source, join(scratch, name), options);
  };
  const accepted = (name, body, options) => {
    const result = compile(name, body, options);
    assert.equal(result.status, 0, `${name}: ${result.message}`);
    return result.output;
  };
  const refused = (name, body, message) => {
    const result = compile(name, body);
    assert.equal(result.status, 255, `${name} was not refused`);
    assert.ok(result.message.includes(message), `${name}: ${result.message}`);
  };
  const load = output => {
    const link = join(output, 'node_modules/@midnightntwrk/compact-runtime-v2');
    mkdirSync(dirname(link), { recursive: true });
    symlinkSync(runtimeDirectory, link, 'dir');
    return import(pathToFileURL(join(output, 'contract/index.js')).href);
  };
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  try {
    const result = await check({ compactc, scratch, run, accepted, refused, load, runtime });
    console.log(JSON.stringify({ compiler: '0.38.0', runtime: runtimePackage.version, ...result }));
  } finally {
    rmSync(scratch, { recursive: true, force: true });
  }
}
