import { mkdtemp, rm } from 'node:fs/promises';
import { isAbsolute, join } from 'node:path';
import { Worker, isMainThread, parentPort } from 'node:worker_threads';

const publicValue = String.raw`(?:[0-9a-f]{64}|\d{1,9})`;
const frame = String.raw`[\w-]+(?:\.[\w-]+)*\.m?js:\d+:\d+`;
export const causeLine = new RegExp(String.raw`^cause: [A-Za-z]{1,40}(?: \w{1,64})?` +
  `(?: expected ${publicValue} got ${publicValue})?(?: at ${frame}(?:, ${frame})*)?$`);

class PublicMismatch extends Error {
  name = 'PublicMismatch';
  constructor(subject, actual, expected) {
    super(subject);
    Object.assign(this, {subject, actual, expected});
    Error.captureStackTrace(this, requirePublic);
  }
}

export function requirePublic(subject, actual, expected) {
  if (actual !== expected) throw new PublicMismatch(subject, actual, expected);
}

export function describeCause(error) {
  if (!(error instanceof Error)) return 'cause: NotAnError';
  const known = ['AssertionError', 'TypeError', 'RangeError', 'SyntaxError', 'SdkError', 'PublicMismatch'];
  const name = known.includes(error.name) ? error.name : 'Error';
  const code = String(error.code);
  let line = `cause: ${name}`;
  if (error instanceof PublicMismatch) line += ` ${error.subject} expected ${error.expected} got ${error.actual}`;
  else if (/^(?:ERR_[A-Z_]+|E[A-Z]{2,15}|noctium_[A-Za-z_]+)$/.test(code) ||
    name === 'SdkError' && code === error.message && /^[a-z_]{1,40}$/.test(code)) line += ` ${code}`;
  const stack = String(error.stack);
  const start = stack.indexOf(error.message);
  const trace = start < 0 ? [] : stack.slice(start + error.message.length).split('\n').slice(1);
  const frames = trace.map(text => new RegExp(`^ +at .*/(${frame})\\)?$`).exec(text)?.[1]).filter(Boolean);
  if (frames.length) line += ` at ${frames.slice(0, 6).join(', ')}`;
  return causeLine.test(line) ? line : `cause: ${name}`;
}

function report({ result, error, cause }) {
  if (result) process.stdout.write(`${JSON.stringify(result)}\n`);
  else {
    process.stderr.write(`${error}\n${cause}\n`);
    process.exitCode = 1;
  }
}

async function runScratch(name, replay) {
  const work = process.env.NOCTIUM_REPLAY_WORK;
  if (!work || !isAbsolute(work)) throw new Error('NOCTIUM_REPLAY_WORK must be an absolute path');
  const scratch = await mkdtemp(join(work, `${name}.`));
  try {
    return await replay(scratch);
  } finally {
    await rm(scratch, { recursive: true, force: true });
  }
}

/** Run a replay in a worker. Only its result, or the stage and cause of its failure, is printed. */
export async function runWorker(url, name, replay, stage) {
  if (isMainThread) {
    const worker = new Worker(new URL(url), { stdout: true, stderr: true });
    worker.stdout.resume();
    worker.stderr.resume();
    worker.once('message', report);
    worker.once('error', error => report({ error: 'node_worker_failed', cause: describeCause(error) }));
    return;
  }
  try {
    parentPort.postMessage({ result: await runScratch(name, replay) });
  } catch (error) {
    parentPort.postMessage({ error: `node_${stage()}_failed`, cause: describeCause(error) });
  }
}
