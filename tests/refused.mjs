import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const crash = new RegExp(readFileSync(new URL('crash-reports.txt', import.meta.url), 'utf8').trim());

/** Require exit code 1 and no report of a crash from a finished run. */
export function refused(run, message) {
  const output = run.stdout + run.stderr;
  assert.equal(run.status, 1, `${message}\n${output}`);
  assert.doesNotMatch(output, crash);
}
