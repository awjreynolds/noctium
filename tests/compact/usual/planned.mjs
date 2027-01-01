import { execFileSync } from 'node:child_process';
import { join } from 'node:path';
import { ROOT } from './inventory.mjs';

/** The assertion that refuses each planned refusal, and the planned counts of each entry. */
export const PLANNED = JSON.parse(execFileSync('python3',
  ['-B', join(ROOT, 'scripts/proofs/usual_plan.py')], { encoding: 'utf8' }));
