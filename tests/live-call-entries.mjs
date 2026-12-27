import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { callEntries } from '../scripts/localnet/call-entries.mjs';

const require = createRequire(new URL('../scripts/zkir/package.json', import.meta.url));
const ledger = require('@midnightntwrk/ledger-v10');
const record = JSON.parse(readFileSync(new URL('../docs/development/sdk-layout-migration.json', import.meta.url)));
const { transactionId, contractAddress } = record.receipts[4];
const decode = (id, address) => callEntries(ledger, record.extrinsics.migration, id, address);
assert.deepEqual(decode(transactionId, contractAddress), ['migrate']);
assert.throws(() => decode('0'.repeat(64), contractAddress), /hash mismatch/);
assert.throws(() => decode(transactionId, '0'.repeat(64)), /Missing call/);
console.log('Finalized migration entry, transaction hash and contract address checked');
