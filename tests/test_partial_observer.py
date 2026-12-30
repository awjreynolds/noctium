"""Check the partial event reader against a loopback RPC stub."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
NODE = """
const number = {toNumber: () => 1};
const hash = {toHex: () => '0x12'};
const fields = {txHash: '0x34'};
if (process.env.CASE === 'address') fields.contractAddress = '0x56';
const record = {
  phase: {isApplyExtrinsic: true, asApplyExtrinsic: {toNumber: () => 0}},
  event: {section: 'midnight', method: 'TxPartialSuccess', data: {toJSON: () => [fields]}},
};
const arg = {toU8a: (bare) => bare ? Buffer.from('abcd', 'hex') : Buffer.alloc(0)};
const applied = process.env.CASE === 'applied';
const events = applied ? [
  {...record, event: {...record.event, method: 'ContractCall',
    data: {toJSON: () => [{...fields, contractAddress: '0x56'}]}}},
  {...record, event: {...record.event, method: 'TxApplied'}},
] : [record];
const toHex = () => Buffer.from('midnight:transaction[').toString('hex');
const block = {extrinsics: [{hash, toHex, method: {args: [arg]}}]};
exports.WsProvider = class {
  async send(method, args) {
    if (method !== 'midnight_contractState' || args.join() !== '56,0x12') throw Error('wrong state request');
    return '0x7890';
  }
};
exports.ApiPromise = {create: async () => ({
  rpc: {
    chain: {getBlockHash: () => hash, getFinalizedHead: () => hash,
            getHeader: () => ({number}), getBlock: () => ({block})},
    state: {getRuntimeVersion: () => ({specVersion: number, transactionVersion: number})},
  },
  at: () => ({query: {system: {events: () => events}}}),
  disconnect() {},
})};
"""
LEDGER = """
class ContractCall { address = '56'; entryPoint = 'apply'; }
exports.ContractCall = ContractCall;
exports.Transaction = {deserialize(...args) {
  const mode = process.env.CASE;
  const expected = mode === 'applied' ? Buffer.from('midnight:transaction[').toString('hex') : 'abcd';
  if (args[3].toString('hex') !== expected || ['decode', 'address'].includes(mode)) throw Error('decode failed');
  const actions = [{}];
  if (mode !== 'none') actions.push(new ContractCall());
  const extra = mode === 'two' ? [new ContractCall()] : [];
  return {transactionHash: () => mode === 'id' ? '78' : '34',
          intents: new Map([[1, {actions}], [2, {actions: extra}]])};
}};
"""


class PartialObserver(unittest.TestCase):
    def observe(self, case):
        with tempfile.TemporaryDirectory() as folder:
            base = Path(folder)
            local = base / 'localnet'
            local.mkdir()
            for name in ('observe-contracts.mjs', 'partial-call.mjs', 'call-entries.mjs'):
                shutil.copy(ROOT / 'scripts/localnet' / name, local)
            for package, source in (('@polkadot/api', NODE), ('@midnightntwrk/ledger-v10', LEDGER)):
                package_dir = base / 'preview/node_modules' / package
                package_dir.mkdir(parents=True)
                (package_dir / 'index.js').write_text(source)
            return subprocess.run(['node', str(local / 'observe-contracts.mjs'), 'http://127.0.0.1', '12', '0'],
                                  env={**os.environ, 'CASE': case, 'NOCTIUM_WALLET_DEPENDENCIES': str(base / 'preview')},
                                  capture_output=True, text=True, timeout=60)

    def test_decoded_and_explicit_addresses_read_the_finalized_state(self):
        for case in ('single', 'address'):
            with self.subTest(case=case):
                result = self.observe(case)
                self.assertEqual(result.returncode, 0, result.stderr)
                row, = json.loads(result.stdout)['transactions']
                self.assertEqual(row['contractAddress'], '56')
                self.assertEqual(row['stateBytes'], 2)
                self.assertEqual(row['stateSha256'], hashlib.sha256(bytes.fromhex('7890')).hexdigest())

    def test_applied_call_retains_both_entry_and_state(self):
        result = self.observe('applied')
        self.assertEqual(result.returncode, 0, result.stderr)
        row, = json.loads(result.stdout)['transactions']
        self.assertEqual(row['entryPoints'], ['apply'])
        self.assertEqual(row['stateSha256'], hashlib.sha256(bytes.fromhex('7890')).hexdigest())

    def test_refuse_unverified_partial_calls(self):
        for case, error in [('decode', 'decode failed'), ('id', 'ID differs'),
                            ('none', 'exactly one'), ('two', 'exactly one')]:
            with self.subTest(case=case):
                result = self.observe(case)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(error, result.stderr)


if __name__ == "__main__":
    unittest.main()
