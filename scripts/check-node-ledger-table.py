#!/usr/bin/env python3
import json
from pathlib import Path
import re
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / 'docs/development/stop-node-ledger.json'
LOCAL = {
    'midnight-ledger-v10': '43810fcfd5d6c698faa288d38803d0415da4e0b2',
    'midnight-onchain-runtime': '08318f95c7699b2326136451e1bbbcd83d8b10bd',
    'midnight-onchain-state': '1233a36841124c35550f60ea85cafc57f68e54b5',
    'midnight-onchain-vm': '59817f00c4b577bbb2a73b53317636177441f7d8',
    'midnight-storage': 'c93146e687114f1e2e410b47b5f617f0d70088f3',
    'midnight-storage-core': '8b88a81a008b88614d5d4e4fe8ec78591cc1123a',
    'midnight-coin-structure': '1582927389bb1fa1bf9da1339a801e82859b3862',
    'midnight-transient-crypto': '51492cbce2b51bf4ab7cf07a3975098a76cd193b',
    'midnight-base-crypto': 'bd3a28ae1eaa9206cee5c5704fbda8f7ec2cebcf',
    'midnight-serialize': 'bd3a28ae1eaa9206cee5c5704fbda8f7ec2cebcf',
    'midnight-ledger-static': '87224a8366a81a252facbd78673bf0a4f821e6d1',
    'midnight-zswap': '7e2db7a617d5652ffb916914318f773fff4a7ebd',
    'midnight-zkir': '3ec876c0a311e4979536ae432d2c810e324ace64',
}
FIELDS = {'crate', 'path', 'nodeVersion', 'targetVersion', 'nodeCommit', 'targetCommit', 'nodeTree', 'targetTree',
          'changedFiles', 'verdict', 'reason'}
VERDICTS = {'no change', 'cannot reach', 'same result', 'another result', 'cannot tell'}


def check(table, releases, lock):
    pins = {r['name']: r for r in releases['releases']}
    node, ledger = pins['node'], pins['ledger']
    if (table['nodeCommit'], table['nodeLedgerVersion'], table['targetLedgerVersion']) != (
        node['commit'], node['ledger'], ledger['version']
    ):
        raise ValueError('release identity mismatch')
    if node['ledgerCommit'] != LOCAL['midnight-ledger-v10']:
        raise ValueError('node ledger commit mismatch')
    rows = table['crates']
    if set(table) != {'nodeCommit', 'nodeLedgerVersion', 'targetLedgerVersion', 'crates'} or any(
        set(row) != FIELDS for row in rows
    ):
        raise ValueError('missing or unknown field')
    by_name = {r['crate']: r for r in rows}
    if len(by_name) != len(rows):
        raise ValueError('duplicate crate')
    if set(by_name) != set(LOCAL):
        raise ValueError('missing or unknown crate')
    for name, row in by_name.items():
        pin = pins['zkir'] if name == 'midnight-zkir' else ledger
        version = pin['crates'][name]
        if row['targetVersion'] != version:
            raise ValueError(f'{name}: target version mismatch')
        local_version = '4.0.0-rc.1' if name == 'midnight-zkir' else version
        if row['nodeVersion'] != local_version:
            raise ValueError(f'{name}: node version mismatch')
        if row["nodeCommit"] != LOCAL[name] or row["targetCommit"] != pin["commit"]:
            raise ValueError(f'{name}: commit mismatch')
        packages = [p for p in lock['package'] if p['name'] == name and p['version'] == version]
        source = f"git+{pin['repository']}?tag={pin['tag']}#{row['targetCommit']}"
        if len(packages) != 1 or packages[0].get('source') != source:
            raise ValueError(f'{name}: runtime lock identity mismatch')
        trees = row['nodeTree'], row['targetTree']
        if any(not isinstance(t, str) or not re.fullmatch('[0-9a-f]{40}', t) for t in trees):
            raise ValueError(f'{name}: invalid tree')
        count = row['changedFiles']
        if type(count) is not int or count < 0 or (count == 0) != (trees[0] == trees[1]):
            raise ValueError(f'{name}: changed-file count contradicts trees')
        verdict = row['verdict']
        if verdict not in VERDICTS:
            raise ValueError(f'{name}: unknown verdict')
        if (verdict == 'no change') != (trees[0] == trees[1]):
            raise ValueError(f'{name}: verdict contradicts trees')
        if not isinstance(row['reason'], str) or not row['reason'].strip():
            raise ValueError(f'{name}: reason required')
        path = name.removeprefix('midnight-')
        path = {'ledger-v10': 'ledger', 'ledger-static': 'static'}.get(path, path)
        if row['path'] != f'{path}/src':
            raise ValueError(f'{name}: wrong source path')
    return len(rows)


def main():
    try:
        count = check(json.loads(TABLE.read_text()), json.loads((ROOT / 'midnight-releases.json').read_text()),
                      tomllib.loads((ROOT / 'runtime/Cargo.lock').read_text()))
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(f'FAIL {exc}', file=sys.stderr)
        return 1
    print(f'PASS {count} crate identities and verdicts agree with pinned inputs; source comparison not rerun')
    return 0


if __name__ == '__main__':
    sys.exit(main())
