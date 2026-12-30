#!/usr/bin/env python3
import argparse
import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / 'docs/development/either-key-wrong-versions.json'
only_notes_added = runpy.run_path(str(ROOT / 'scripts/check-claim-map.py'))['only_notes_added']
RULE = 'breaks an accepted rule, proved for the source'
EXPECTED = {
    'only-a': (2, RULE, ('SourceCheats',)),
    'repeat': (3, RULE, ('SourceCheats',)),
    'extra-read': (4, 'shows in public which code was used, proved for its circuit file',
                   ('Fields', 'LeakRules')),
    'and-instead-of-or': (2, 'the check refuses the file, no rule is proved broken',
                          ('Refusals', 'Refusals')),
}
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
SIGNED = re.compile(r'PASS 13698 bytes of proofs/EitherKeyBytes\.lean equal .*/Contract/EitherKey\.stop\.zkir')
BASELINE = re.compile(r'EitherKey, (published|other) digest: [1-9]\d* fields, [1-9]\d* public reads with code A, codes differ in fields \[\]')
END = 'PASS with renewed digests the host loads the changed circuit; its call fails'


def read_record(path):
    data = json.loads(path.read_text())
    if data['writtenAfterContract'] is not True:
        raise ValueError('record must say it was written after the contract')
    claim = ROOT / data['claimFile']
    if claim != ROOT / 'examples/EitherKey/CLAIM.md':
        raise ValueError('another claim file')
    raw = claim.read_bytes()
    if not only_notes_added(raw, data['claimSha256']):
        raise ValueError('claim file changed')
    if not re.search(r'SHA-256 ' + re.escape(data['circuitSha256']) + r'\b', raw.decode()):
        raise ValueError('circuit digest differs from accepted claim')
    versions = data['versions']
    if tuple(row['id'] for row in versions) != tuple(EXPECTED):
        raise ValueError('record needs each of the four versions once, in order')
    rules = {int(n): s for n, s in re.findall(r'^(\d)\. (.*)$', raw.decode(), re.M)}
    for version in versions:
        if rules.get(version['rule']) != version['ruleText'] or not version['checks']:
            raise ValueError(f"{version['id']}: accepted rule or checks missing")
        sources = tuple(check['source'] for check in version['checks'])
        if (version['rule'], version['shows'], sources) != EXPECTED[version['id']]:
            raise ValueError(f"{version['id']}: another rule, kind of result or list of checks")
        proof = f'tests/EitherKey/{sources[-1]}.lean'
        if version['proof'] != proof or not (ROOT / proof).is_file():
            raise ValueError(f"{version['id']}: another proof file")
    return versions


def evidence(lines, check):
    source = re.escape(check['source'])
    prefix = re.compile(r'^(?:.*/)?tests/EitherKey/' + source + r'\.lean:\d+:\d+:\s*(?:info:\s*)?')
    candidates = []
    for index, raw in enumerate(lines):
        line = prefix.sub('', raw.strip())
        if line.startswith(check['key']):
            candidates.append((index, line))
    if not candidates:
        return 'did not run', None, check['key']
    if len(candidates) != 1:
        return 'failed', None, 'ambiguous repeated result: ' + check['key']
    index, line = candidates[0]
    if check['kind'] == 'exact':
        matches = line == check['line']
    elif check['kind'] == 'axioms':
        tail = line.removeprefix(check['key']).strip()
        if not re.fullmatch(r'\[(?:[A-Za-z.]+(?:, [A-Za-z.]+)*)?\]', tail):
            matches = False
        else:
            used = tail[1:-1].split(', ') if tail != '[]' else []
            matches = len(used) == len(set(used)) and set(used) <= AXIOMS
    else:
        raise ValueError('unknown evidence kind')
    return ('refused' if matches else 'failed'), index, line


def compare(versions, log):
    lines = log.splitlines()
    signed = any(SIGNED.fullmatch(line.strip()) for line in lines)
    states = {match[1] for line in lines if (match := BASELINE.fullmatch(line.strip()))}
    complete = END in (line.strip() for line in lines)
    global_errors = []
    if not signed:
        global_errors.append('accepted circuit byte-check marker missing; another circuit or incomplete log')
    if states != {'published', 'other'}:
        global_errors.append('original contract baseline did not run in both states')
    if not complete:
        global_errors.append('replay completion marker missing')
    if any(line.strip().startswith('NOT RUN:') for line in lines):
        global_errors.append('a kernel part did not run')
    results = []
    for version in versions:
        checks = [evidence(lines, check) for check in version['checks']]
        status = next((item[0] for item in checks if item[0] == 'failed'), None)
        if status is None:
            status = 'did not run' if any(item[0] == 'did not run' for item in checks) else 'refused'
        explanation = '; '.join(item[2] for item in checks if item[0] != 'refused') or version['reason']
        results.append((version['id'], status, explanation, checks[0][1]))
    if all(row[1] == 'refused' for row in results[:2]) and results[0][3] >= results[1][3]:
        global_errors.append('source refusal evidence out of order; reasons exchanged')
    for id, status, reason, _ in results:
        print(f'{id}: {status}: {reason}')
        if status == 'refused':
            print(f"  {EXPECTED[id][1]}")
    for error in global_errors:
        print('FAILED: ' + error)
    count = sum(row[1] == 'refused' for row in results)
    print(f'{len(results)} versions; {count} matching reasons')
    return count == len(EXPECTED) and not global_errors


def main():
    parser = argparse.ArgumentParser(description='Compare a replay-either-key.sh --kernel combined log with the expected four wrong versions; does not run Lean')
    parser.add_argument('log', type=Path)
    parser.add_argument('--record', type=Path, default=RECORD)
    args = parser.parse_args()
    try:
        return 0 if compare(read_record(args.record), args.log.read_text()) else 1
    except (OSError, UnicodeError, KeyError, TypeError, ValueError) as error:
        print(f'FAILED: {error}')
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
