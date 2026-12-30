#!/usr/bin/env python3
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
TRACE = 'docs/development/stop-trace.json'
CLAIM = 'examples/EitherKey/CLAIM.md'
SOURCE = 'proofs/EitherKeySource.lean'
PARTS = ('source theorem', 'only-A refusal', 'repeat refusal', 'public-read leak refusal', 'exact circuit', 'circuit theorem',
         'plan comparison', 'plan theorem')
THEOREMS = ('circuit theorem', 'plan theorem')
REPLAY, PLAN = 'replay-either-key.sh', 'check-either-key-plan.sh'
PLAN_NAME = 'EitherKey.stop.impact.json'
PLAN_THEOREM = 'EitherKeyPlan.file_is_the_plan_of_stop'
FIELDS = ('schemaVersion', 'contractName', 'entrypoint', 'nativeCircuitFile', 'target', 'targetProfile',
          'stateLayout', 'state', 'constructor', 'circuit', 'fifteenth')
PLAN_FAULTS = ('slot', 'code', 'missing', 'order', 'other', *(f'field {name}' for name in FIELDS))
SECONDS = 90 * 60
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(contents):
    return hashlib.sha256(contents).hexdigest()


def accepted(root):
    """Return the circuit digest of the claim, when the claim and each proof file are those of the record."""
    trace = json.loads((root / TRACE).read_text())
    if CLAIM != trace['claim']['file'] or SOURCE not in trace['files']:
        raise ValueError(f'{TRACE} names other files')
    claim = (root / CLAIM).read_text().partition('\n---\n')[0]
    if digest(claim.encode()) != trace['claim']['sha256']:
        raise ValueError(f'changed since the record of the stop: {CLAIM}')
    for name, recorded in trace['files'].items():
        if digest((root / name).read_bytes()) != recorded:
            raise ValueError(f'changed since the record of the stop: {name}')
    match = re.search(r'SHA-256 ([0-9a-f]{64})', claim)
    if not match:
        raise ValueError('accepted circuit digest missing from claim')
    return match[1]


def circuit_bytes(root):
    parts = {}
    for suffix in ('Front', 'Back'):
        text = (root / f'proofs/EitherKeyBytes{suffix}.lean').read_text()
        for index, body in re.findall(r'^def part(\d+) : ArtifactBytes\.Bytes := \[([\d,\s]*)\]$', text, re.M):
            i = int(index)
            if i in parts:
                raise ValueError('repeated circuit part')
            parts[i] = bytes(int(n) for n in body.split(','))
    if not parts or sorted(parts) != list(range(len(parts))):
        raise ValueError('missing circuit part')
    return b''.join(parts[i] for i in range(len(parts)))


def run_replay(root, name, kernel, timeout):
    command = ['bash', str(root / 'scripts/proofs' / name)]
    if kernel:
        command.append('--kernel')
    start = time.monotonic()
    process = subprocess.Popen(command, cwd=root, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, start_new_session=True)
    timed_out = False
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        os.killpg(process.pid, signal.SIGTERM)
        try:
            output, _ = process.communicate(timeout=3)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            output, _ = process.communicate()
    elapsed = time.monotonic() - start
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    if sys.platform != 'darwin':
        rss *= 1024
    return process.returncode, output, elapsed, rss, timed_out


def axiom_marker(text, name):
    matches = re.findall(r'(?m)^.*?\b' + re.escape(name) + r': \[([^\n]*)\]\s*$', text)
    if len(matches) != 1:
        return 'did not run' if not matches else 'failed: duplicate theorem output'
    axioms = matches[0].split(', ') if matches[0] else []
    if len(set(axioms)) != len(axioms) or not set(axioms) <= AXIOMS:
        return 'failed: unapproved axiom'
    return 'passed'


def exact_reason(log, key, reason):
    lines = [line.strip() for line in log.splitlines() if line.strip().startswith(key)]
    if not lines:
        return 'did not run'
    if lines != [reason]:
        return 'failed: ' + lines[0]
    return 'passed'


def inspect(root, output, kernel, size):
    source_marker = f'{digest((root / SOURCE).read_bytes())}  {SOURCE}'
    source_status = 'passed' if source_marker in output.splitlines() else 'did not run'
    only = exact_reason(output, 'EitherKeySourceCheats.only_a_breaks_accepts:', 'EitherKeySourceCheats.only_a_breaks_accepts: [propext, Classical.choice, Quot.sound]')
    repeat = exact_reason(output, 'EitherKeySourceCheats.repeat_breaks_accepts:', 'EitherKeySourceCheats.repeat_breaks_accepts: [propext, Classical.choice, Quot.sound]')
    if only == repeat == 'passed' and output.index('EitherKeySourceCheats.only_a_breaks_accepts:') >= output.index('EitherKeySourceCheats.repeat_breaks_accepts:'):
        only = repeat = 'failed: source refusal reasons exchanged'
    leak = exact_reason(output, 'EitherKeyLeak, published digest:', 'EitherKeyLeak, published digest: 49 fields, 6 public reads with code A, codes differ in fields [29, 30, 31, 32, 33, 34, 35, 36]')
    circuit = 'passed' if re.search(rf'(?m)^PASS {size} bytes of proofs/EitherKeyBytes\.lean equal .*/Contract/EitherKey\.stop\.zkir\s*$', output) else 'did not run'
    theorem = axiom_marker(output, 'EitherKeyProof.rules') if kernel else 'did not run'
    if kernel and 'NOT RUN: the kernel proofs' in output:
        theorem = 'did not run'
    return [source_status, only, repeat, leak, circuit, theorem]


def inspect_plan(output, kernel, recorded):
    """Return the two plan parts. The emitted plan must be the one that ran on the local network."""
    lines = output.splitlines()
    compared = [line for line in lines if re.fullmatch(r'COMPARED \d+ bytes with the plan of the typed contract', line)]
    emitted = re.findall(rf'(?m)^SHA-256 ([0-9a-f]{{64}}) {re.escape(PLAN_NAME)}$', output)
    comparison = 'passed' if len(compared) == len(emitted) == 1 else 'did not run'
    if comparison == 'passed' and emitted != [recorded]:
        comparison = f'failed: the plan that ran on the local network is {recorded}, this one is {emitted[0]}'
    theorem = axiom_marker(output, PLAN_THEOREM) if kernel else 'did not run'
    if theorem == 'passed' and any(lines.count(f'KERNEL REFUSED {fault}') != 1 for fault in PLAN_FAULTS):
        theorem = 'failed: a changed plan was not refused'
    return [comparison, theorem]


def show(statuses, detail=None):
    for part, status in zip(PARTS, statuses):
        print(f'{part}: {status}')
    if detail:
        print(detail)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--kernel', action='store_true')
    parser.add_argument('--root', type=Path, default=ROOT)
    parser.add_argument('--timeout', type=float, default=SECONDS, help='seconds for each of the two replays')
    args = parser.parse_args()
    root = args.root.resolve()
    if args.timeout <= 0:
        parser.error('timeout must be positive')
    statuses = ['did not run'] * len(PARTS)
    preflight_part = 0
    try:
        expected = accepted(root)
        preflight_part = 4
        data = circuit_bytes(root)
        actual = digest(data)
        if actual != expected:
            raise ValueError(f'accepted circuit digest mismatch: expected {expected}, got {actual}')
        print(f'accepted circuit SHA-256: {actual}')
        preflight_part = None
        name = REPLAY
        code, output, elapsed, rss, timed_out = run_replay(root, name, args.kernel, args.timeout)
        statuses[:6] = inspect(root, output, args.kernel, len(data))
        if code == 0 and not timed_out:
            name = PLAN
            code, output, seconds, rss, timed_out = run_replay(root, name, args.kernel, args.timeout)
            elapsed += seconds
            recorded = json.loads((root / TRACE).read_text())['live']['planSha256']
            statuses[6:] = inspect_plan(output, args.kernel, recorded)
    except (OSError, ValueError, KeyError, TypeError) as error:
        if preflight_part is not None:
            statuses[preflight_part] = f'failed: {error}'
        show(statuses, f'FAILED: {error}')
        return 1
    failure = code != 0 or timed_out
    if failure:
        first = next((line.strip() for line in output.splitlines() if re.search(r'error|failed|not found|no such file', line, re.I)), 'no diagnostic in replay output')
        ended = f'exit {code}'
        if timed_out:
            ended = f'timed out after {args.timeout:g} seconds. That is no fault of the stop. Give it more with --timeout SECONDS'
        detail = f'FAILED: {name}: replay {ended}: {first}'
        show(statuses, detail)
        print(f'wall seconds: {elapsed:.3f}; peak child RSS bytes: {rss}')
        return 1
    show(statuses)
    for line in output.splitlines():
        if line.startswith(('SHA-256 ', f'KERNEL {PLAN_THEOREM}: ')):
            print(line)
    print(f'wall seconds: {elapsed:.3f}; peak child RSS bytes: {rss}; replay exit {code}')
    failed = {part for part, status in zip(PARTS, statuses) if status != 'passed'}
    if failed and (args.kernel or not failed <= set(THEOREMS)):
        return 1
    return 0 if args.kernel else 2


if __name__ == '__main__':
    raise SystemExit(main())
