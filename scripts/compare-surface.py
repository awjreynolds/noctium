#!/usr/bin/env python3
import argparse
import json
from pathlib import Path
import re
import sys

ALWAYS = set('schemaVersion target targetProfile contractName entrypoint nativeCircuitFile stateLayout state circuit operations reads guards'.split())
OPTIONAL = set('continuations constructor callInputs callInputViews returns returnViews opaqueBytesCodec priorState'.split())
COMMON = ('schemaVersion', 'contractName', 'target', 'targetProfile', 'stateLayout', 'state', 'constructor')
OF_ONE_OPERATION = ('opaqueBytesCodec', 'priorState')
VERDICTS = ('fits, callers stay as they are', 'fits, callers must change', 'needs a new deployment')
QUESTION = 'Review meaning: did field units, commitments, prior values or business rules change without a type change? Plans alone cannot answer. Keys and owner authority are checked elsewhere.'


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f'duplicate JSON key {key}')
        result[key] = value
    return result


def keys(obj, required, optional=()):
    if not isinstance(obj, dict):
        raise ValueError('expected object')
    missing = set(required) - obj.keys()
    unknown = obj.keys() - set(required) - set(optional)
    if missing or unknown:
        raise ValueError(f'missing keys {sorted(missing)}; unknown keys {sorted(unknown)}')


def array(value):
    if not isinstance(value, list):
        raise ValueError('expected array')
    return value


def string(value):
    if not isinstance(value, str) or not value:
        raise ValueError('expected nonempty string')
    return value


def rows(value, identity, required, optional=()):
    result = {}
    for row in array(value):
        keys(row, required, optional)
        name = string(row[identity])
        if name in result:
            raise ValueError(f'duplicate {identity} {name}')
        result[name] = row
    return result


def signatures(value, output=False):
    fields = ('name', 'type', 'visibility')
    required = fields + ('expression',) if output else fields
    result = rows(value, 'name', required)
    for item in result.values():
        string(item['type'])
        if item['visibility'] not in ('public', 'private'):
            raise ValueError('unknown visibility')
        if output and not isinstance(item['expression'], dict):
            raise ValueError('unreadable output expression')
    return result


def validate_state(value):
    for field in rows(value, 'name', ('name', 'kind'), ('sealed',)).values():
        if type(field.get('sealed', False)) is not bool:
            raise ValueError('invalid seal')
        kind = field['kind']
        keys(kind, (), ('cell', 'map', 'tree', 'merkleTree', 'historic', 'opaqueString'))
        variants = set(kind) - {'historic'}
        if len(variants) != 1 or ('historic' in kind and variants != {'merkleTree'}):
            raise ValueError('invalid state kind')
        if 'cell' in kind:
            string(kind['cell'])
        if 'map' in kind:
            parts = array(kind['map'])
            if len(parts) != 2:
                raise ValueError('invalid map kind')
            for part in parts:
                string(part)
        if 'tree' in kind and not isinstance(kind['tree'], dict):
            raise ValueError('invalid state tree')


def validate_constructor(ctor):
    keys(ctor, ('parameters', 'initializers'), ('witness', 'mapInserts', 'counterIncrements', 'setInserts', 'actions'))
    for param in rows(ctor['parameters'], 'name', ('name', 'type'), ('schema', 'projections')).values():
        string(param['type'])
    for field in rows(ctor['initializers'], 'state', ('state', 'type', 'value')).values():
        string(field['type'])
        value = field['value']
        if not isinstance(value, dict):
            raise ValueError('invalid initializer')
        variant = {'scalarExpression': 'expression', 'opaqueStringLiteral': 'value', 'opaqueStringParameter': 'name'}.get(value.get('kind'))
        if variant is None:
            raise ValueError('unknown initializer kind')
        keys(value, ('kind', variant))
    for field in ('mapInserts', 'counterIncrements', 'setInserts', 'actions'):
        if field in ctor:
            array(ctor[field])


def validate(plan):
    keys(plan, ALWAYS, OPTIONAL)
    if type(plan['schemaVersion']) is not int or plan['schemaVersion'] != 2:
        raise ValueError('unsupported plan schema')
    for field in ('contractName', 'entrypoint', 'nativeCircuitFile', 'target'):
        string(plan[field])
    keys(plan['stateLayout'], ('name', 'version'))
    if not isinstance(plan['targetProfile'], dict) or plan['targetProfile'].get('name') != plan['target']:
        raise ValueError('invalid target profile')
    validate_state(plan['state'])
    if 'priorState' in plan:
        validate_state(plan['priorState'])
    if 'constructor' in plan:
        validate_constructor(plan['constructor'])
    circuit = plan['circuit']
    keys(circuit, ('name', 'inputs', 'outputs', 'constraints', 'sharedBindings'), ('file', 'inputViews'))
    string(circuit['name'])
    signatures(circuit['inputs'])
    signatures(circuit['outputs'], True)
    signatures(plan.get('returns', []), True)
    for field in ('operations', 'reads', 'guards', 'continuations', 'callInputs', 'callInputViews', 'returnViews'):
        for item in array(plan.get(field, [])):
            if not isinstance(item, (str, dict)):
                raise ValueError(f'unreadable {field} entry')
            if field in ('operations', 'reads', 'guards') and not isinstance(item, dict):
                raise ValueError(f'unreadable {field} entry')
            if field == 'operations':
                string(item.get('op'))
            if field == 'reads':
                keys(item, ('name', 'type'), ('components', 'schema', 'projections', 'guard'))
    for field in ('constraints', 'sharedBindings', 'inputViews'):
        array(circuit.get(field, []))


def read_folder(folder):
    paths = sorted(Path(folder).glob('*.impact.json'))
    if not paths:
        raise ValueError(f'{folder}: no compiled plan')
    plans = {}
    common = None
    for path in paths:
        try:
            plan = json.loads(path.read_text(encoding='utf-8'), object_pairs_hook=unique_object,
                              parse_constant=lambda value: (_ for _ in ()).throw(ValueError(f'invalid JSON constant {value}')))
            validate(plan)
            declarations = {field: plan.get(field) for field in COMMON}
            if common is None:
                common = declarations
            else:
                for field in COMMON:
                    if differ(common[field], declarations[field]):
                        raise ValueError(f'plans disagree about {field}')
            name = plan['entrypoint']
            if name in plans:
                raise ValueError(f'duplicate operation {name}')
            plans[name] = plan
        except (ValueError, OSError, TypeError, KeyError) as exc:
            raise ValueError(f'{path}: {exc}') from exc
    return common, plans


def fmt(value):
    if isinstance(value, str):
        match = re.fullmatch(r'UIntRange<(\d+)>', value)
        if match:
            limit = int(match.group(1))
            if limit > 1 and limit & (limit - 1) == 0:
                return f'UInt {limit.bit_length() - 1}'
        return value
    if isinstance(value, dict):
        if set(value) == {'cell'}:
            return fmt(value['cell'])
        if set(value) == {'map'}:
            return 'Map ' + ' → '.join(map(fmt, value['map']))
        if value.get('kind') == 'scalarExpression':
            expr = value['expression']
            if isinstance(expr, dict) and expr.get('tag') in ('uint', 'bool'):
                return fmt(expr['value'])
    return json.dumps(value, sort_keys=True, ensure_ascii=False)


def differ(old, new):
    return json.dumps(old, sort_keys=True) != json.dumps(new, sort_keys=True)


def change(out, level, prefix, old, new):
    if differ(old, new):
        before, after = fmt(old), fmt(new)
        if before == after:
            before, after = json.dumps(old, sort_keys=True), json.dumps(new, sort_keys=True)
        out.append((level, f'{prefix}: {before} became {after}'))


def compare_named(out, level, label, left, right, identity, compare_row):
    old_rows = {item[identity]: item for item in left}
    new_rows = {item[identity]: item for item in right}
    common = old_rows.keys() & new_rows.keys()
    left_order = [name for name in old_rows if name in common]
    right_order = [name for name in new_rows if name in common]
    if left_order != right_order:
        change(out, level, label + ' order', left_order, right_order)
    for name in old_rows:
        if name not in new_rows:
            out.append((level, f'{label} {name} removed'))
        else:
            compare_row(out, level, f'{label} {name}', old_rows[name], new_rows[name])
    for name in new_rows:
        if name not in old_rows:
            out.append((level, f'{label} {name} added'))


def compare_field(out, level, prefix, old, new):
    change(out, level, prefix, old['kind'], new['kind'])
    if old.get('sealed', False) != new.get('sealed', False):
        change(out, level, prefix + ' seal', old.get('sealed', False), new.get('sealed', False))


def compare_parameter(out, level, prefix, old, new):
    for field in ('type', 'schema', 'projections', 'visibility'):
        change(out, level, prefix + ' ' + field, old.get(field), new.get(field))


def compare_initializer(out, level, prefix, old, new):
    change(out, level, prefix + ' type', old['type'], new['type'])
    change(out, 2, prefix + ' first value', old['value'], new['value'])


def compare_constructor(out, old, new):
    if old is None or new is None:
        change(out, 2, 'constructor', old, new)
        return
    compare_named(out, 2, 'constructor parameter', old['parameters'], new['parameters'], 'name', compare_parameter)
    compare_named(out, 2, 'constructor field', old['initializers'], new['initializers'], 'state', compare_initializer)
    for key in ('witness', 'mapInserts', 'counterIncrements', 'setInserts', 'actions'):
        change(out, 2, 'constructor ' + key, old.get(key), new.get(key))


def compare_entry(out, name, old, new):
    label = f'operation {name}'
    for field in OF_ONE_OPERATION:
        change(out, 2, f'{label} {field}', old.get(field), new.get(field))
    a, b = old['circuit'], new['circuit']
    compare_named(out, 1, label + ' input', a['inputs'], b['inputs'], 'name', compare_parameter)
    compare_named(out, 1, label + ' circuit output', a['outputs'], b['outputs'], 'name', compare_parameter)
    compare_named(out, 1, label + ' answer', old.get('returns', []), new.get('returns', []), 'name', compare_parameter)
    for field in ('callInputs', 'callInputViews', 'returnViews'):
        change(out, 1, label + ' ' + field, old.get(field, []), new.get(field, []))
    change(out, 1, label + ' circuit inputViews', a.get('inputViews', []), b.get('inputViews', []))
    for field in ('operations', 'guards', 'reads', 'continuations', 'nativeCircuitFile'):
        if differ(old.get(field, []), new.get(field, [])):
            out.append((0, f'{label} body changed: {field}'))
    for field in ('constraints', 'sharedBindings', 'name', 'file'):
        if differ(a.get(field), b.get(field)):
            out.append((0, f'{label} body changed: circuit {field}'))
    for desc, lhs, rhs in [('answer', old.get('returns', []), new.get('returns', [])), ('circuit output', a['outputs'], b['outputs'])]:
        before = {row['name']: row['expression'] for row in lhs}
        after = {row['name']: row['expression'] for row in rhs}
        for key in sorted(before.keys() & after.keys()):
            if differ(before[key], after[key]):
                out.append((0, f'{label} body changed: {desc} {key} expression'))


def compare(left, right):
    old, old_ops = left
    new, new_ops = right
    out = []
    for key in ('schemaVersion', 'contractName', 'target', 'targetProfile', 'stateLayout'):
        change(out, 2, key, old.get(key), new.get(key))
    compare_named(out, 2, 'field', old['state'], new['state'], 'name', compare_field)
    compare_constructor(out, old['constructor'], new['constructor'])
    for name in sorted(old_ops.keys() | new_ops.keys()):
        if name not in new_ops:
            out.append((2, f'operation {name} removed'))
        elif name not in old_ops:
            out.append((2, f'operation {name} added'))
        else:
            compare_entry(out, name, old_ops[name], new_ops[name])
    return max((level for level, _ in out), default=0), out


def main(argv=None):
    parser = argparse.ArgumentParser(description='Compare two directories of compiled *.impact.json plans (not a key or authorization check). Exit 0: fits, callers stay; 1: fits, callers change; 2: new deployment; 3: unreadable plan.')
    parser.add_argument('installed', type=Path)
    parser.add_argument('candidate', type=Path)
    args = parser.parse_args(argv)
    try:
        result, differences = compare(read_folder(args.installed), read_folder(args.candidate))
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(f'Cannot compare: {exc}', file=sys.stderr)
        return 3
    print(VERDICTS[result])
    for _, difference in differences:
        print(difference)
    if not differences:
        print('No differences in the compared surface or operation bodies.')
    print(QUESTION)
    return result


if __name__ == '__main__':
    sys.exit(main())
