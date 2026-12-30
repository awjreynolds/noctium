import contextlib
import importlib.util
import io
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from record_faults import refuse_every_change

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / 'tests/fixtures/upgrade-surface'
SPEC = importlib.util.spec_from_file_location('compare_surface', ROOT / 'scripts/compare-surface.py')
SURFACE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(SURFACE)


class TestCompareSurface(unittest.TestCase):
    def setUp(self):
        self.base = SURFACE.read_folder(FIXTURES / 'v1')
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.folder = Path(self.temp.name) / 'candidate'
        shutil.copytree(FIXTURES / 'v1', self.folder)

    def compare(self, version, reverse=False):
        pair = self.base, SURFACE.read_folder(FIXTURES / version)
        code, changes = SURFACE.compare(*(pair[::-1] if reverse else pair))
        return code, '\n'.join(message for _, message in changes)

    def modify(self, change, all_plans=False):
        paths = sorted(self.folder.glob('*.impact.json'))
        for path in paths if all_plans else paths[:1]:
            data = json.loads(path.read_text())
            change(data)
            path.write_text(json.dumps(data))

    def command(self, candidate):
        output, error = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(output), contextlib.redirect_stderr(error):
            code = SURFACE.main([str(FIXTURES / 'v1'), str(candidate)])
        return code, output.getvalue(), error.getvalue()

    def test_all_versions_both_directions(self):
        expected = [0, 2, 1, 2, 0, 2, 2, 2, 2]
        for index, verdict in enumerate(expected, 1):
            for reverse in (False, True):
                with self.subTest(index=index, reverse=reverse):
                    self.assertEqual(self.compare(f'v{index}', reverse)[0], verdict)

    def test_order(self):
        code, changes = self.compare('v2')
        self.assertEqual(code, 2)
        self.assertIn('field order', changes)
        self.assertIn('owner', changes)
        self.assertIn('supply', changes)

    def test_input(self):
        self.assertIn('operation mint input amount type: UInt 32 became UInt 16', self.compare('v3')[1])
        self.assertIn('UInt 16 became UInt 32', self.compare('v3', True)[1])

    def test_added_operation(self):
        self.assertIn('operation look added', self.compare('v4')[1])
        self.assertIn('operation look removed', self.compare('v4', True)[1])

    def test_body(self):
        self.assertIn('operation transfer body changed: guards', self.compare('v5')[1])

    def test_type(self):
        self.assertIn('field supply: UInt 32 became UInt 64', self.compare('v6')[1])
        self.assertIn('constructor field supply type: UInt 32 became UInt 64', self.compare('v6')[1])

    def test_seal(self):
        self.assertIn('field owner seal: true became false', self.compare('v7')[1])

    def test_first_value(self):
        self.assertIn('constructor field supply first value: 0 became 1', self.compare('v8')[1])

    def test_all_differences(self):
        changes = self.compare('v9')[1]
        self.assertIn('field paused added', changes)
        self.assertIn('constructor field paused added', changes)
        self.assertIn('operation mint body changed', changes)
        self.assertIn('operation transfer body changed', changes)

    def test_no_plans(self):
        for path in self.folder.iterdir():
            path.unlink()
        self.assertEqual(self.command(self.folder)[0], 3)

    def test_mixed_contract(self):
        self.modify(lambda p: p.update(contractName='Other'))
        self.assertEqual(self.command(self.folder)[0], 3)

    def test_mixed_state(self):
        self.modify(lambda p: p['state'].reverse())
        self.assertEqual(self.command(self.folder)[0], 3)

    def test_unknown_key(self):
        self.modify(lambda p: p.update(mystery='unknown'))
        self.assertEqual(self.command(self.folder)[0], 3)

    def test_unknown_field_key(self):
        self.modify(lambda p: p['state'][0].update(extra=True))
        self.assertEqual(self.command(self.folder)[0], 3)

    def test_missing_circuit_inputs(self):
        self.modify(lambda p: p['circuit'].pop('inputs'))
        self.assertEqual(self.command(self.folder)[0], 3)

    def test_duplicate_operation(self):
        mint = next(self.folder.glob('*mint*'))
        shutil.copyfile(mint, self.folder / 'copy.impact.json')
        self.assertEqual(self.command(self.folder)[0], 3)

    def test_non_json(self):
        next(self.folder.glob('*.impact.json')).write_text('not JSON')
        code, output, error = self.command(self.folder)
        self.assertEqual(code, 3)
        self.assertNotIn('fits', output)
        self.assertIn('Cannot compare', error)

    def test_review_question_once(self):
        for version in ('v1', 'v3', 'v9'):
            _, output, _ = self.command(FIXTURES / version)
            self.assertEqual(output.count(SURFACE.QUESTION), 1)

    def test_an_operation_may_use_opaque_bytes_or_a_prior_state_alone(self):
        for field, value in (('opaqueBytesCodec', 'suffix-01-v1'), ('priorState', [])):
            with self.subTest(field=field):
                self.modify(lambda p: p.update({field: value}))
                same = SURFACE.read_folder(self.folder)
                self.assertEqual(SURFACE.compare(same, same), (0, []))
                code, changes = SURFACE.compare(self.base, same)
                self.assertEqual(code, 2)
                self.assertIn(f'operation mint {field}', changes[0][1])
                self.modify(lambda p: p.pop(field))

    def test_another_answer_type_changes_the_callers(self):
        looked = SURFACE.read_folder(FIXTURES / 'v4')
        folder = self.folder.with_name('answer')
        shutil.copytree(FIXTURES / 'v4', folder)
        path = folder / 'Mine.look.impact.json'
        plan = json.loads(path.read_text())
        plan['returns'][0]['type'] = 'Native'
        path.write_text(json.dumps(plan))
        code, changes = SURFACE.compare(looked, SURFACE.read_folder(folder))
        self.assertEqual(code, 1)
        self.assertIn('operation look answer', changes[0][1])

    def test_a_key_that_stands_twice_is_unreadable(self):
        path = next(self.folder.glob('*mint*'))
        path.write_text('{"contractName": "Other",' + path.read_text()[1:])
        code, _, error = self.command(self.folder)
        self.assertEqual(code, 3)
        self.assertIn('duplicate JSON key contractName', error)

    def test_a_number_is_not_a_truth_value(self):
        self.modify(lambda p: p['targetProfile'].update(planted=1), all_plans=True)
        installed = SURFACE.read_folder(self.folder)
        self.modify(lambda p: p['targetProfile'].update(planted=True), all_plans=True)
        self.assertEqual(SURFACE.compare(installed, SURFACE.read_folder(self.folder))[0], 2)

    def test_every_change_of_a_plan_is_named_or_unreadable(self):
        for name in ('v1/Mine.mint', 'v1/Mine.transfer', 'v4/Mine.look'):
            plan = json.loads((FIXTURES / f'{name}.impact.json').read_text())
            path = self.folder / 'only.impact.json'
            for old in self.folder.iterdir():
                old.unlink()
            path.write_text(json.dumps(plan))
            installed = SURFACE.read_folder(self.folder)

            def same(changed):
                path.write_text(json.dumps(changed))
                return not SURFACE.compare(installed, SURFACE.read_folder(self.folder))[1]

            with self.subTest(name=name):
                refuse_every_change(self, plan, same)


if __name__ == "__main__":
    unittest.main()
