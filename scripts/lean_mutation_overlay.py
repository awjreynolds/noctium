"""Rebuild every module between a changed module and its test in a copy of the compiled library."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import re

IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?((?:Noctium|contracts)(?:\.\w+)*)", re.M)
JOBS = 4


def imports(source):
    return [Path(name.replace(".", "/")) for name in IMPORT.findall(source.read_text())]


def between(changed, tests):
    """Map each module that needs `changed` to such modules among its imports, imports first."""
    needing = {}
    known = {changed: True}

    def needs(module):
        if module not in known:
            direct = [found for found in imports(module.with_suffix(".lean")) if needs(found)]
            known[module] = bool(direct)
            if direct:
                needing[module] = [found for found in direct if found != changed]
        return known[module]

    reached = [needs(module) for test in tests for module in imports(test)]
    if not any(reached):
        raise ValueError(f"{', '.join(map(str, tests))} does not import {changed}")
    return needing


def overlay(base, root, replaced):
    """Link the compiled library below `root`, without the objects of the replaced modules."""
    folders = {parent for module in replaced for parent in module.parents}
    for folder in sorted(folders):
        (root / folder).mkdir(parents=True, exist_ok=True)
        if not (base / folder).is_dir():
            continue
        for item in (base / folder).iterdir():
            path = folder / item.name
            if path in folders or (folder / item.name.split(".")[0] in replaced and item.is_file()):
                continue
            (root / path).symlink_to(item)


def rebuild(needing, compile_module):
    """Compile the modules in import order, and return the first that fails with its result."""
    waiting = dict(needing)
    running = {}
    built = set()
    failed = None
    with ThreadPoolExecutor(JOBS) as pool:
        while running or (waiting and failed is None):
            for module, needed in list(waiting.items()):
                if failed is None and len(running) < JOBS and built.issuperset(needed):
                    running[pool.submit(compile_module, module)] = module
                    del waiting[module]
            for done in wait(running, return_when=FIRST_COMPLETED)[0]:
                module = running.pop(done)
                result = done.result()
                if result.returncode and failed is None:
                    failed = module, result
                built.add(module)
    return failed
