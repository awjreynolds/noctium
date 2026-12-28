"""Rebuild every module between a changed module and its test in a copy of the compiled library."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import re
import runpy

READ = runpy.run_path(str(Path(__file__).with_name("lean_imports.py")))["read"]
TOOLCHAIN = {"Init", "Lean", "Lake", "Std"}
JOBS = 4
known = {}


def imports(sources):
    """Map each source to the library modules that it imports, read by Lean from its header."""
    texts = {source: source.read_text() for source in sources}
    for source, text in texts.items():
        if re.search(r"\bimport[ ]*\t", text):
            raise ValueError(f"{source} has a tab after import, which Lean reads as no import")
    keys = {source: (source.resolve(), text) for source, text in texts.items()}
    unread = [source for source, key in keys.items() if key not in known]
    for name, found in READ(Path.cwd(), map(str, unread)).items():
        modules = [Path(module.replace(".", "/")) for module in found
                   if module.split(".")[0] not in TOOLCHAIN]
        for module in modules:
            if module.parts[0] != "Noctium" or not module.with_suffix(".lean").is_file():
                raise ValueError(f"{name} imports {module}, which is no module of the library")
        known[keys[Path(name)]] = modules
    return {source: known[key] for source, key in keys.items()}


def library(tests):
    """Map each library module below the tests to its imports, imports first."""
    found = {}
    direct = imports(tests)
    waiting = {module for modules in direct.values() for module in modules}
    while waiting:
        read = imports([module.with_suffix(".lean") for module in waiting])
        found |= {source.with_suffix(""): modules for source, modules in read.items()}
        waiting = {module for modules in read.values() for module in modules} - found.keys()
    ordered = {}

    def add(module):
        if module not in ordered:
            for needed in found[module]:
                add(needed)
            ordered[module] = found[module]

    for modules in direct.values():
        for module in modules:
            add(module)
    return ordered


def between(changed, tests):
    """Map each module that needs `changed` to such modules among its imports, imports first."""
    modules = library(tests)
    if changed not in modules:
        raise ValueError(f"{', '.join(map(str, tests))} does not import {changed}")
    needing = {}
    for module, direct in modules.items():
        needed = [found for found in direct if found in needing]
        if needed or changed in direct:
            needing[module] = needed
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
    """Compile the modules in import order, and return every module that fails with its result.

    A module that needs a failed one is left out. All others are compiled, so the answer does not
    depend on the order in which the jobs end.
    """
    waiting = dict(needing)
    running = {}
    built = set()
    failed = {}
    blocked = set()
    with ThreadPoolExecutor(JOBS) as pool:
        while running or waiting:
            for module, needed in list(waiting.items()):
                if not blocked.isdisjoint(needed):
                    blocked.add(module)
                    del waiting[module]
                elif len(running) < JOBS and built.issuperset(needed):
                    running[pool.submit(compile_module, module)] = module
                    del waiting[module]
            for done in wait(running, return_when=FIRST_COMPLETED)[0] if running else ():
                module = running.pop(done)
                result = done.result()
                if result.returncode:
                    failed[module] = result
                    blocked.add(module)
                built.add(module)
    return {module: failed[module] for module in needing if module in failed}
