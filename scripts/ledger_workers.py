from contextlib import ExitStack, contextmanager
import fcntl
import os
import runpy


def capacity(memory):
    return max(1, min(4, (memory // 2**30 - 3) // 2))


def ports_for(workers, graph):
    if not 1 <= workers <= 4:
        raise ValueError("expected one to four live workers")
    reserved = {node.get("port") for node in graph.values()}
    ports = tuple(range(46420, 46420 + 2 * workers, 2))
    if any(p in reserved for port in ports for p in (port, port + 1)):
        raise ValueError("live worker port overlaps an evidence step")
    return ports


@contextmanager
def reserve(helper, ports):
    ledger = runpy.run_path(str(helper))
    directory = ledger["DIRECTORY"]
    directory.mkdir(parents=True, exist_ok=True)
    with ExitStack() as locks:
        with (directory / "worker-group").open("a") as group:
            fcntl.flock(group, fcntl.LOCK_EX)
            previous = os.environ.get("LEDGER_PORT")
            try:
                for port in ports:
                    for number in (port, port + 1):
                        os.environ["LEDGER_PORT"] = str(number)
                        locks.enter_context(ledger["hold_port"]())
            finally:
                if previous is None:
                    os.environ.pop("LEDGER_PORT", None)
                else:
                    os.environ["LEDGER_PORT"] = previous
            for _ in range(min(ledger["SLOTS"], len(ports))):
                locks.enter_context(ledger["acquire"]())
        yield
