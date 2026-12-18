"""Manage a private test profile after the headless browser exits."""
from contextlib import contextmanager
import errno
import shutil
import tempfile
import time


@contextmanager
def chrome_profile(prefix):
    path = tempfile.mkdtemp(prefix=prefix)
    try:
        yield path
    finally:
        # A Chrome child sometimes finishes a write after the main process
        # exits on macOS. Retry only a concurrent directory repopulation.
        for delay in (0.05, 0.1, 0.2, 0.4, None):
            try:
                shutil.rmtree(path)
                break
            except OSError as error:
                if error.errno != errno.ENOTEMPTY or delay is None:
                    raise
                time.sleep(delay)
