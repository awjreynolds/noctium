from pathlib import Path


def local_source(source: str, module: str, files: set[str]) -> str | None:
    path = module.replace(".", "/") + ".lean"
    for candidate in (path, "tests/" + path, str(Path(source).parent / path)):
        if candidate in files:
            return candidate
    return None
